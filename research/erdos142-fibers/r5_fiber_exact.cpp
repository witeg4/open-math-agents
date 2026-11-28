#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <numeric>
#include <string>
#include <vector>
#include <unordered_map>
using Bits = uint32_t;
constexpr Bits one(int i) { return Bits(1) << i; }
int count(Bits x) { return __builtin_popcount(x); }
int first(Bits x) { return __builtin_ctz(x); }
bool contains5(Bits m, int n) {
  for (int d = 1; 4 * d < n; ++d) {
    Bits pair = m & (m >> d);
    if (pair & (pair >> (2 * d)) & (m >> (4 * d)))
      return true;
  }
  return false;
}
struct Domain {
  int residue, length, weight;
  std::vector<Bits> masks;
};
struct Cross {
  int a, b, c, d, e;
};

struct MaskGroup {
  Bits common;
  std::vector<Bits> members;
};

template <typename Visit>
void visitSubsets(Bits mask, int removed, Visit visit) {
  for (Bits remaining = mask; remaining; remaining &= remaining - 1) {
    Bits firstBit = remaining & -remaining;
    if (removed == 1) {
      visit(mask ^ firstBit);
      continue;
    }
    for (Bits later = remaining ^ firstBit; later; later &= later - 1) {
      Bits secondBit = later & -later;
      Bits pairRemoved = mask ^ firstBit ^ secondBit;
      if (removed == 2) {
        visit(pairRemoved);
        continue;
      }
      for (Bits third = later ^ secondBit; third; third &= third - 1)
        visit(pairRemoved ^ (third & -third));
    }
  }
}

// Assign each full mask to one frequently occurring subset. The intersection
// is a relaxation of every member, irrespective of how the group was chosen.
std::vector<MaskGroup> groupMasks(const std::vector<Bits> &masks, size_t start,
                                 size_t stop, int removed) {
  std::unordered_map<Bits, int> frequency;
  for (size_t i = start; i < stop; ++i)
    visitSubsets(masks[i], removed, [&](Bits key) { ++frequency[key]; });

  std::unordered_map<Bits, size_t> indices;
  std::vector<MaskGroup> groups;
  for (size_t i = start; i < stop; ++i) {
    Bits mask = masks[i], best = mask;
    int score = 0;
    visitSubsets(mask, removed, [&](Bits key) {
      int occurrences = frequency.at(key);
      if (occurrences > score || (occurrences == score && key < best)) {
        best = key;
        score = occurrences;
      }
    });
    auto entry = indices.emplace(best, groups.size());
    if (entry.second)
      groups.push_back({mask, {}});
    auto &group = groups[entry.first->second];
    group.common &= mask;
    group.members.push_back(mask);
  }
  return groups;
}

struct Solver {
  std::array<int, 5> weights;
  std::vector<Domain> dense;
  Domain sparse{};
  std::vector<Cross> crosses;
  std::vector<unsigned char> possible;
  uint64_t triples = 0, viable = 0;
  std::array<Bits, 5> solution{};
  Solver(std::array<int, 5> w) : weights(w) {
    int sparseIndex = std::min_element(w.begin(), w.end()) - w.begin();
    for (int r = 0; r < 5; ++r) {
      Domain dom{r, (116 - r) / 5 + 1, w[r], {}};
      if (r == sparseIndex) {
        sparse = dom;
        continue;
      }
      std::ifstream file("fiber-" + std::to_string(dom.length) + ".bin",
                         std::ios::binary);
      if (!file) {
        std::cerr << "missing fiber file\n";
        std::exit(2);
      }
      for (Bits m; file.read(reinterpret_cast<char *>(&m), sizeof(m));) {
        if (count(m) != dom.weight)
          continue;
        if (r <= 1 && (!(m & 1) || !(m & one(23))))
          continue;
        dom.masks.push_back(m);
      }
      dense.push_back(std::move(dom));
    }
    assert(dense.size() == 4);
    std::sort(dense.begin(), dense.end(), [](const Domain &a, const Domain &b) {
      return std::make_pair(a.masks.size(), a.residue) <
             std::make_pair(b.masks.size(), b.residue);
    });
    for (int d = 1; 4 * d < 117; ++d)
      if (d % 5)
        for (int a = 0; a + 4 * d < 117; ++a) {
          std::array<int, 5> pos{};
          for (int j = 0; j < 5; ++j) {
            int v = a + j * d;
            pos[v % 5] = v / 5;
          }
          crosses.push_back({pos[dense[0].residue], pos[dense[1].residue],
                             pos[dense[2].residue], pos[dense[3].residue],
                             pos[sparse.residue]});
        }
    int nd = dense[3].length;
    Bits all = one(nd) - 1;
    possible.assign(one(nd), 0);
    for (Bits mask : dense[3].masks)
      possible[all ^ mask] = 1;
    for (int bit = 0; bit < nd; ++bit) {
      Bits step = one(bit);
      for (Bits base = 0; base <= all; base += 2 * step)
        for (Bits j = 0; j < step; ++j)
          possible[base + j] |= possible[base + step + j];
    }
  }
  bool chooseSparse(Bits sites, Bits selected, int need, Bits holes,
                    const std::array<Bits, 24> &rules) {
    if (need == 0) {
      if (contains5(selected, sparse.length))
        return false;
      solution[sparse.residue] = selected;
      auto &last = dense[3];
      auto it = std::find_if(last.masks.begin(), last.masks.end(),
                             [&](Bits x) { return !(x & holes); });
      assert(it != last.masks.end());
      solution[last.residue] = *it;
      return true;
    }
    while (count(sites) >= need) {
      Bits b = sites & (-sites);
      sites ^= b;
      Bits fresh = holes | rules[first(b)];
      if (possible[fresh] &&
          chooseSparse(sites, selected | b, need - 1, fresh, rules))
        return true;
    }
    return false;
  }
  bool run(size_t start, size_t stop) {
    uint64_t domainTriples = uint64_t(dense[0].masks.size()) *
                             dense[1].masks.size() * dense[2].masks.size();
    return runGrouped(start, stop, domainTriples >= 10000000000ULL);
  }

  bool runGrouped(size_t start, size_t stop, bool broad) {
    // Block lookup for the union, over a chosen third mask, of the forbidden
    // sites in the fourth fiber for each possible site of the sparse fiber.
    using Vec = std::array<Bits, 24>;
    std::array<std::array<Vec, 32>, 5> table{};

    const auto aGroups = groupMasks(dense[0].masks, start,
                                    std::min(stop, dense[0].masks.size()), broad ? 3 : 1);
    const auto bGroups = groupMasks(dense[1].masks, 0, dense[1].masks.size(), broad ? 3 : 1);
    const auto cGroups = groupMasks(dense[2].masks, 0, dense[2].masks.size(), broad ? 3 : 2);
    auto prepare = [&](Bits a, Bits b) {
      std::array<Vec, 24> rows{};
      for (const auto &ap : crosses)
        if ((a & one(ap.a)) && (b & one(ap.b)))
          rows[ap.c][ap.e] |= one(ap.d);
      for (int g = 0; g < 5; ++g)
        for (int sub = 1; sub < 32; ++sub) {
          int ci = 5 * g + first(sub);
          auto &out = table[g][sub];
          const auto &old = table[g][sub & (sub - 1)];
          if (ci >= dense[2].length) {
            out = old;
            continue;
          }
          for (int e = 0; e < sparse.length; ++e)
            out[e] = old[e] | rows[ci][e];
        }
    };
    auto complete = [&](Bits c, bool relaxed) {
      const auto &v0 = table[0][c & 31], &v1 = table[1][(c >> 5) & 31],
                 &v2 = table[2][(c >> 10) & 31],
                 &v3 = table[3][(c >> 15) & 31],
                 &v4 = table[4][(c >> 20) & 31];
      Vec rules{};
      for (int e = 0; e < sparse.length; ++e)
        rules[e] = v0[e] | v1[e] | v2[e] | v3[e] | v4[e];
      Bits required = sparse.residue < 2 ? (one(0) | one(23)) : 0;
      Bits forced = required ? rules[0] | rules[23] : 0;
      if (!possible[forced])
        return false;
      Bits sites = 0;
      for (int e = 0; e < sparse.length; ++e)
        if (possible[forced | rules[e]])
          sites |= one(e);
      if (count(sites) < sparse.weight)
        return false;
      if (!relaxed)
        ++viable;
      return chooseSparse(sites & ~required, required,
                       sparse.weight - count(required), forced, rules);
    };

    size_t seen = 0;
    for (const auto &ag : aGroups) {
      for (const auto &bg : bGroups) {
        const uint64_t pairs = ag.members.size() * bg.members.size();
        std::vector<size_t> candidates;
        bool screenPairs = pairs >= 3;
        if (screenPairs)
          prepare(ag.common, bg.common);
        for (size_t j = 0; j < cGroups.size(); ++j) {
          if (!screenPairs || complete(cGroups[j].common, true))
            candidates.push_back(j);
          else
            triples += pairs * cGroups[j].members.size();
        }
        if (candidates.empty())
          continue;
        for (Bits a : ag.members) {
          for (Bits b : bg.members) {
            prepare(a, b);
            for (size_t j : candidates) {
              const auto &cg = cGroups[j];
              if (cg.members.size() >= 4 && !complete(cg.common, true)) {
                triples += cg.members.size();
                continue;
              }
              for (Bits c : cg.members) {
                ++triples;
                if (complete(c, false)) {
                  solution[dense[0].residue] = a;
                  solution[dense[1].residue] = b;
                  solution[dense[2].residue] = c;
                  return true;
                }
              }
            }
          }
        }
      }
      size_t next = seen + ag.members.size();
      if (next / 20 > seen / 20)
        std::cout << "first masks " << next << " triples " << triples << std::endl;
      seen = next;
    }
    return false;
  }
};
int main(int argc, char **argv) {
  if (argc != 8) {
    std::cerr << "five weights, first-mask range start and end\n";
    return 2;
  }
  std::array<int, 5> w{};
  for (int i = 0; i < 5; ++i)
    w[i] = std::atoi(argv[i + 1]);
  Solver solver(w);
  std::cout << "domain order";
  for (auto &dom : solver.dense)
    std::cout << " " << dom.residue << "/" << dom.masks.size();
  std::cout << std::endl;
  size_t start = std::stoull(argv[6]), end = std::stoull(argv[7]);
  if (solver.run(start, end)) {
    std::string word;
    for (int i = 0; i < 117; ++i)
      word.push_back((solver.solution[i % 5] & one(i / 5)) ? '1' : '0');
    for (int d = 1; 4 * d < 117; ++d)
      for (int a = 0; a + 4 * d < 117; ++a) {
        bool all = true;
        for (int j = 0; j < 5; ++j)
          all &= word[a + j * d] == '1';
        assert(!all);
      }
    assert(std::count(word.begin(), word.end(), '1') ==
           std::accumulate(w.begin(), w.end(), 0));
    std::cout << "WITNESS " << word << std::endl;
  } else {
    std::cout << "EXHAUSTED " << start << " "
              << std::min(end, solver.dense[0].masks.size()) << " of "
              << solver.dense[0].masks.size() << " triples " << solver.triples
              << " eligible " << solver.viable << std::endl;
  }
  return 0;
}
