// Compare a whole group of first-three masks with direct enumeration.
#define main enumeration_cli
#include "r5_fiber_exact.cpp"
#undef main
#include "audit_direct.hpp"
#include <random>

int main() {
  std::mt19937 random(142118);
  const std::string witness =
      "111101111010001111010100110101100001110110101010010000101100111011110111"
      "001001011110011100011011100110101111000110111";
  unsigned yes = 0, no = 0;
  for (int sparse = 0; sparse < 5; ++sparse) {
    std::array<int, 5> weights{17, 17, 16, 16, 16};
    weights[sparse] = 6;
    Solver search(weights);
    const auto original = search.dense;
    for (int trial = 0; trial < 8; ++trial) {
      for (int i = 0; i < 3; ++i) {
        auto members = original[i].masks;
        std::shuffle(members.begin(), members.end(), random);
        Bits anchor = members.front();
        if (trial == 0 && sparse == 3) {
          anchor = 0;
          for (int x = original[i].residue; x < 117; x += 5)
            if (witness[x] == '1')
              anchor |= one(x / 5);
        }
        std::stable_sort(members.begin(), members.end(), [&](Bits a, Bits b) {
          return count(a ^ anchor) < count(b ^ anchor);
        });
        members.resize(8);
        search.dense[i].masks = std::move(members);
      }
      for (int weight : {2, 4, 7}) {
        search.sparse.weight = weight;
        bool possible = false;
        for (Bits a : search.dense[0].masks) {
          for (Bits b : search.dense[1].masks) {
            for (Bits c : search.dense[2].masks) {
              if (direct(search, {a, b, c})) {
                possible = true;
                break;
              }
            }
            if (possible)
              break;
          }
          if (possible)
            break;
        }
        for (bool broad : {false, true}) {
          uint64_t before = search.triples;
          bool found = search.runGrouped(0, search.dense[0].masks.size(), broad);
          assert(found == possible);
          if (!found) assert(search.triples - before == 512);
          if (trial == 0 && sparse == 3 && weight == 2) assert(found);
          found ? ++yes : ++no;
        }
      }
    }
  }
  assert(yes && no);
  std::cout << "Grouped domains vs direct enumeration: " << yes << " feasible and "
            << no << " infeasible.\n";
}
