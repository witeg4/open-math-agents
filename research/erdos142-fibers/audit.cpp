// Independent fixed-triple audit. Try each fourth mask directly and then
// enumerate the sparse choices. Compare with the downward-closure search.
#define main enumeration_cli
#include "r5_fiber_exact.cpp"
#undef main
#include <random>

bool directSparse(Bits available, Bits chosen, int requiredCount, int n) {
  if (count(chosen) == requiredCount) {
    for (int step = 1; 4 * step < n; ++step)
      for (int start = 0; start + 4 * step < n; ++start) {
        bool progression = true;
        for (int i = 0; i < 5; ++i)
          progression &= bool(chosen & one(start + step * i));
        if (progression)
          return false;
      }
    return true;
  }
  if (!available || count(available) + count(chosen) < requiredCount)
    return false;
  Bits bit = available & -available;
  return directSparse(available ^ bit, chosen | bit, requiredCount, n) ||
         directSparse(available ^ bit, chosen, requiredCount, n);
}

bool direct(const Solver &solver) {
  std::array<bool, 117> fixed{};
  for (int i = 0; i < 3; ++i) {
    const auto &part = solver.dense[i];
    for (int x = part.residue; x < 117; x += 5)
      fixed[x] = part.masks[0] & one(x / 5);
  }
  const auto &fourth = solver.dense[3];
  const auto &sparse = solver.sparse;
  // For a surviving crossing progression, record its two as-yet undecided
  // sites.
  std::array<Bits, 24> forbidden{};
  for (int step = 1; 4 * step < 117; ++step) {
    if (step % 5 == 0)
      continue;
    for (int start = 0; start + 4 * step < 117; ++start) {
      bool active = true;
      int freeSite = -1, fourthSite = -1;
      for (int j = 0; j < 5; ++j) {
        int x = start + j * step;
        if (x % 5 == sparse.residue)
          freeSite = x / 5;
        else if (x % 5 == fourth.residue)
          fourthSite = x / 5;
        else
          active &= fixed[x];
      }
      if (active)
        forbidden[fourthSite] |= one(freeSite);
    }
  }
  Bits required = sparse.residue < 2 ? one(0) | one(23) : 0;
  for (Bits mask : fourth.masks) {
    Bits available = one(sparse.length) - 1;
    for (int j = 0; j < fourth.length; ++j)
      if (mask & one(j))
        available &= ~forbidden[j];
    if ((available & required) == required &&
        directSparse(available ^ required, required, sparse.weight,
                     sparse.length))
      return true;
  }
  return false;
}
int main(int argc, char **argv) {
  const bool seven = argc == 2 && std::string(argv[1]) == "--seven";
  if (argc != 1 && !seven) return 2;
  std::mt19937 random(142117);
  unsigned yes = 0, no = 0;
  std::string witness =
      "111101111010001111010100110101100001110110101010010000101100111011110111"
      "001001011110011100011011100110101111000110111";
  if (seven) witness =
      "111101111011110111100000011110111101111011110000000000000000101111011110001110110111010000010111011011100011110110111";
  const int positiveClass = seven ? 4 : 3;
  const int positiveWeight = seven ? 7 : 2;
  for (int sparse = 0; sparse < 5; ++sparse) {
    std::array<int, 5> weights = {17, 17, 16, 16, 16};
    if (seven) weights = {16, 15, 15, 15, 15};
    weights[sparse] = seven ? 7 : 6;
    Solver solver(weights);
    std::vector<Domain> originals = solver.dense;
    for (int trial = 0; trial < 32; ++trial) {
      for (int i = 0; i < 3; ++i) {
        const auto &part = originals[i];
        Bits mask = part.masks[random() % part.masks.size()];
        if (trial == 0 && sparse == positiveClass) {
          mask = 0;
          for (int x = part.residue; x < 117; x += 5)
            if (witness[x] == '1')
              mask |= one(x / 5);
          assert(std::find(part.masks.begin(), part.masks.end(), mask) !=
                 part.masks.end());
        }
        solver.dense[i].masks = {mask};
      }
      for (int k = (seven ? 6 : 2); k <= (seven ? 9 : 7); ++k) {
        solver.sparse.weight = k;
        bool found = solver.run(0, 1);
        assert(found == direct(solver));
        if (trial == 0 && sparse == positiveClass && k == positiveWeight)
          assert(found);
        found ? ++yes : ++no;
      }
    }
  }
  assert(yes && no);
  std::cout << "Fixed-triple agreement: " << yes << " feasible, " << no
            << " infeasible.\n";
}
