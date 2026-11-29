// Independent fixed-triple audit. Try each fourth mask directly and then
// enumerate the sparse choices. Compare with the downward-closure search.
#define main enumeration_cli
#include "r5_fiber_exact.cpp"
#undef main
#include <random>

#include "audit_direct.hpp"

int main(int argc, char **argv) {
  const bool seven = argc == 2 && std::string(argv[1]) == "--seven";
  const bool eight = argc == 2 && std::string(argv[1]) == "--eight";
  if (argc != 1 && !seven && !eight) return 2;
  std::mt19937 random(142117);
  unsigned yes = 0, no = 0;
  std::string witness =
      "111101111010001111010100110101100001110110101010010000101100111011110111"
      "001001011110011100011011100110101111000110111";
  if (seven) witness =
      "111101111011110111100000011110111101111011110000000000000000101111011110001110110111010000010111011011100011110110111";
  if (eight) witness =
      "111101111011110111100000000111101101111000111100001101000000001111011110"
      "000111101111000000010110110010101111011110111";
  const int positiveClass = (seven || eight) ? 4 : 3;
  const int positiveWeight = eight ? 8 : seven ? 7 : 2;
  for (int sparse = 0; sparse < 5; ++sparse) {
    std::array<int, 5> weights = {17, 17, 16, 16, 16};
    if (seven) weights = {16, 15, 15, 15, 15};
    if (eight) weights = {17, 15, 16, 15, 16};
    if (eight && sparse == positiveClass) weights = {16, 13, 16, 14, 15};
    weights[sparse] = eight ? 8 : seven ? 7 : 6;
    Solver solver(weights);
    std::vector<Domain> originals = solver.dense;
    for (int trial = 0; trial < (eight ? 8 : 32); ++trial) {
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
      for (int k = (eight ? 7 : seven ? 6 : 2); k <= (eight ? 9 : seven ? 9 : 7); ++k) {
        solver.sparse.weight = k;
        bool found = solver.run(0, 1);
        std::array<Bits, 3> triple{solver.dense[0].masks[0], solver.dense[1].masks[0],
                                   solver.dense[2].masks[0]};
        assert(found == direct(solver, triple));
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
