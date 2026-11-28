#include <cstdint>
#include <cstdlib>
#include <fstream>
#include <vector>
int main(int argc, char **argv) {
  if (argc != 4)
    return 2;
  int n = std::atoi(argv[1]), lower = std::atoi(argv[2]);
  if (n <= 0 || n > 25)
    return 2;
  std::ofstream out(argv[3], std::ios::binary);
  for (uint32_t m = 0; m < (1u << n); ++m) {
    if (__builtin_popcount(m) < lower)
      continue;
    bool good = true;
    for (int d = 1; 4 * d < n; ++d) {
      uint32_t pair = m & (m >> d);
      if (pair & (pair >> (2 * d)) & (m >> (4 * d))) {
        good = false;
        break;
      }
    }
    if (good)
      out.write((char *)&m, sizeof(m));
  }
  return out ? 0 : 2;
}
