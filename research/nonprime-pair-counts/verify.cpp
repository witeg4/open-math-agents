#include <algorithm>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <limits>
#include <vector>

// Check the residue-pair inequality at every nonprime prefix ending before the
// analytic cutoff. 1 belongs to the sequence and prime 2 does not.
int main() {
    constexpr int cutoff = 72000000;
    std::vector<bool> prime(cutoff, true);
    prime[0] = prime[1] = false;
    for (int p = 2; p*p < cutoff; ++p)
        if (prime[p])
            for (int x = p*p; x < cutoff; x += p) prime[x] = false;

    std::int64_t checks = 0;
    int moduli = 0;
    for (int p = 3; p <= 199; p += 2) {
        if (!prime[p]) continue;
        for (int q = p; q <= 1200; q *= p) {
            std::vector<int> counts(q, 0);
            std::int64_t surplus = 0;
            int residue = 0;
            int quotient = 0, remainder = 0;
            for (int x = 1; x < cutoff; ++x) {
                if (++residue == q) residue = 0;
                if (prime[x]) continue;
                // At the old length n, the new left-hand term is floor(n/q).
                surplus += counts[residue == 0 ? 0 : q - residue] - quotient;
                ++counts[residue];
                if (++remainder == q) {
                    remainder = 0;
                    ++quotient;
                }
                if (surplus < 0) {
                    std::cerr << "counterexample at p=" << p << " q=" << q << " X=" << x << '\n';
                    return 1;
                }
                ++checks;
            }
            ++moduli;
            std::cout << "q=" << q << " final surplus=" << surplus << '\n';
        }
    }
    std::cout << moduli << " moduli, " << checks << " prefix/modulus checks\n";
}
