#include <array>
#include <cstdint>
#include <iostream>

struct Counter {
    int darts;
    std::array<int, 16> partner;
    std::uint64_t total = 0, singleFace = 0;

    explicit Counter(int size) : darts(size) { partner.fill(-1); }

    void extend() {
        int first = 0;
        while (first < darts && partner[first] >= 0) ++first;
        if (first == darts) {
            ++total;
            if (darts == 0) { ++singleFace; return; }
            int steps = 0, current = 0;
            do {
                current = (partner[current] + 1) % darts;
                ++steps;
            } while (current != 0);
            if (steps == darts) ++singleFace;
            return;
        }
        for (int j = first + 1; j < darts; ++j) {
            if (partner[j] >= 0) continue;
            partner[first] = j;
            partner[j] = first;
            extend();
            partner[first] = partner[j] = -1;
        }
    }
};

int main() {
    std::array<int,5> expected = {1, 1, 21, 1485, 225225};
    for (int n = 0; n <= 4; ++n) {
        Counter count(4*n);
        count.extend();
        std::cout << n << " " << count.total << " " << count.singleFace << "\n";
        if (count.singleFace != expected[n]) return 1;
    }
}
