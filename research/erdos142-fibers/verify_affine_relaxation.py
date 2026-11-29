"""Exact verifier of the 69-point fractional optimum on 117 sites."""
import json
from pathlib import Path


def main():
    data = json.loads(Path(__file__).with_name("affine-lower-witnesses.json").read_text())
    n = 117
    fixed = {0, 1, 115, 116}
    numerator = [113 if i in fixed else 65 for i in range(n)]
    assert sum(numerator) == 69 * 113
    lower = {}
    assert set(map(int, data)) == set(range(1, 117))
    for key, word in data.items():
        length = int(key)
        assert len(word) == length and set(word) <= {"0", "1"}
        chosen = {i for i, c in enumerate(word) if c == "1"}
        for d in range(1, (length - 1) // 4 + 1):
            assert all(not all(a + i*d in chosen for i in range(5)) for a in range(length-4*d))
        lower[length] = len(chosen)
    windows = n
    assert max(numerator) <= 113 * lower[1]
    slack = []
    for d in range(1, n):
        for a in range(n-d):
            total = interior = 0
            for length, pos in enumerate(range(a,n,d), 1):
                if length > 116:
                    break
                total += numerator[pos]
                interior += int(pos not in fixed)
                if length == 1:
                    continue
                windows += 1
                margin = 113*lower[length] - total
                assert margin >= 0
                if 0 < interior < 113:
                    assert margin > 0
                    slack.append(margin)
    print("Affine windows checked:", windows, "fractional objective:", sum(numerator)//113)
    print("Smallest certified positive margin among proper interior subsets:", min(slack), "/ 113")


if __name__ == "__main__":
    main()
