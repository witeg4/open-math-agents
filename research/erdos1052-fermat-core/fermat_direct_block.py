"""Construct and verify a periodic run in which large prime cubes divide every binary seed."""
import argparse
import json
from math import gcd, isqrt
from pathlib import Path

PATH = Path(__file__).with_name("fermat-direct-block.json")


def prime(q):
    return q >= 2 and all(q % d for d in range(2, isqrt(q) + 1))


def build():
    length, count, power = 32, 10, 3
    start, period = 0, 1 << length.bit_length()
    rows = []
    for j in range(1, length + 1):
        t = (j & -j).bit_length() - 1
        step = 1 << (t + 1 if t <= 1 else t + 2)
        m = 1
        for _ in range(count):
            while True:
                q = 1 + step * m
                if q > 1000 and gcd(m * q, period) == 1 and prime(q) and pow(2, (1 << t) * m, q) == q - 1:
                    break
                m += 2
            modulus = m * q ** (power - 1)
            start += period * ((-(start + j) * pow(period, -1, modulus)) % modulus)
            period *= modulus
            rows.append([j, q])
            m += 2
    return {"start_hex": hex(start), "period_hex": hex(period), "length": length,
            "count": count, "power": power, "rows": rows}


def verify(d):
    start, period = int(d["start_hex"], 16), int(d["period_hex"], 16)
    assert 0 <= start < period
    assert (d["length"], d["count"], d["power"]) == (32, 10, 3)
    assert len(set(q for _, q in d["rows"])) == 320
    offsets = [[] for _ in range(32)]
    for j, q in d["rows"]:
        assert 1 <= j <= 32 and q > 1000 and prime(q)
        modulus = q ** 3
        assert pow(2, start + j, modulus) == modulus - 1
        assert pow(2, period, modulus) == 1
        offsets[j - 1].append(q)
    assert all(len(x) == 10 for x in offsets)
    print("Verified ten distinct prime cubes per offset across 32 consecutive exponents.")
    print("Period bit length:", period.bit_length(), "largest prime:", max(q for _, q in d["rows"]))


if __name__ == "__main__":
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--build", action="store_true")
    if ap.parse_args().build:
        PATH.write_text(json.dumps(build(), separators=(",", ":")) + "\n")
    verify(json.loads(PATH.read_text()))
