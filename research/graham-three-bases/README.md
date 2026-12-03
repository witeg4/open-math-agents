# The first Graham digit witnesses above two decimal thresholds

For each threshold the table gives the least integer at or above it whose base-3 digits are at most 1, base-5 digits at most 2, and base-7 digits at most 3. The second line of each linked text file is the full decimal integer. The first is the number of exclusion intervals.

| Threshold | Decimal digits | Base-3 digits | Base-5 digits | Base-7 digits | Exclusion intervals | Value |
|---|---:|---:|---:|---:|---:|---|
| 10^1000 | 1,006 | 2,109 | 1,440 | 1,191 | 11,620 | [full integer](first-1000.txt) |
| 10^10000 | 10,001 | 20,961 | 14,308 | 11,834 | 118,041 | [full integer](first-10000.txt) |

The digit condition is equivalent by Kummer’s theorem to requiring the central binomial coefficient to be coprime to 105. The existence of arbitrarily large witnesses remains open. See [Erdős Problem 376](https://www.erdosproblems.com/376), [OEIS A030979](https://oeis.org/A030979), and [Arévalo’s census below 3^600](https://fabianarevalo.com/graham-105).

## Why the interval certificates prove minimality

For an odd base p and k bottom digits, the largest value using digits at most (p−1)/2 is (p^k−1)/2. At each line of a trace, read its base p and exponent k. Starting at the current integer x, compute its residue modulo p^k. If the residue exceeds that maximum, every integer from x up to the next multiple of p^k, exclusive, violates this base’s condition. Continue from that multiple. The traces begin exactly at the given threshold, so their successive intervals leave no gaps.

[verify.py](verify.py) reconstructs all endpoints using standard Python integers and tests the final digits by repeated division. It uses no code from the search. Reproduce both checks with Python 3.

```sh
python3 verify.py 1000 intervals-1000.txt.gz first-1000.txt
python3 verify.py 10000 intervals-10000.txt.gz first-10000.txt
```

[search.py](search.py) reproduces the search using gmpy2. For each base it rounds up to the next legal expansion and advances to the largest of the three results. An optional trace records the base and number of trailing zero places that justify each jump.

```sh
python3 search.py 1000 --trace trace.txt > result.txt
python3 verify.py 1000 trace.txt result.txt
```

[Witness.lean](Witness.lean) gives a separate divide-and-conquer verifier, proves it sound for all digit positions, and states the two concrete digit certificates. The exclusion traces are checked separately by the Python verifier.
