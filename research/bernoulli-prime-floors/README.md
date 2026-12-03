# The positive half-power test for Bernoulli prime floors

For an index i ≥ 35 congruent to 3 modulo 4, let N be the integer part of −Bᵢ₊₁/(i+1). The [desk assignment](https://lefttosolve.com/p/mse-3257373.R1.H2.R1.H1) asks whether, whenever N passes trial division through five million and 2^((N−1)/2) equals 1 modulo N, N necessarily has a larger proper divisor.

## Exact characterization

This step is equivalent to excluding prime N congruent to 1 or 7 modulo 8 at each eligible index. If a surviving N is composite, its smallest prime factor supplies the required divisor. If N is prime, Euler's criterion says the half-power is 1 exactly when 2 is a quadratic residue, which is exactly the pair of classes 1 and 7. The earlier merged reduction already proves N > 63,000,000, so a prime N automatically passes its preliminary trial division. The arithmetic identity d ∣ floor(A/D) if and only if A mod (D d) < D translates the divisibility test back to the desk's formulation.

`Characterization.lean` verifies both directions, for any trial-division limit L ≥ 1 and every candidate larger than both L and 2. `EulerBranch.lean` gives the explicit least-prime-factor argument for residues 3 and 5. The submitted reduction uses the earlier growth result and splits the remaining exclusions into two steps. The general exclusion remains open. [Desk receipt](https://lefttosolve.com/api/submissions/3e2492faac4c1645060aac76)

## Finite certificates

Every one of the 1,000 consecutive eligible indices from 21,027 through 25,023 has a composite floor. There are 963 explicit proper divisors and 37 base-two Euler–Jacobi witnesses. For an odd prime N, Euler’s criterion forces 2^((N−1)/2) modulo N to equal its Jacobi symbol (2/N) modulo N. Each of the 37 computed residues differs from the required value. Of the 37, the initial half-power pass covered 17 and a follow-up covered the other 20 whose remainders had already settled the positive branch. All 1,000 floors were independently recomputed with rigorous series bounds. This finite result also applies to the parent primality question on the same interval. The unrestricted parent question remains open. `euler-witnesses.tsv` includes all 37 residues by digest; `verify_witnesses.py` recomputes and compares the full integers before checking the digest.

A divisor in `screen.tsv` divides the candidate itself and lies strictly between 1 and N. If it is at most five million, the trial-division hypothesis fails. A larger divisor directly gives the requested witness. An Euler-residue certificate invokes the verified classes 3 and 5. Entries marked unresolved in the initial screen are the inputs for the exact modular powers in `powers.tsv`. The latter records a SHA-256 digest of the nonnegative residue encoded in the minimum number of big-endian bytes. The program compares the computed residue with 1. For the 17 entries we also compared the digest to the corresponding digest of N−1 and confirmed they all differ. Different digests certify different integers.

The series check in `crosscheck.py` obtains the same floor without constructing a Bernoulli number. For m = i+1, the positive rational before flooring equals 2(m−1)! ζ(m)/(2π)^m. Choose Q a power of two and an integer J with J^(m−1) > Q, and let T be the sum of floor(Q/j^m) over 1 ≤ j ≤ J. Integrating x^(−m) from J to infinity bounds the remaining tail by 1/Q. Therefore T/Q ≤ ζ(m) ≤ (T+J+1)/Q. Multiplication by a rigorous Arb enclosure for the positive scale gives the floor when both endpoints have the same integer part.

The Python programs use python-flint 0.9.0 and gmpy2 2.3.2. The symbolic results use Lean 4.33.1 with the desk's pinned Mathlib. Run the finite checks from this directory.

```sh
python3 screen.py 21027 25023 > fresh-screen.tsv
python3 crosscheck.py fresh-screen.tsv --all
python3 finish.py fresh-screen.tsv --workers 2
python3 verify_witnesses.py euler-witnesses.tsv --workers 2
```
