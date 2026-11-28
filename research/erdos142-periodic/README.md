# Exact five-term progression bound for almost periodic subsets of [1,117]

The maximum is **65** among subsets of [1,117] with no five-term arithmetic progression and the following property. For some integer p between 1 and 39, at most one of the 117−p pairs (i,i+p) has different membership. The unrestricted question of 68 or 69 points remains open in this calculation.

A 65-point example has p=29. Its sole differing pair is (11,40) in one-based indexing. Bit i of the following integer encodes membership of i+1.

```
0xe77154773b8aa3b9dc551dcee2e8e
```

## Upper bound

For p≤26, each residue class is a constant word except possibly the class containing the one change. An all-one word has length at most four. The exceptional word has a single run of ones, also of length at most four. If 5p≤117, all classes have at least five positions. Otherwise 117 lies between 4p and 5p, and precisely 5p−117 classes have four positions. The total number selected is at most 4(max(0,5p−117)+1)≤56.

For 27≤p≤39, prescribe the differing bond or specify that there is none. Reversing the interval pairs bond i with 117−p−1−i in zero-based indexing, leaving 562 cases in total. Each case uses p Boolean variables for the first p sites. All later entries reuse the corresponding variable with its sign reversed after the prescribed bond. Each five-term progression contributes a clause forbidding its five entries from all being selected. Repeated literals can be collapsed, and a row containing a complementary pair gives a tautology.

To require at least g selected entries, impose at most 117−g holes. If a variable occurs a times positively and b times negatively, its contribution to the hole count is min(a,b) plus |a−b| times the literal indicating its more frequent sign is false. A binary totalizer enforces the sum bound. A child sum forces a corresponding parent sum, and sums above the allowed maximum share one overflow variable. Inductively every overflowing assignment forces that variable. For a nonoverflowing assignment, setting each auxiliary threshold according to its actual subtree sum satisfies all clauses.

CaDiCaL 2.1.2 produced LRAT refutations for all 562 cases. Each refutation passed `Std.Tactic.BVDecide.LRAT.check` from Lean 4.33.1. The manifest records the threshold and the input hash. Some cases already excluded 65, which also excludes 66. The verifier checks the generated CNF. The argument above connects that encoding to the finite-set question.

## Reproduce

Place `lean`, `leanc`, and `cadical` from Lean 4.33.1 on the path. Inside this directory, run

```sh
lean -c PeriodicCheck.c PeriodicCheck.lean
leanc -O2 -o periodic-check PeriodicCheck.c
python3 certify_periods.py "$(command -v cadical)" ./periodic-check ./scratch --goal 66 --seconds 120
```

The runner generates and verifies certificates one at a time. A solver timeout is reported as unchecked. To verify the lower example independently, use

```sh
python3 -c "from periodic_search import verify; assert verify(117,5,29,(10,),65,0xe77154773b8aa3b9dc551dcee2e8e)"
```
