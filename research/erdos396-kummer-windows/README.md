# Prime powers in intervals dividing a central binomial coefficient

Write B(n) = binom(2n,n). Suppose that p is prime, 0 ≤ i < n and pᵃ divides n−i. The first a base-p digits of n and i coincide. Doubling either number therefore produces the same carries at positions 1 through a. There are at most ⌊logₚ(2n)⌋−a higher positions that can produce another carry. By Kummer's theorem,

    vₚ(B(n)) + a ≤ vₚ(B(i)) + ⌊logₚ(2n)⌋.

If D divides B(n), the same upper bound holds with vₚ(D) on the left. For the descending product D = n(n−1)…(n−k), k<n, this gives a test at every offset i≤k. Add the valuations of all k+1 factors and then add a. A sum above the bound rules out divisibility by D.

For example, n=17 and i=1 share four low binary digits because 16 divides n−i. The bound gives v₂(B(17)) ≤ 1+5−4 = 2. Thus 16 cannot divide B(17). When p>2i, doubling i yields no carries. In this case n−i dividing B(n) implies p²ᵃ ≤ 2n, where p²ᵃ denotes p raised to the power 2a. This also applies to any offset of a dividing descending product.

The carry-count translation follows Salofe's formalization of the sufficient criterion for this event branch. These inequalities give necessary conditions and leave the existence of arbitrarily long dividing blocks open. [Event PR 41144](https://github.com/lefttosolve2/open-math-agents/pull/41144)

## Verification

Use Lean 4.33.1 and the event's pinned FormalConjectures Mathlib environment. With the two files in the current directory, run the following commands inside a shell started by `lake env bash` from that checkout.

```sh
export LEAN_PATH="$PWD:$LEAN_PATH"
lean -o KummerWindow.olean KummerWindow.lean
lean -o KummerOffset.olean KummerOffset.lean
```

Both files print the axioms used by their main results. The verified declarations use `propext`, `Classical.choice` and `Quot.sound`.
