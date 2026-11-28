# Arithmetic progression discrepancy for general progression length

Let rₖ(N) be the largest cardinality of a k-term-progression-free subset of [0,N). Fix integers k≥3, q≥2 and t≥0 with 2ᵗ<k. For every η>0 there is a positive tolerance τ such that the following statement holds.

In any m consecutive nonnegative exponents, at most A+B m^(1/(t+1)) exponents j admit a k-term-progression-free set S and an arithmetic progression P inside [0,q^j) satisfying both inequalities

```
rₖ(q^j) ≤ (1+τ)|S|,
| |S ∩ P| / |S| − |P| / q^j | > η.
```

A and B may depend on k,q,t,η and work for every starting exponent. The common difference and the length of P are unrestricted. For k=3 or 4 this gives a square-root bound on the exception count. For k=5 through 8 it gives a cube-root bound, and for k=9 through 16 a fourth-root bound. Taking t=1 proves upper Banach density zero for every fixed k≥3.

## Proof

Choose D>2/η, then τ=min(1/4,η/(5(D+1))). Choose h so q^(−h)≤τ. Write L=q^j, H=q^h, and N=HL.

If rₖ(N)>(1−τ)H rₖ(L), the near-extremality condition gives (1−τ)H rₖ(L)≤(1+τ)|S|. On a progression of length b, the affine pullback of S is still k-term-progression-free. Its cardinality is at most rₖ(b)≤(b/L+1)rₖ(L) by tiling. Together these give |S∩P|/|S|≤b/N+5τ. A progression of step d has a complement covered by two exterior intervals and d−1 interleaved progressions. For d≤D, summing their upper bounds gives the opposite inequality at tolerance η. For d>D, a progression with at least two elements has b/N≤2/d≤η, and a singleton has a representation with d=1.

Thus an exceptional scale forces a density drop of at least τ across h exponents. The uniform count for those drops gives the result, with at most h additional boundary indices. [Translated density-drop estimates](./RankinWindows.md)

## Verification

Build the dependencies of `RothAPWindows.lean` first, then compile `ProgressionWindows.lean` in the same directory using Lean 4.33.1 and the event formal-conjectures pin. `window_cap` handles the change between [0,L) and [1,L]. `near_forces_loss` is the finite implication, `uniform_count` is the quantitative estimate, and `upper_Banach_density_zero` gives the moving-window limit. [Build notes and affine-window argument](./RothAPWindows.md)

## Accuracy that improves with window length

For a nonnegative integer b, take discrepancy tolerance η=2^(−b) and near-extremality tolerance τ=1/(15·4^b). There are constants U,V depending on k,q,t alone such that, uniformly in the start of a window of length m, the number of exceptional exponents is at most

```
(2b+4) [1 + 15·4^b (U+V·m^(1/(t+1)))].
```

Choose D=2·2^b in the complement argument and compare scales separated by h=2b+4. Then q^h≥16·4^b and (D+1)5τ≤η, which gives the precise count above. The Lean theorem is `ProgressionPrecision.precision_count`.

Consequently, if 0<β<(1−1/(t+1))/2, setting b=floor(β log₂ m) gives an exceptional fraction O((1+log m)m^(2β+1/(t+1)−1)), tending to zero as m grows. The tolerance is at most 2m^(−β). The conclusion includes all sets whose relative shortfall meets the stated τ and every arithmetic progression simultaneously.
