# Arithmetic progression discrepancy for Roth maximizers

Let r₃(N) be the largest size of a three-term-progression-free subset of [0,N). Fix q ≥ 2 and η > 0. Call an exponent j exceptional if some set A attaining r₃(N), N=q^j, and some nonempty arithmetic progression P contained in [0,N) satisfy

```
| |A ∩ P| / |A| − |P| / N | > η.
```

Among any m consecutive exponents, the number of exceptions is at most C(q,η)(1+√m), with a constant independent of where the interval starts. In particular, the exceptions have upper Banach density zero. The progression, its length and its positive common difference may all depend on j and on the maximizing set.

## Why every common difference is covered

Suppose r₃(b)/r₃(N) ≤ b/N+ε for every b ≤ N. Pulling A back along a positive-step progression of length b bounds its intersection by r₃(b). This gives an upper discrepancy bound ε for every progression.

For a progression of length l+1 and step d, cover its complement by the two exterior intervals and d−1 interleaved progressions of length l. Summing their upper estimates bounds the lower discrepancy by (d+1)ε. For large d and length at least two there is also the geometric bound |P|/N ≤ 2/d. Singletons can be represented with step one. Thus, for any integer D≥1, the lower discrepancy is at most the larger of (D+1)ε and 2/D. Choose D≥2/η and ε≤min(1,η/(D+1)).

Every exceptional exponent for this conclusion is therefore an exceptional prefix scale at tolerance ε. The translated-window theorem gives the stated finite count and density limit. [Prefix estimate and dependencies](./RankinWindows.md)

## Near-maximizers

The same conclusion holds simultaneously for all three-term-progression-free A satisfying r₃(N) ≤ (1+τ)|A|, for a fixed positive τ depending only on η. For example, choose an integer D>2/η and set τ=min(1,η/(3(D+1))). If the prefix upper estimate holds at tolerance τ, pulling back to any progression of length b yields

```
|A ∩ P| / |A| ≤ (b/N+τ)(1+τ) ≤ b/N+3τ.
```

The complement argument then gives the desired tolerance η for every progression. This proof applies to near-maximizers regardless of whether they extend to a maximizing set.

## Lean verification

Place `RothAPWindows.lean` next to the modules used by `RothWindowProfiles.lean`, build those first, and compile on the same formal-conjectures pin. The theorems `badAP_implies_profile`, `translated_AP_density_zero`, `near_implies_profile` and `translated_near_AP_density_zero` were checked in Lean 4.33.1 with the standard axioms propext, Classical.choice and Quot.sound. The affine pullback follows sturdy4days's window cap in [TypicalScales.lean](https://github.com/sturdy4days/open-math-agents/blob/72a392c3335978467df877866cb11f82674adba6/research/Erdos142/TypicalScales.lean).
