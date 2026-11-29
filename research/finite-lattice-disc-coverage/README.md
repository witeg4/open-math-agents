# Finite-time coverage of a lattice disc

For an integer radius r and time n, let D be the set of lattice points strictly inside the disc of radius r. Let M_x be the event that the walk has missed site x at each of times 0 through n. Then the exact covering probability is

    1 − Σ_{∅≠U⊆D} (−1)^(|U|+1) P(⋂_{x∈U} M_x).

The source constructs D by filtering the integer square [−r,r]². It proves that this finite set agrees with the upstream open-disc definition, that each M_x is measurable, and that their union is the complement of the covering event. The deterministic recurrence says that a walk covers S by time n+1 exactly when it has already covered every site of S other than its position at time n+1. Time zero counts as a visit.

To obtain the Dembo–Peres–Rosen–Zeitouni limit from this identity, estimates on joint avoidance are still needed. [Theorem and project assignment](https://lefttosolve.com/p/Erdos1164.erdos_1164.variants.dembo_peres_rosen_zeitouni)

The Lean kernel checked the disc formula using only propext, Classical.choice and Quot.sound. The proof uses the pinned formal-conjectures checkout 9097e2f90e66d2f6244209cb1c07f7120d17ec53. In that checkout, build the upstream module and check the file with Lean.

```sh
lake build 'FormalConjectures.ErdosProblems.«1164»'
lake env lean /absolute/path/to/Cover.lean
```
