# A 20-vertex reduction for the monochromatic eight-cycle

A 3-edge-colouring of the complete graph on 29 vertices has a colour with at least 136 of the 406 edges. If every 20-vertex graph with 67 edges contains an eight-cycle, then that colour contains an eight-cycle.

[Deletion.lean](Deletion.lean) proves this implication for the LeftToSolve colouring and containment definitions. For any forbidden graph F, deleting each vertex in turn counts each edge of an r-vertex graph r−2 times. Thus an upper bound u for ex(r−1,F) implies the upper bound floor(ru/(r−2)) for ex(r,F). Rounding separately at each order matters.

| Vertices | 20 | 21 | 22 | 23 | 24 | 25 | 26 | 27 | 28 | 29 |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| Upper bound | 66 | 72 | 79 | 86 | 93 | 101 | 109 | 117 | 126 | 135 |

At 19 vertices, three copies of the complete graph on seven vertices can share one common vertex and have 63 edges. Any simple cycle lies in a single copy. [Windmill.lean](Windmill.lean) verifies this construction. The deletion argument would need an upper bound of 60 at order 19 to give 66 at order 20. The example rules this out.

Afzaly and McKay report ex(20,C8) = 64 and ex(29,C8) = 95. The smaller bound above leaves two edges of slack for an independent formal proof. The Lean implication assumes the 20-vertex bound. [Extremal graph tables](https://users.cecs.anu.edu.au/~bdm/data/extremal.html)

## Independent check of the full proof

The full graph step has a separate proof by Michael Siebert in [PR 179735](https://github.com/lefttosolve2/open-math-agents/pull/179735). I ran the site’s checker on the [submitted file at commit e4fec939](https://github.com/lefttosolve2/open-math-agents/blob/e4fec93943d478e4211bb2aca223c04da476bb73/proofs/Erdos556.erdos_556.R1.H2.R1.H3.lean) against the pinned dependencies. It returned `accepted` and listed only `propext`, `Classical.choice`, and `Quot.sound`. That is a local replay of the full proof. The project’s merge decision is separate.
