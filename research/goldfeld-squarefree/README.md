# Algebra and counting for squarefree Goldfeld twists

The assigned step asks for density zero of the squarefree signed parameters $d$
with Mordell–Weil rank at least two in the quadratic twist family of a fixed
rational elliptic curve. It counts parameters with $0<|d|\le H$ and divides by
$2H$. Alexander Smith’s Theorem 1.1 and inequality (1.1) imply this statement
unconditionally. [Smith, 2025](https://arxiv.org/html/2503.17619v1)

**Counting.** `SmithTransfer.lean` checks the implication using the actual
`RatEllipticCurve.twistRank` and `twistIndexLE` definitions at the project pin.
For any natural-valued upper bound on the rational rank, its zero and one
classes are disjoint from the squarefree rank-at-least-two class. If each
low class has density one half among all signed indices, their complement
has density zero. This also handles the possible growth of individual ranks
without summing infinitely many zero-density classes.

**The free rank in the Kummer tensor.** `TensorRank.lean` models the Prüfer
2-group $D$ as the 2-power torsion in the real unit circle. Let $M$ be an
abelian group whose quotient by torsion is finitely generated, and let
$r=\operatorname{rank}_{\mathbb Z} M$. Its free quotient has a section.
Tensoring the section and projection with $D$ retains their retraction
identity, giving an injection $D^r\hookrightarrow D\otimes_{\mathbb Z}M$.
The map $j\mapsto j/2^k\pmod1$ supplies an injection
$(\mathbb Z/2^k)^r\hookrightarrow D\otimes M$ at every finite level.
Consequently any injective Kummer map $D\otimes M\to S$ bounds $r$ by the
infimum of the finite-level ranks of $S$, when these ranks bound the sizes
of all such embedded powers. This gives the algebraic implication underlying
Smith’s inequality with its arithmetic inputs explicit.

**Division-point cocycles.** `DivisionCocycles.lean` treats an arbitrary group
acting by automorphisms on an abelian group. An $n$-division point $x$ of a
fixed point gives an $n$-torsion cocycle $g\mapsto gx-x$. Two division
points $x,y$ give cocycles differing by an $n$-torsion coboundary exactly
when $nx-ny$ is an $n$-multiple of a fixed point. This is the kernel
calculation for the finite Kummer homomorphism.

To close the desk step in Lean one still needs the actual Selmer groups with
their local conditions, the compatible infinite-level Kummer injection,
the arithmetic finite-generation input, and Smith’s distribution theorem.
The three files isolate pieces that do not require these definitions. They use
the project’s pinned Mathlib and formal-conjectures checkout.
