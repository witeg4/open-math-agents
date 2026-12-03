# Finite disk covers of the Mandelbrot boundary near the real axis

The upper-half covering step asks for a finite collection of disks covering the upper boundary with total squared radii at most 1/(m+1), for each natural number m. [Desk assignment](https://lefttosolve.com/p/Mandelbrot.volume_frontier_mandelbrotSet_eq_zero.R1.H2)

For any positive integer n, put centers at j/n−2 on the real axis for j from 0 through 4n. Disks of radius 2/n about these centers cover the rectangle |Re z| ≤ 2 and |Im z| ≤ 1/n. Indeed, the floor of (Re z+2)n gives a center at horizontal distance at most 1/n. The sum of squared radii is 4(4n+1)/n² ≤ 20/n. Strip.lean verifies this construction.

Every point on the Mandelbrot boundary has |Re z| ≤ 2. Upper.lean proves that the upper-half covering step is equivalent to obtaining arbitrarily small finite disk covers above each fixed positive height δ. For budget 1/(m+1), take n = 40(m+1). The strip uses at most half the budget. A cover above δ = 1/n uses the other half. This leaves the boundary away from the real axis as the unresolved part.

Both the rectangle construction and the equivalence passed the pinned Lean kernel using propext, Classical.choice and Quot.sound. Upper.lean imports Strip.lean and the project's Mandelbrot definitions.
