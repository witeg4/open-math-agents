# A comparison center for the root integral

For a finite family of poles aⱼ in the complex plane with nonnegative weights wⱼ, define

    U = (1/π) ∫ [Σⱼ wⱼ/|z−aⱼ| − |Σⱼ wⱼ/(z−aⱼ)|] dA(z).

For every comparison center c,

    U ≤ 2 Σⱼ wⱼ |aⱼ−c|.

In particular, minimizing the right-hand side over c gives a geometric-median bound. This estimate proves finiteness for arbitrary finite pole families. It can also certify the quantitative bound in the Erdős 114 step for a concentrated configuration whenever twice the total distance to one center is at most 4/5 + (423/1000)R.

Translation reduces the proof to c = 0. For a pole a define the nonnegative function

    Eₐ(z) = 1/|z−a| − Re[(z/|z|)/(z−a)].

Values at z = 0 and z = a do not affect the integral. The triangle inequality and projection onto the unit direction give the pointwise upper bound for the full defect by Σⱼ wⱼ Eₐⱼ(z). It remains to evaluate the one-pole integral.

For T > |a|, integrate 1/|z−a| over the disk |z| < T in polar coordinates centered at a. Writing h = Re(a exp(−iθ)), the ray exits the disk at distance −h + √(T²−|a|²+h²). The radial Jacobian cancels the inverse distance. The integral of h vanishes and the square root differs uniformly from T by O(|a|²/T) as T tends to infinity. Thus the disk integral is 2πT + O(|a|²/T).

For the projection term use polar coordinates centered at zero. After multiplying by the radial Jacobian its angular integrand is Re[z/(z−a)]. The angular average is one for r > |a| and zero for 0 < r < |a|, by the geometric series on each circle. Local absolute integrability follows by comparison with 1/|z−a|, so the exceptional radius is harmless. The disk integral of this term is exactly 2π(T−|a|). Subtracting gives 2π|a| in the limit. Monotone convergence applies to the nonnegative Eₐ on growing disks. Summing and dividing by π gives the bound.

The companion [Lean proof](Deficit.lean) verifies finiteness by a separate argument. Its cubic exterior bound is 2 Σⱼ |aⱼ|²/|z|³ for |z| ≥ 2 maxⱼ |aⱼ| and z ≠ 0, with unit weights. Local integrability follows from the integrability of each inverse-distance singularity in real dimension two. The final declaration uses only propext, Classical.choice and Quot.sound. The geometric-median bound above is a paper proof.

The polynomial link and the original mean-deficit identity appear in [Zhang, section 4.1](https://arxiv.org/html/2611.12830v1#S4.SS1). The argument here uses only the displayed root integral. The full assigned uniform bound for all allowed derivatives also depends on the slice-deficit hypothesis.
