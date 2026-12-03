# A uniform gap for cubic Pisot–Cantor orbits

Let m be an integer at least 8 and let a > 2 satisfy a³ = ma² + 1. For every x in the binary Cantor set C(a) and every n ≥ 1, there is an integer z such that |xaⁿ − z| ≤ 11/24. In particular, the fractional parts miss the closed interval [47/100, 53/100]. This eliminates all 92 coefficients from 8 through 99 in the desk assignment and also holds for larger coefficients. The four coefficients 2, 3, 4 and 5 remain in that assignment. The parent reduction had already treated 6, 7 and all coefficients at least 100. [Desk assignment](https://lefttosolve.com/p/Bugeaud61.problem_10_61.R1.H1)

## Integer approximations to the powers

Write q = 1/a. The root equation gives a = m + q² and hence 0 < q ≤ 1/8. Define the real sequence s₀ = 2, s₁ = −q² and sⱼ₊₂ = −q²sⱼ₊₁ − qsⱼ. Then aʲ + sⱼ is an integer for every j. Its initial values are 3, m and m², and it satisfies the integer recurrence tⱼ₊₃ = mtⱼ₊₂ + tⱼ.

The recurrence also gives a uniform bound on the positive-index errors. If the first N terms starting at |s₁| sum to at most 1/3, the first N+1 sum to at most q² + q²/3 + q(2+1/3). This is at most 5/16. Induction therefore bounds every partial sum by 1/3.

## Why the first digit matters

Let X(d) denote the Cantor point represented by the binary digit sequence d, and let d′ omit its first digit. Then a(X(d)−d₀) = X(d′)−d₀ and |X(d)−d₀| ≤ q. Iterating this identity expresses aⁿX(d) as an integer combination of positive powers of a, plus an integer and a tail of absolute value at most q. The coefficients are differences of consecutive binary digits or the initial digit, so their absolute values are at most one. Replacing each power by its integer approximation costs at most 1/3 in total. The final distance bound is q+1/3 ≤ 11/24. Equidistribution would give positive limiting frequency to [47/100, 53/100], whereas the bound makes every visit impossible.

Trace.lean checks the integer identity and partial-sum bound. Digits.lean checks the Cantor shift and tail estimate. Orbit.lean combines them. The last two elementary lemmas on fractional parts and visit frequencies adapt the parent reduction by @alexbesp18.
