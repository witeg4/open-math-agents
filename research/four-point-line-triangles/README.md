# Triangles whose three sides are four-point lines

For n≥5 real planar points with no five collinear, let G join two points when their line contains exactly four points of the set. If τ is the number of unordered graph triangles, then **35τ < 4n³**. This includes the collinear graph triangles. The desk counts a subset of these triangles, so its strict inequality holds for every integer coefficient 1≤c≤8, for all choices of the base set and witness map. One may take N=5 and K=0 in this range. The earlier team notes recorded c≤6. The estimate here leaves arbitrary c open. [Desk assignment](https://lefttosolve.com/p/Erdos101.erdos_101.R3.H2.R3.H2.R1.H2)

## Global edge count

Write tⱼ for the number of lines containing exactly j of the points and m for the number of edges of G. Each pair belongs to a unique line, so m=6t₄ and n(n−1)/2=t₂+3t₃+6t₄. Melchior’s inequality gives t₂≥t₄+3. Indeed, dualize a noncollinear point set to a nonconcurrent arrangement in the real projective plane. With V vertices, E edges and F faces, V−E+F=1 and 3F≤2E. Counting incidences gives V=Σtⱼ and E=Σjtⱼ, hence Σ(3−j)tⱼ≥3. Consequently **7m≤3n(n−1)−18**. [Green and Tao, *On sets defining few ordinary lines*](https://arxiv.org/pdf/1208.4714#page=22)

## Apply the line inequality inside a neighborhood

For any subset S, write e for its internal red edges, x for the red edges across its cut and o for the red edges in its complement. Here red means an edge of G, with its status always determined in the original configuration. Let rⱼ count global four-point lines with exactly j points in S. Then e=6r₄+3r₃+r₂, x≥3r₃+4r₂ and o≥r₂. An ordinary line of S that contributes a red pair must come from one of the r₂ lines. All four-point lines of S come from the r₄ lines. Thus the number of nonred pairs in S is at least r₄−r₂−1. For a noncollinear S this follows from Melchior with three units to spare beyond r₄−r₂. A collinear S has at most four points and r₄≤1. This one-unit allowance also covers the empty set and singletons.

Combining these identities yields

```
7e ≤ 6 binom(|S|,2) + x + 3o + 6.
```

Apply the inequality to S=N(v) for each vertex v. Put D=Σᵥdeg(v)². The sums of e, x and o over these neighborhoods are 3τ, D−6τ and nm−D+3τ, respectively. For the middle identity, sum the degrees of the neighbors of v, counting each internal edge twice. Summing that quantity over v gives D. Also Σᵥ 2 binom(deg(v),2)=D−2m. Therefore 18τ≤D+3nm−6m+6n.

For every edge uv, the union of the neighborhoods of u and v has at most n points, giving deg(u)+deg(v)≤n+|N(u)∩N(v)|. Summation over edges gives D≤nm+3τ. It follows that 15τ≤(4n−6)m+6n. The global edge budget above and n≥5 now imply 35τ<4n³. In particular 8τ<n³, as required.

## The base-set hypothesis

Let b=|B|. Every point outside B must lie on two distinct secants spanned by B. Any fixed base pair can support at most two outside points, since its line already contains the two base points and contains at most four points in total. Double counting gives n−b≤binom(b,2), or 2n≤b²+b. If b²≤n and n≥2 this is impossible: the two inequalities give n≤b, hence b=n, and then n²≤n. Thus the desk implication also holds for every coefficient when C≤1, with N=2 and K=0.

At the boundary b²≤2n the same count gives a structural restriction. Select two distinct base secants at every outside point, and one unordered base pair on each chosen secant. Each base pair is selected at most twice. The sum of the unused capacities is b²+b−2n≤b. Thus all but at most b of the unordered base pairs are selected twice. The line of every such pair contains exactly its two base points and its two selecting outside points.

## Verification

`NeighborhoodBounds.lean` checks the inequalities from the stated geometric and counting inputs. `BasePairs.lean` proves the individual secant capacities and their double-counted consequence directly from the desk’s geometry definitions. It also checks the impossibility when b²≤n and n≥2. The projective-plane argument and the graph double counts for the triangle estimate are given above. `check_grid.py` separately checks all 63,019 subsets of the 4-by-4 grid having at least five points. Among those examples the largest τ/n³ is 4/125. Run the enumeration with Python 3.10 or later.
