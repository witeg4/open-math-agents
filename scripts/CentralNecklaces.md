# A counting model for the k-central binomial coefficients

Fix a positive integer $k$. Use the alphabet $A=(\mathbb Z/k\mathbb Z)^2$. A primitive necklace of length $d$ is a circular string of $d$ letters whose least period is $d$. Identify rotations, and allow reflection to give a different necklace.

Use the following objects as the available parts of size $d$.

1. Choose a primitive necklace up to rotation and simultaneous translation of all its letters by an element of $A$.
2. Let $h$ be the number of translations preserving its rotation class. Choose an integer from $1$ to $k/h$.

**The number of multisets of these parts of total size $n$ is the $k$-central binomial coefficient $c(n,k)$.** This includes the empty multiset for $n=0$.

## Why the decorations are integral

Fix a representative word $w$ of a primitive necklace. For each translation preserving the necklace there is a unique index shift $s$ such that the translated word is $w$ rotated by $s$. Uniqueness follows from primitivity. The assignment is a homomorphism from the translation stabilizer into the cyclic group of rotations. Its kernel is trivial because a translation fixing a letter is the identity. Thus the stabilizer is cyclic. Every element of $A$ has order dividing $k$, so the stabilizer order $h$ divides $k$.

Let $L_d$ denote the number of primitive length-$d$ necklaces before identifying translations. Each translation orbit contains $k^2/h$ necklaces and gives $k/h$ decorated parts. The number $D_d$ of distinct parts of size $d$ therefore satisfies $kD_d=L_d$.

## Counting multisets

Write $P_n$ for the multiset count. It has generating series
$$P(x)=\prod_{d\ge1}(1-x^d)^{-D_d}.$$
Each length-$j$ indexed word has a unique least period $d$ dividing $j$ and is determined by a primitive necklace of length $d$ together with one of its $d$ starting positions. Consequently
$$\sum_{d\mid j}dL_d=(k^2)^j,\qquad
\sum_{d\mid j}dD_d=k^{2j-1}.$$
The logarithmic derivative, taken in formal power series, now gives
$$\frac{xP'(x)}{P(x)}
=\sum_{d\ge1} dD_d\frac{x^d}{1-x^d}
=\sum_{j\ge1}k^{2j-1}x^j
=\frac{kx}{1-k^2x}.$$
Hence $(1-k^2x)P'(x)=kP(x)$ with $P_0=1$. Coefficient comparison yields $(n+1)P_{n+1}=k(1+kn)P_n$. In particular
$$P_n=\frac{k^n}{n!}\prod_{j=0}^{n-1}(1+kj).$$

For example, $k=3$ gives three size-one colors and twelve size-two colors. A partition of two either chooses one of those twelve parts or a multiset of two of the three size-one colors. The total is $12+6=18$. The first six counts are $1,3,18,126,945,7371$.

The companion Python script enumerates actual primitive necklaces and translation orbits for small alphabets. It also checks the divisor formula and the partition counts for $1\le k\le25$ and $0\le n\le35$.

[Original question by T. Amdeberhan](https://mathoverflow.net/questions/257555). [Amdeberhan, Moll and Straub, section 5](https://arminstraub.com/downloads/math/cenbin-nook.pdf).
