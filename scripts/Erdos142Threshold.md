# The first failure of the disjoint-block bound

For k ≥ 2 let p be its least prime factor. For all 0 ≤ N ≤ p(k−1),
the largest size r_k(N) of a subset of [1,N] without a nonconstant
k-term arithmetic progression is N−⌊N/k⌋. At N₀=p(k−1)+1, its value is
N₀−p, one below this formula.

The disjoint blocks of k consecutive integers force at least ⌊N/k⌋ missing
points. When N≤p(k−1), deleting multiples of k attains that bound.
Indeed an available k-term progression has positive step d with
1+(k−1)d ≤ N, hence d<p. Its step is coprime to k, so its k terms hit
every residue modulo k, including zero.

At N₀, the progression 1,1+p,…,1+(k−1)p forces some missing point x.
On either side of that point partition as many consecutive blocks of
length k as possible. The left and right lengths L=x−1 and R=N₀−x are
multiples of p, and L+R=p(k−1). Their remainders mod k are multiples of
p as p divides k. Each is at most k−p, so their sum, congruent to k−p
mod k, cannot be 2k−p. It equals k−p. Thus ⌊L/k⌋+⌊R/k⌋=p−1.
Together with x, at least p points are missing. The construction at
N₀−1 supplies a set of N₀−p elements in [1,N₀].

The result is an exact finite range in which k may vary with N. The
fixed-k asymptotic in Erdős #142 remains open in this argument.

The boundary also gives the mixed van der Waerden number with one length-k
color and p−1 length-two colors. Each of those p−1 colors can cover at most
one point. Landman, Robertson and Culver treat this family in
[Some New Exact van der Waerden Numbers](https://arxiv.org/abs/math/0507019).
The accompanying Lean proof works directly with the project's extremal number.
