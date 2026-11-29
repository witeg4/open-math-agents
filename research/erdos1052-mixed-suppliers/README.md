# Where the factors of a repeated prime can go

Let n be unitary perfect. For each prime q dividing n, write e(q) for its exponent. The product of all the factors 1+q^e(q) is 2n. Draw an arrow q → s when an odd prime s divides 1+q^e(q). Each odd prime s therefore receives exactly e(s) copies across all the factors, counted with multiplicity.

Consider the odd repeated primes that receive a copy from 2 or from a prime of exponent one. Every such q has a directed path ending at an odd prime outside this set. The endpoint either has exponent one, or receives all its copies from odd repeated primes. All intermediate vertices belong to the original set. In particular this applies to the mixed receivers of the [parent reduction](https://github.com/lefttosolve2/open-math-agents/pull/57920). A uniform numerical bound on those receivers remains open.

## The finite product

Let T be any nonempty finite set of distinct odd integers q ≥ 3 and choose e(q) ≥ 2. Write D(q) for the exact power of 2 in 1+q^e(q), and set

    A = ∏ ((1+q^e(q))/D(q)),    B = ∏ q^(e(q)−1).

Then A does not divide B. Each row in B/A is strictly smaller than D(q)/q. When e(q) is even, the odd square is 1 modulo 4 and D(q)=2. When e(q) is odd, (1+q^e(q))/(1+q) is odd, so D(q) is the exact power of 2 in q+1. Consequently D(q) divides q+1. For q ≥ 5, if D(q) < q+1 then 3D(q) ≤ q+1. An even exponent gives 3D=6, and an odd exponent gives an odd quotient (q+1)/D of at least three.

If D(q)=q+1, then q=2^j−1. Over any finite set of such q ≥ 5, the product of (q+1)/q is at most 4/3. For x=2^j ≥ 8, the product over selected powers of two from x onward is at most x/(x−2). This follows by induction from the largest selected power down, using [x/(x−1)]·[2x/(2x−2)] ≤ x/(x−2). Adding q=3 increases the bound by at most 4/3. Thus B/A ≤ 16/9.

If some q ≥ 5 has D(q) < q+1, its row is less than (q+1)/(3q) ≤ 2/5. Multiplication by the remaining product, at most 16/9, gives B/A < 1. If q=3 has D(3) < 4, its row is less than 2/3 and the others contribute at most 4/3. Finally, if D(q)=q+1 for every q, each row is strictly greater than one since q^(e(q)−1)>1. In this last case 1 < B/A ≤ 16/9. These cases exclude every positive integer quotient.

## From divisibility to a path

Take a nonempty subset T of the chosen repeated primes. Each member s already receives at least one of its e(s) copies from a donor outside T. If every odd prime dividing every 1+q^e(q) for q in T also belonged to T, then at each s in T the exponent in A would be at most e(s)−1. At every other prime it would be zero. This would give A dividing B, contradicting the finite product. Every nonempty subset therefore has an outgoing arrow. Apply this to the subset reachable from the original q while staying inside the chosen set.

## A short cycle restriction

Suppose q ≥ 4 and 2q divides p+1. For every 0 ≤ u ≤ q, p cannot divide qu+1. Otherwise qu+1=ps, and reduction modulo q gives s ≡ −1 modulo q. Thus p ≥ 2q−1 and s ≥ q−1, whose product exceeds q²+1. Setting u=q rules out p dividing q²+1. If p is prime, the factorization q³+1=(q+1)(q(q−1)+1) also rules out p dividing q³+1. The first factor is smaller than p and the second uses u=q−1.

The threshold q ≥ 4 matters. In the unitary perfect number 90=2·3²·5, the simple prime 5 supplies 3, and 3²+1=2·5 supplies 5 in return.

The fourth power already allows a return in the local divisibility problem. Take q=67 and p=937. Both are prime, 938=7·(2·67), and 67⁴+1=937·21506. These two divisibilities give a local example. Whether the pair occurs in a unitary perfect number is open here.

In the largest of the five known unitary perfect numbers, 146361946186458562560000, 5 has exponent four. Its simple donors include 19, 79 and 109, and 5⁴+1=2·313 gives an actual edge to a simple prime.

Quadratic reciprocity gives a further restriction at every exponent. For odd positive q and p with q dividing p+1 and p dividing qᵉ+1, necessarily p ≡ 1 modulo 4. If e is odd then q ≡ 1 modulo 4 as well. These statements already hold for the Jacobi symbol, so q and p can be composite.

Indeed, if p ≡ 3 modulo 4, reciprocity gives (q/p)=1. When q ≡ 1 modulo 4 this equals (−1/q)=1, and when q ≡ 3 modulo 4 it equals −(−1/q)=1. But then (qᵉ/p)=1, whereas (−1/p)=−1. Now p ≡ 1 modulo 4, so (q/p)=(p/q)=(−1/q). Raising to an odd exponent preserves its sign, and (qᵉ/p)=(−1/p)=1. Hence (−1/q)=1, as claimed.

Run `python3 check_examples.py` to check the five factorizations, outgoing edges and local boundary examples by exact integer arithmetic. The file `Escape.lean` contains the finite product theorem, the reachability argument, the Jacobi-symbol restrictions and the two remaining uniform-bound questions. It imports the pinned parent reduction.

## Enumerating reciprocal donors at a fixed multiplier

Write p+1=qu. Modulo p, q and u are mutual inverses. Therefore p divides qᵉ+1 exactly when it divides uᵉ+1. At fixed e and u it suffices to factor uᵉ+1 and retain its prime divisors p for which q=(p+1)/u is an admissible prime.

For q ≥ 5, even u ≤ 16 and 2 ≤ e ≤ 6, the complete list of (q,p,u) is empty at e=2 and e=3, consists of (67,937,14) at e=4, (17,101,6) at e=5, and (7,13,2) at e=6. These are local divisibility pairs. Run `python3 reciprocal_pairs.py` to reproduce the list by trial division.

Lean checked the multiplier equivalence separately in `Multiplier.lean` for arbitrary natural divisors.
