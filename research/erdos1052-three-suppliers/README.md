# Three suppliers for an odd prime in a unitary perfect number

Let n be unitary perfect and write eₚ for the exponent of p in n. A prime p supplies q if p divides n and q divides 1+p^eₚ. The assigned LeftToSolve step asks for a uniform bound on the number of repeated odd primes q≥5 with two distinct simple suppliers p<b and another, repeated supplier r. The step includes the divisibility of p+1 and b+1 by 2q and a congruence on the exponent at r. The uniform bound remains open.

## Counting the incoming factors

The unitary-perfect identity is ∏ₚ(1+p^eₚ)=2n. For odd q, the sum of the q-adic valuations of the individual factors on the left is exactly e_q. Consequently e_q≥3 in the assigned step. If e_q=3, the only suppliers are p,b,r and each supplies one copy of q. If e_q≥4, either at least four distinct primes supply q, or there are exactly three and at least one of their factors is divisible by q². These conclusions are proved in `lean/Loads.lean` and `lean/Profile.lean`.

The larger simple supplier satisfies b+1≥6q. Otherwise the two candidates would be 2q−1 and 4q−1. According as q is 2 or 1 modulo 3, one of them is a multiple of 3 exceeding 3. If q is 2 modulo 3, the same argument also gives p+1≥4q. The bounds are attained by the local supplier data q=5, p=19, b=29, r=13, eᵣ=2. This example establishes sharpness for the local divisibility constraints. The five known unitary perfect numbers realize none of these triples.

## A primitive successor outside every nonempty set of cubic receivers

Take any nonempty set T of the eligible primes having e_q=3. For q∈T let M(q)=q²−q+1, a factor of q³+1. Each M(q) exceeds 3q because q≥5. It is odd, and 9 never divides it, as can be seen by checking q modulo 9. For each s∈T, two distinct simple suppliers already account for two of the three available factors of s. No element of T is simple. Thus at most one copy of s can divide the product of M(q) over T.

If all non-3 prime factors of that product belonged to T, the product would divide 3^|T| times the product of q over T. Multiplying M(q)>3q gives the opposite strict inequality. Hence some q∈T has a prime divisor s of M(q) outside T with s≠3. As s divides q³+1 and is odd, the unitary identity implies s divides n. Modulo s we have q³=−1. An order smaller than six would therefore have to be two. But q²=1 and q²−q+1=0 imply q=2 and 3=0 modulo s. Consequently q has order six and s is 1 modulo 6. The argument applies to each nonempty subset, including a singleton. In particular a cubic receiver can reach a prime outside the cubic receivers by successive primitive-divisor steps. Otherwise its finite reachable set would violate the result.

## The exponent of 3

For every unitary perfect n, the exponent of 3 in n equals the sum of v₃(p+1)+v₃(eₚ) over prime divisors p with p≡2 modulo 3 and eₚ odd. This follows from the unitary identity and lifting the exponent in p^eₚ+1 at 3. Each eligible cubic receiver q≡2 modulo 3 uses at least two units of this budget. The exact identity is proved in `lean/ThreeExact.lean`.

The Lean modules import the merged Erdős 1052 root reduction for its unitary-divisor product formula. The computations for the known examples can be run with `python3 check_examples.py`.

If v₃(n)≤2 and an eligible cube q is 2 modulo 3, its row absorbs the entire budget at 3. Every other prime divisor congruent to 2 modulo 3 has even exponent. In particular the exponent a at 2 is even. The odd number 2ᵃ+1 is then 2 modulo 3, so it has a prime factor z congruent to 2 modulo 3. This factor divides n. The binary row cannot supply q, because the three suppliers of q are already identified and all are odd. Hence z differs from q, has positive even exponent, and differs from 2 and 3. Thus 3, q and z are three distinct repeated odd primes. The kernel-checked theorem `MultiSupplier.companion` gives z from the cubic and budget hypotheses, binary membership, and the exclusion of the binary row as a supplier of q.

The kernel-checked theorem `MultiSupplier.companion_of_profile` in `lean/CompanionTarget.lean` derives binary membership and the exclusion of the binary supplier from the unitary-perfect and supplier hypotheses. It imports the merged evenness theorem, alongside the local profile and companion proofs.
