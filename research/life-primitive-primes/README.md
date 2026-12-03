# Primitive prime divisors in the four-live-row Life sequence

For each generation 0 through 8,191, the integer encoded by the pattern has a prime divisor that divides no earlier term. This is a finite verification of the conjecture recorded in [OEIS A270072](https://oeis.org/A270072). The starting state is four adjacent infinite live rows. All horizontal coordinates in a row stay equal. If the three adjacent row states are L, C, R, the ordinary Life neighbour count is 3L+2C+3R. A row is alive in the next state exactly when one of the three rows is alive now.

At each step the outermost live rows expand one position in either direction. Starting at 15 (binary 1111), represent the enlarged row window by the three words a, 2a, 4a. Their bitwise exclusive-or keeps population one or three. Subtract their bitwise triple intersection to remove the population-three positions. The verifier also simulates the ordinary neighbour rule independently for the first 128 generations.

For each term aᵢ compute the product of all earlier terms modulo aᵢ. A balanced product tree computes all the residues. At a node with left product L, right product R and incoming prefix P reduced modulo LR, pass P modulo L to the left child and PL modulo R to the right child. Repeatedly divide aᵢ by its gcd with the prefix residue until they are coprime. A remaining divisor greater than one must contain a prime absent from every earlier term. This avoids primality assumptions and large integer factorization.

[Primitive.lean](Primitive.lean) proves the coprime-divisor criterion for every sequence and uses explicit divisors to kernel-check all generations 0 through 63. [verify.py](verify.py) reproduces the longer check. Standard Python verified generations 0–1023. GMP was used for 0–8191.

```sh
python3 verify.py 1024
python3 verify.py 8192 --gmp
```

The computation follows the source’s evolution rule. The other contributor’s [statement PR](https://github.com/lefttosolve2/open-math-agents/pull/111646) remains separate from this finite check.
