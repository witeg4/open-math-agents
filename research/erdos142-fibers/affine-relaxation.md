# The exact 116-site value and the affine relaxation at 117

**r₅(116)=68.** The following 116-bit word selects 68 sites, indexed from zero. Direct enumeration checks all 1,624 five-term progressions of positive step and finds none entirely selected.

```text
11110111100011011011110000100100001100110101111010000111100110001110111101001011110011001111011110100001111001110111
```

Deleting the last site of any 116-site set leaves an admissible set on 115 sites. The tabulated value r₅(115)=67 therefore gives the matching upper bound of 68. This argument uses the tabulated upper bound only at 115. [A003004 and references](https://oeis.org/A003004) · [Cariboni’s published witness table](https://oeis.org/A003004/a003004.txt)

**The affine-interval linear relaxation at 117 has optimum 69.** Put a variable xᵢ∈[0,1] on each site 0 through 116. For every positive-step arithmetic progression of length l<117 impose Σxᵢ≤r₅(l) on its sites. This includes all ordinary five-term constraints; a singleton is counted once.

Set xᵢ=1 at 0, 1, 115 and 116 and set every other coordinate to 65/113. The sum is exactly 69. For every l from 1 through 116 the accompanying certificate supplies an actual progression-free word of that length. On all 30,375 proper arithmetic intervals the checker verifies, using integer arithmetic, that the fractional sum on the interval is at most the size of the corresponding word. Thus the assignment satisfies the constraints even with the exact extremal numbers. Conversely the first 115 sites can carry at most 67, and the final two at most one each. Hence 69 is the optimum of the relaxation.

Its optimal face has dimension 112. The first, middle and last length-115 intervals force all four indicated endpoints to equal one at any optimum. The 113 other coordinates have fixed sum 65. If an interval contains e of these coordinates, with 0<e<113, its fractional sum has nonzero fractional part since 65 and 113 are coprime. Every such inequality has positive slack. Any remaining tight inequality is constant on the endpoint-and-sum affine subspace. A relative neighborhood of the displayed point therefore lies in the optimal face.

Run `python3 verify_affine_relaxation.py` to check the extremal witness at 116 and every affine inequality. The lower witnesses for 114 and 115 are drawn from Cariboni’s reference sets. The shorter words were obtained by restricting checked 117-site masks. The 116-site witness was found by a fixed-cardinality exchange search. The integer value r₅(117) is still between 68 and 69.
