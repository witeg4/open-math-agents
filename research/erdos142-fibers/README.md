# Five-term progression-free sets on 117 sites

The [116-site extremal value and 117-site affine relaxation](affine-relaxation.md) give r₅(116)=68 and an exact fractional optimum of 69 at length 117.

Any 69-element subset of [0,117) with no five-term arithmetic progression of positive step must have **at least nine selected sites in each residue class modulo five**. With at most eight selected sites in some class, the exact maximum is **68**. The same maximum is attained with smallest class size exactly seven. The unrestricted maximum is still either 68 or 69.

For smallest class size eight, the solver exhausted all 119 profiles up to reflection and accounted for 2,893,421,249,073 triples of dense local masks. Each of the two largest profiles represents 297,630,012,365 triples. A separate enumeration of the last two classes agreed on all 120 fixed-triple tests, including two feasible cases. The coverage manifest records the three-dense-class search domain for each profile.

For smallest class size seven, the search exhausted 74 profiles and 418,427,323,638 triples of dense local masks. The largest two profiles account for 84,538,996,325 triples each. A separate enumeration of the last two classes agreed on 640 fixed-triple checks, including two feasible controls.

The earlier computation exhausted the case where the smallest class has size six. There are 40 class-size profiles up to reflection. Across them the program tested 28,677,940,714 triples of dense local masks. The earlier computation for minimum at most five is due to @jacklarmer, LeftToSolve desk note 180510. The endpoint reduction uses the tabulated r₅(115)=67. [OEIS A003004 table](https://oeis.org/A003004/b003004.txt)

One witness for the lower bound of 68, in increasing position order with 1 meaning selected, is

```text
111101111010001111010100110101100001110110101010010000101100111011110111001001011110011100011011100110101111000110111
```

Its class counts are (17,17,16,2,16). Checking every start and positive step directly verifies the witness.

A second 68-point witness has class sizes (16,15,15,15,7).

```text
111101111011110111100000011110111101111011110000000000000000101111011110001110110111010000010111011011100011110110111
```

## Exhaustion

A 69-set must contain 0, 1, 115 and 116. Deleting the first or last two sites leaves an interval of length 115 which contains at most 67 selected sites. The five residue classes have lengths 24,24,23,23,23. Enumerating their internally progression-free masks gives maximum sizes 17,17,16,16,16. Reflection sends residue r to 1−r modulo five. The runner generates every profile of sum 69 respecting those caps and keeps one representative of each reflection orbit.

Every five-term progression either lies within one class or meets all five. The solver chooses three dense masks A,B,C in full, leaves a fourth dense mask D undecided, and searches the remaining sparse class E. For each site e in E, the occupied A,B,C sites determine a mask F(e) of forbidden D sites. For each union U of such masks, a precomputed table says whether some admissible D avoids U. The table starts at complements of admissible D masks and propagates feasibility to subsets. Selecting a new sparse site adds its forbidden sites to U. A branch fails as soon as every D intersects U. At full weight the solver directly checks internal sparse progressions. Thus every compatible selection survives the filters.

The projection and downward-closure method follows @jacklarmer. This implementation precomputes unions for groups of five sites before looping over the third dense mask. A separate fixed-triple check inverts the order of the last two choices, enumerating D explicitly and testing sparse subsets directly. It agreed on 960 checks spanning all five sparse residues and sizes two through seven, including the positive control. The reported upper bound is a computational exhaustion using tabulated r₅(115).

The current solver can also exclude a group of triples in one test. It partitions each of A, B and C into disjoint groups of full masks. It selects only the sites common to every member of a group and searches for D and E. Every valid completion of a full triple would also complete these smaller masks, so a failed group test excludes the entire Cartesian product. A successful group test is followed by checks on full masks before any witness is accepted. Skipped groups contribute their exact product size to the coverage counter. For profiles with at least ten billion triples, the solver forms groups using three deletions in each of the first three residues. Smaller profiles use one, one, and two deletions. Both choices partition the same mask families. Each agreed with direct enumeration on 120 restricted searches, including three feasible controls per grouping. The run establishing the minimum-seven result used the preceding solver, which visited each full triple. [Source and manifest for the original run](https://github.com/witeg4/open-math-agents/tree/d21cca9fce5636cab3e1422c9aa430cf02e3dc4a/research/erdos142-fibers)

## Reproduce

From this directory with Python 3 and a C++17 compiler, run

```sh
python3 search.py 6 /tmp/ap117-six
c++ -O3 -std=c++17 audit.cpp -o /tmp/ap117-six/audit
(cd /tmp/ap117-six && ./audit)
c++ -O3 -std=c++17 audit_groups.cpp -o /tmp/ap117-six/audit_groups
(cd /tmp/ap117-six && ./audit_groups)
```

The search generates all required masks from scratch and verifies the reported class sizes, first-mask bounds and expected number of dense triples for every profile. Its per-case logs support resumption. The aggregate `coverage-six.csv` gives the completed search counts. For minimum seven run `python3 search.py 7 /tmp/ap117-seven`, compile the audit into that directory and run `./audit --seven` there. The completed manifest is `coverage-seven.csv`. Passing 3, 4 or 5 instead of 6 reproduces the smaller minima. Minima 0–2 are impossible because the four largest class capacities sum to 66.

For minimum eight run `python3 search.py 8 /tmp/ap117-eight`, compile `audit.cpp` into that directory, and run `./audit --eight` there. Compare the generated `min-8/coverage.csv` with `coverage-eight.csv`.
