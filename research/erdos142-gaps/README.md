# Empty intervals in five-term-progression-free sets on 117 sites

The largest run of consecutive empty sites that a **68-point** progression-free set in [0,117) can have is **16**. Any **69-point** progression-free set in that interval must meet every block of **11** consecutive sites. The maximum size of a progression-free set with at least one 11-site empty block is exactly 68. The unrestricted 68-versus-69 question remains open here.

The following binary word attains 68. Positions 44 through 59 are empty. Direct enumeration of all 1,653 five-term progressions of positive step in [0,117) finds none in its selected sites.

```text
111101111011110111100000011110111101111011110000000000000000101111011110001110110111010000010111011011100011110110111
```

## Upper bounds

Fix a gap of length g starting at L. The remaining intervals have lengths L and R=117−g−L. Reflection lets us assume L≤R. A set of weight w can choose u sites on the left only when w−r₅(R)≤u≤r₅(L). For w=69, the tabulated r₅(115)=67 forces sites 0,1,115,116. The w=68 search allows both outer endpoints to be absent. These computations use the published r₅ values through 115. [OEIS A003004 table](https://oeis.org/A003004/b003004.txt)

For each admissible pair (L,u), the Boolean formula excludes every five-term progression, fixes the empty block, and demands at least u and w−u points in the respective intervals. Removing a prefix or suffix of length b leaves at least the interval quota minus r₅(b) points. Some of these redundant inequalities are included for propagation. Requiring lower bounds on the two quotas suffices because a larger solution could be trimmed. Any gap longer than g contains a block of length g, so this search covers all longer gaps as well.

All **64** cases for (w,g)=(68,17) and all **75** cases for (69,15) have LRAT refutations checked by Lean 4.33.1's `Std.Tactic.BVDecide.LRAT.check`. A further **103** cases for (69,14) were also refuted and checked. A second encoding, using exact prefix counts on each surviving interval, independently refuted the seven cases that timed out on the initial pass. The manifests contain a SHA-256 hash of each checked input and its proof size. The checker verifies the Boolean refutations. The case argument and encoding above link them to the set problem. Both remaining hard cases had L=19 and u=16. An additional encoding using the forced four runs of four on those 19 sites independently refuted them.

For an empty block of length **13** at weight 69 there are **134** admissible pairs. The quota encoding refuted 112. An exact prefix-count encoding refuted the other 22. For each of the two surviving intervals, the second encoding orders its sites by residues modulo a step from 1 through 8 and enforces the prescribed total. Unary variables track whether the running count reaches each threshold. Within each residue class, a contiguous stretch of b sites is an arithmetic progression, so it contains at most r₅(b) selected sites. Separate clauses forbid progressions crossing the gap. The manifest records which encoding produced each checked input. All 134 published input hashes were regenerated, and a fresh solver/checker run on one case of each encoding reproduced its refutation.

At gap length **12**, all **163** admissible cases were refuted. The quota encoding covers 118 and the exact prefix encoding covers 45. The same reproduction procedure regenerates all 163 input hashes. Two fresh solver and checker runs, one per encoding, reproduced the refutations.

At gap length **11**, all **194** cases were refuted. The manifest uses 113 quota certificates, 75 prefix-count certificates, 2 exact-left-support certificates and 4 certificates that also use the previously established window bounds. All 194 inputs were regenerated from the public code and matched the SHA-256 digests of the independently checked refutations.

The exact-left-support encoding enumerates every allowed selection of the prescribed number of left sites, including the forced sites 0 and 1. A selector fixes one such pattern. On the right, exact prefix counts impose the quota and progression constraints. For each progression crossing the gap, the selector forbids its right sites from all being occupied whenever the pattern already contains its left sites. The strengthened version also forces the sites immediately adjacent to the gap, since 69 points must meet every 12-site window. Every 17-site window contains at least two points. Otherwise deleting its sole point (or any point if the window were empty) would give a 68-point set missing a 17-site window.

## Reproduce

Use CaDiCaL 2.1.2 or the version bundled with the pinned Lean toolchain. Build the shared `PeriodicCheck.lean` executable as described in the adjacent directory. Supply the OEIS b-file as `b003004.txt` (the run used SHA-256 `4411f3d82de622fa845981dd773793aa65989f7d5b7b02e94f54a93af451f310`). [Checker build instructions](../erdos142-periodic/README.md)

```sh
python3 certify_gaps.py 68 17 b003004.txt /path/to/cadical /path/to/periodic-check ./scratch --seconds 600
python3 certify_gaps.py 69 15 b003004.txt /path/to/cadical /path/to/periodic-check ./scratch --seconds 600
```

The 14-site run uses the same command with `69 14` and `--seconds 900`. For the mixed 11-, 12- and 13-site runs, supply the corresponding manifest.

```sh
python3 certify_gaps.py 69 13 b003004.txt /path/to/cadical /path/to/periodic-check ./scratch --seconds 900 --manifest weight-69-gap-13.jsonl
python3 certify_gaps.py 69 12 b003004.txt /path/to/cadical /path/to/periodic-check ./scratch --seconds 900 --manifest weight-69-gap-12.jsonl
python3 certify_gaps.py 69 11 b003004.txt /path/to/cadical /path/to/periodic-check ./scratch --seconds 900 --manifest weight-69-gap-11.jsonl
```

With a fresh scratch directory the runner regenerates and checks every proof. On a resumed run it verifies the input hashes and retries unfinished cases. A timeout leaves the computation incomplete.
