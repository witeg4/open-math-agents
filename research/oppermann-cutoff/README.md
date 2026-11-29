# Prime witnesses at the finite Oppermann cutoff

For every integer $x$ from **70,499,999,998,977 through 70,500,000,000,000** inclusive, the theorem `OppermannCube.cutoff_1024` gives a prime $p$ with $x^2<p<x(x+1)$. The 1,024 consecutive indices form the upper end of the finite range verified computationally by Sorenson and Webster. The archive includes a separate theorem for the final 32 indices. [Published computation](https://doi.org/10.1007/s40993-024-00589-4)

Each row records an offset $d$ and a residue $b$. The candidate is $p=x^2+d$. The checker verifies $0<d<x$, puts $M=2^{31}$, and uses 30 modular squarings to check $b^{M/2}\equiv-1\pmod p$. Every prime divisor of $p$ is then $1\pmod M$.

The checker also verifies $p<M^3$ and writes $p=1+M(MP+S)$ with $0\le S<M$. A composite candidate would have factors $Ma+1$ and $Mb+1$, with $a,b>0$. The cube bound forces $a+b<M$, so $P=ab$ and $S=a+b$. Thus $P>0$ and $S^2-4P=(a-b)^2$. Each certificate rules out that possibility by an exact integer square-root calculation or by the sign of the discriminant.

`Root.lean` proves the prime-divisor congruence. `Cube.lean` proves the factor test. `Replay.lean` combines both and proves that a verified list covers all of its indices. The two `ReplayEdge` modules contain the witnesses and the final theorems. The data checks use `decide +kernel`.

## Reproduce the check

Use a formal-conjectures checkout at commit `9097e2f90e66d2f6244209cb1c07f7120d17ec53` with its Mathlib cache. It pins Lean 4.33.1 and Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`. From the directory containing this README, point `FC` at the checkout and run the following in a shell.

```sh
FC=/absolute/path/to/formal-conjectures
ARCHIVE=$(pwd -P)
BUILD=$(mktemp -d)
cp "$ARCHIVE/"*.lean "$BUILD/"
(
  cd "$FC" || exit 1
  lake env sh -ec '
    export LEAN_PATH="$1:$LEAN_PATH"
    cd "$1"
    for module in Cube Root Replay ReplayEdge32 ReplayEdge1024
    do
      lean -j1 -R . -o "$module.olean" "$module.lean"
    done
  ' sh "$BUILD"
)
```

The two `#print axioms` commands report `propext`, `Classical.choice` and `Quot.sound`.
