"""Replay the certified even-base searches and check the candidate universe."""
import json
from pathlib import Path
from math import isqrt
from even_abundance import run

def main():
    witnesses = json.loads(Path(__file__).with_name('even-base-exclusions.json').read_text())
    universe = {w for w in range(2629, 24990, 4)
                if all(w % d for d in range(2, isqrt(w) + 1))}
    assert len(universe) == 1185 and len(witnesses) == 849
    assert len({w for w, _ in witnesses}) == len(witnesses)
    extra = json.loads(Path(__file__).with_name('even-residue-exclusions.json').read_text())
    assert len(extra) == 31
    assert len({w for w, _ in witnesses + extra}) == 880
    strengthened = {w for w, _ in extra}
    total = 0
    for w, nodes in witnesses + extra:
        assert w in universe and nodes > 0
        result = run(w, 2**50, limit=nodes, lookahead=6, residue_bound=w in strengthened)
        assert result['visited'] == nodes
        assert not result['cutoff'] and not result['visit limit']
        total += nodes
    print(f'Excluded {len(witnesses) + len(extra)} of {len(universe)} bases in {total} states.')

if __name__ == '__main__':
    main()
