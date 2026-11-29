"""Replay additional exclusions with recursively bounded donor weights."""
from pathlib import Path
import json
from even_abundance import run

def main():
    folder = Path(__file__).resolve().parent
    before = set(json.loads((folder/'remaining-at-53.json').read_text()))
    groups = json.loads((folder/'chain-at-56.json').read_text())
    total = 0
    for name, depth, fanout, ahead in [('chain-full56',2,24,7), ('chain-deeper56',4,32,10)]:
        for w, states in groups[name]:
            assert w in before
            result = run(w, 2**56, states, ahead, True, depth, fanout)
            assert result['visited'] == states and not result['cutoff'] and not result['visit limit']
            before.remove(w)
            total += states
    assert len(before) == 217
    print(f'Excluded 46 additional bases in {total} states; {len(before)} remain.')
    next_rows = json.loads((folder/'chain-at-58.json').read_text())
    for w, states in next_rows:
        assert w in before
        result = run(w, 2**58, states, 7, True, 2, 24)
        assert result['visited'] == states and not result['cutoff'] and not result['visit limit']
        before.remove(w)
    assert len(before) == 197 and sum(states for _, states in next_rows) == 24506
    print('Excluded 20 more bases in 24506 states at 2^58; 197 remain.')

    latest = json.loads((folder/'chain-at-60.json').read_text())
    for w, states in latest:
        assert w in before
        result = run(w, 2**60, states, 7, True, 2, 24)
        assert result['visited'] == states and not result['cutoff'] and not result['visit limit']
        before.remove(w)
    assert len(before) == 179 and sum(states for _, states in latest) == 14202
    print('Excluded 18 more bases in 14202 states at 2^60; 179 remain.')

if __name__ == '__main__':
    main()
