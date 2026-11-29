"""Prime exponent constraints from the limited factors 7, 13, 17, and 37."""
from fractions import Fraction
from math import gcd
from check import CUTOFF, SCALE, WHEEL

ROOM = (13, 17, 37)
NEED = Fraction(2705139, 1026115376)


def rational_upper(units):
    return Fraction(1, 29**2) + Fraction(units, SCALE) + Fraction(1, 2*(CUTOFF-1))


def contributions(p, omitted):
    # 13+1 has already supplied the unique factor 7 in the odd part of 2n.
    fallback_power = 4 if (1+p**3) % 7 == 0 else 3
    ordinary = SCALE//p**fallback_power + 1
    if p in omitted or p % 5 not in (1, 4):
        return ordinary, 0, 0
    mask = sum(1 << i for i, q in enumerate(ROOM) if (1+p*p) % q == 0)
    return ordinary, SCALE//(p*p)+1-ordinary, mask


def upper_by_groups(omitted):
    # Assign an exceptional square to its first scarce factor, if any.
    base = 0
    largest = [0]*len(ROOM)
    for p in range(41, CUTOFF):
        if gcd(p, WHEEL) != 1:
            continue
        ordinary, bonus, mask = contributions(p, omitted)
        base += ordinary
        if mask:
            group = (mask & -mask).bit_length()-1
            largest[group] = max(largest[group], bonus)
        else:
            base += bonus
    return base, largest


def upper_by_masks(omitted, limit=None):
    # The states are (set of scarce factors used, number of selected squares).
    # An unlimited run needs only the first coordinate.
    states = {(0, 0): 0}
    for p in range(41, CUTOFF):
        if gcd(p, WHEEL) != 1:
            continue
        ordinary, bonus, mask = contributions(p, omitted)
        nxt = {key: units+ordinary for key, units in states.items()}
        if bonus:
            for (used, count), units in states.items():
                if used & mask or (limit is not None and count == limit):
                    continue
                key = (used | mask, 0 if limit is None else count+1)
                nxt[key] = max(nxt.get(key, 0), units+ordinary+bonus)
        states = nxt
    return max(states.values())


if __name__ == "__main__":
    for omitted in [(41,59), (41,61)]:
        base, bonus = upper_by_groups(omitted)
        units = base+sum(bonus)
        independent = upper_by_masks(omitted)
        assert independent <= units and rational_upper(units) < NEED
        print(omitted, "base",base,"bonuses",bonus,"units",units,"upper",rational_upper(units))
    for omitted, limit in [((),4), ((41,),11), ((59,61),8)]:
        units = upper_by_masks(omitted, limit)
        assert rational_upper(units) < NEED
        print(omitted, "at most",limit,"exact squares",units,"upper",rational_upper(units))
