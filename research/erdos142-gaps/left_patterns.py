"""Exact small left intervals for the 69-point problem with an eleven-site gap."""
from itertools import combinations

from periodic_search import progression_rows
from prefix_counts import PrefixFormula, interval


def left_patterns(length, weight, flanked):
    progressions = [sum(1 << i for i in row) for row in progression_rows(length, 5)]
    # Sites 0 and 1 occur in every 69-set. The no-12-gap result also fixes
    # the last left site when using the flanked encoding.
    removable = range(2, length - int(flanked))
    for missing in combinations(removable, length - weight):
        mask = (1 << length) - 1 - sum(1 << i for i in missing)
        if all(mask & row != row for row in progressions):
            yield mask


def left_formula(gap, weight, left, quota, caps, flanked=False):
    if (gap, weight) != (11, 69):
        raise ValueError("Left-pattern certificates here cover weight 69 and gap 11.")
    offset = left + gap
    right = 117 - offset
    masks = list(left_patterns(left, quota, flanked))
    f = PrefixFormula(117)
    right_formula = interval(right, weight - quota, caps)
    auxiliary_offset = f.count - right

    def remap(literal):
        variable = abs(literal)
        mapped = variable + (offset if variable <= right else auxiliary_offset)
        return mapped if literal > 0 else -mapped

    for clause in right_formula.clauses:
        f.clauses.append(tuple(remap(literal) for literal in clause))
    f.count += right_formula.count - right
    for i in range(left, offset):
        f.add(-i - 1)
    for i in (115, 116):
        f.add(i + 1)

    selectors = [f.fresh() for _ in masks]
    f.add(*selectors)
    for i in range(left):
        signs = [bool(mask >> i & 1) for mask in masks]
        if len(set(signs)) == 1:
            f.add(i + 1 if signs[0] else -i - 1)
        else:
            for selector, present in zip(selectors, signs):
                f.add(-selector, i + 1 if present else -i - 1)

    # For a given left support, a crossing progression forbids its entire
    # right part exactly when all required left sites are selected.
    forbidden = {}
    for row in progression_rows(117, 5):
        if row[0] >= left or row[-1] < offset or any(left <= i < offset for i in row):
            continue
        required = sum(1 << i for i in row if i < left)
        clause = tuple(-i - 1 for i in row if i >= offset)
        eligible = forbidden.setdefault(clause, set())
        eligible.update(j for j, mask in enumerate(masks) if mask & required == required)
    for clause, eligible in forbidden.items():
        if len(eligible) == len(masks):
            f.add(*clause)
        else:
            for j in sorted(eligible):
                f.add(-selectors[j], *clause)

    if flanked:
        for start in range(117 - 12 + 1):
            f.add(*(i + 1 for i in range(start, start + 12) if not left <= i < offset))
        for start in range(117 - 17 + 1):
            sites = [i for i in range(start, start + 17) if not left <= i < offset]
            for removed in sites:
                f.add(*(i + 1 for i in sites if i != removed))
    return f
