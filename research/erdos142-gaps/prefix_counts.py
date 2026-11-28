"""Exact prefix counts for the two intervals on either side of an empty block."""
from periodic_search import Formula, progression_rows


def negate(literal):
    return not literal if isinstance(literal, bool) else -literal


class PrefixFormula(Formula):
    def add(self, *literals):
        if any(value is True for value in literals):
            return
        clause = tuple(dict.fromkeys(value for value in literals if value is not False))
        if not any(-value in clause for value in clause):
            self.clauses.append(clause)


def interval(n, target, caps):
    f = PrefixFormula(n)
    for row in progression_rows(n, 5):
        f.add(*(-i - 1 for i in row))
    for step in range(1, min(n, 8) + 1):
        blocks = [list(range(i, n, step)) for i in range(step)]
        order = [i for block in blocks for i in block]
        bounds = [caps[len(block)] for block in blocks]
        total = sum(bounds)
        lower, upper = [0], [0]
        before = 0
        for block, bound in zip(blocks, bounds):
            for pos in range(1, len(block) + 1):
                upper.append(min(target, before + caps[pos]))
                lower.append(max(0, target - (total - before - bound + caps[len(block) - pos])))
            before += bound
        lower[-1] = upper[-1] = target
        if any(lo > hi for lo, hi in zip(lower, upper)):
            f.add()
            return f
        layers = [[f.fresh() for _ in range(lo + 1, hi + 1)] for lo, hi in zip(lower, upper)]

        def ge(pos, threshold):
            if threshold <= lower[pos]:
                return True
            if threshold > upper[pos]:
                return False
            return layers[pos][threshold - lower[pos] - 1]

        for pos, site in enumerate(order, 1):
            x = site + 1
            for threshold in range(lower[pos], upper[pos] + 2):
                a, b = ge(pos - 1, threshold), ge(pos - 1, threshold - 1)
                z = ge(pos, threshold)
                f.add(negate(a), z)
                f.add(negate(b), -x, z)
                f.add(negate(z), a, b)
                f.add(negate(z), a, x)
                f.add(negate(ge(pos, threshold + 1)), z)
        start = 0
        for block in blocks:
            m = len(block)
            for length in range(5, m + 1):
                cap = caps[length]
                if cap >= caps[length - 1] + 1 or (length < m and caps[length + 1] == cap):
                    continue
                for a in range(start, start + m - length + 1):
                    b = a + length
                    # The window contains at most cap points, so P_b <= P_a + cap.
                    for threshold in range(max(lower[b], lower[a] + 1 + cap),
                                           min(upper[b], upper[a] + 1 + cap) + 1):
                        f.add(negate(ge(b, threshold)), ge(a, threshold - cap))
                    f.add(negate(ge(b, lower[b])), ge(a, lower[b] - cap))
            start += m
    return f


def prefix_formula(gap, weight, left, quota, caps):
    result = PrefixFormula(117)
    for start, size, target in ((0, left, quota), (left + gap, 117 - left - gap, weight - quota)):
        part = interval(size, target, caps)
        offset = result.count - size

        def remap(literal):
            var = abs(literal)
            mapped = var + (start if var <= size else offset)
            return mapped if literal > 0 else -mapped

        result.clauses.extend(tuple(remap(v) for v in clause) for clause in part.clauses)
        result.count += part.count - size
    for i in range(left, left + gap):
        result.add(-i - 1)
    if weight == 69:
        for i in (0, 1, 115, 116):
            result.add(i + 1)
    for row in progression_rows(117, 5):
        if row[0] < left and row[-1] >= left + gap and all(i < left or i >= left + gap for i in row):
            result.add(*(-i - 1 for i in row))
    return result
