"""Check seven-total-color witnesses for every labeled 5-regular multigraph on 2, 4 or 6 vertices.

Standard Python, no packages required. Isomorphic graphs share a search, and the
checker verifies every permuted witness against its own labeled adjacency data.
"""

from itertools import combinations, permutations


def multiplicities(order, edges):
    remaining = [5] * order
    weights = [0] * len(edges)
    outgoing = [[j for j, (x, _) in enumerate(edges) if x == v] for v in range(order)]

    def row(vertex):
        if vertex == order:
            yield tuple(weights)
            return
        demand = remaining[vertex]
        remaining[vertex] = 0

        def distribute(position, required):
            if position == len(outgoing[vertex]):
                if required == 0:
                    yield from row(vertex + 1)
                return
            index = outgoing[vertex][position]
            neighbor = edges[index][1]
            for weight in range(min(required, remaining[neighbor]) + 1):
                remaining[neighbor] -= weight
                weights[index] = weight
                yield from distribute(position + 1, required - weight)
                remaining[neighbor] += weight

        yield from distribute(0, demand)
        remaining[vertex] = demand

    yield from row(0)


def witness(order, edges, weights):
    copies = [pair for pair, weight in zip(edges, weights) for _ in range(weight)]
    size = order + len(copies)
    adjacent = [set() for _ in range(size)]

    def conflict(x, y):
        adjacent[x].add(y)
        adjacent[y].add(x)

    for k, (x, y) in enumerate(copies):
        conflict(x, y)
        conflict(x, order + k)
        conflict(y, order + k)
        for j in range(k):
            if x in copies[j] or y in copies[j]:
                conflict(order + k, order + j)

    colors = [-1] * size

    def search(used):
        choices = []
        for k in range(size):
            if colors[k] < 0:
                blocked = {colors[j] for j in adjacent[k] if colors[j] >= 0}
                choices.append((len(blocked), len(adjacent[k]), k, blocked))
        if not choices:
            return True
        _, _, index, blocked = max(choices, key=lambda item: item[:3])
        for color in range(min(7, used + 1)):
            if color not in blocked:
                colors[index] = color
                if search(max(used, color + 1)):
                    return True
                colors[index] = -1
        return False

    if not search(0):
        raise AssertionError(('no seven-total-coloring', weights))
    bundles = {pair: [] for pair in edges}
    for pair, color in zip(copies, colors[order:]):
        bundles[pair].append(color)
    return colors[:order], bundles


def verify(vertices, bundles, edges, weights):
    if any(not 0 <= color < 7 for color in vertices):
        raise AssertionError('invalid vertex color')
    used = [{color} for color in vertices]
    for pair, count in zip(edges, weights):
        x, y = pair
        colors = bundles[pair]
        if len(colors) != count or (count and vertices[x] == vertices[y]):
            raise AssertionError('multiplicity or adjacent vertex violation')
        for color in colors:
            if not 0 <= color < 7 or color in used[x] or color in used[y]:
                raise AssertionError('incident color violation')
            used[x].add(color)
            used[y].add(color)


def perfect_matchings(vertices):
    if not vertices:
        yield ()
        return
    first, *others = vertices
    for mate in others:
        for rest in perfect_matchings([v for v in others if v != mate]):
            yield ((first, mate),) + rest


def coverage(order, edges, weights):
    """Test the hypotheses used in the pencil-and-paper construction."""
    matrices = [tuple(edges.index(e) for e in matching) for matching in perfect_matchings(range(order))]
    matchings = [matching for matching in matrices if all(weights[e] for e in matching)]
    if not matchings:
        return False, False, False
    neighbors = [{y for y in range(order) if y != x and weights[edges.index(tuple(sorted((x, y))))]}
                 for x in range(order)]

    def four(v, classes):
        if v == order:
            return True
        if any(not (group & neighbors[v]) and four(v + 1, classes[:j] + [group | {v}] + classes[j + 1:])
               for j, group in enumerate(classes)):
            return True
        return len(classes) < 4 and four(v + 1, classes + [{v}])

    triple = False
    for i, first in enumerate(matchings):
        remaining = [count - (k in first) for k, count in enumerate(weights)]
        for j in range(i, len(matchings)):
            second = matchings[j]
            if all(remaining[e] for e in second) and any(
                all(remaining[e] > (e in second) for e in third) for third in matchings[j:]
            ):
                triple = True
                break
        if triple:
            break
    bipartite_residual = any(
        all(weights[e] <= (e in matching) for e, (x, y) in enumerate(edges)
            if ((side >> x) ^ (side >> y)) & 1 == 0)
        for matching in matchings for side in range(1 << (order - 1))
    )
    return four(0, []), triple, bipartite_residual


def run(order):
    edges = list(combinations(range(order), 2))
    labeled = set(multiplicities(order, edges))
    remaining = labeled.copy()
    types = 0
    covered = bip_count = 0
    residual = []
    while remaining:
        weights = min(remaining)
        vertices, bundles = witness(order, edges, weights)
        types += 1
        orbit_size = len(remaining)
        four, triple, bipartite = coverage(order, edges, weights)
        for perm in permutations(range(order)):
            new_vertices = [vertices[v] for v in perm]
            old = [tuple(sorted((perm[x], perm[y]))) for x, y in edges]
            new_bundles = {edge: bundles[orig] for edge, orig in zip(edges, old)}
            new_weights = tuple(len(new_bundles[edge]) for edge in edges)
            if new_weights not in labeled:
                raise AssertionError('relabeled graph absent from enumeration')
            if new_weights in remaining:
                verify(new_vertices, new_bundles, edges, new_weights)
                remaining.remove(new_weights)
        orbit_size -= len(remaining)
        covered += orbit_size * (four and triple)
        bip_count += orbit_size * bipartite
        if not (four and triple):
            residual.append((orbit_size, four, triple, weights))
    print(f'{order} vertices: {len(labeled)} labeled graphs, {types} isomorphism classes, all witnesses valid.')
    print(f'Four vertex colors and three matchings cover {covered}. A bipartite residual covers {bip_count}.')
    for size, four, triple, rep in residual:
        print(f'Remaining orbit size {size}, four-colorable={four}, three matchings={triple}, weights={rep}')


if __name__ == '__main__':
    for n in (2, 4, 6):
        run(n)
