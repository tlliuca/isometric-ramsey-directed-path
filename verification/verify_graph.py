"""Check whether every orientation of an input graph has a directed geodesic of length three.

Run with Python 3.10 or later and a JSON adjacency list whose vertices are numbered from zero.
The search enumerates orientations through a binary decision tree with forced-edge propagation.
"""
import argparse
import json
from collections import Counter, deque
from pathlib import Path


def read_graph(path):
    rows = json.loads(path.read_text(encoding="utf-8-sig"))
    if not isinstance(rows, list):
        raise ValueError("expected a list of adjacency lists")
    n = len(rows)
    graph = []
    for vertex, row in enumerate(rows):
        if not isinstance(row, list) or any(type(w) is not int or not 0 <= w < n for w in row):
            raise ValueError(f"invalid neighbor in row {vertex}")
        neighbors = set(row)
        if len(neighbors) != len(row) or vertex in neighbors:
            raise ValueError(f"duplicate neighbor or loop in row {vertex}")
        graph.append(neighbors)
    if any(u not in graph[v] for u in range(n) for v in graph[u]):
        raise ValueError("adjacency must be symmetric")
    return graph


def encoded_paths(graph):
    """Generate both directions of each length-three path whose endpoints are distance three."""
    n = len(graph)
    edges = [(u, v) for u in range(n) for v in sorted(graph[u]) if u < v]
    labels = {}
    for i, (u, v) in enumerate(edges, 1):
        labels[u, v] = i
        labels[v, u] = -i
    forbidden = []
    pair_distances = Counter()
    for source in range(n):
        distances = {source: 0}
        todo = deque([source])
        while todo:
            u = todo.popleft()
            for v in graph[u]:
                if v not in distances:
                    distances[v] = distances[u] + 1
                    todo.append(v)
        for target in range(source + 1, n):
            distance = distances.get(target)
            pair_distances[distance] += 1
            if distance != 3:
                continue
            for left in sorted(graph[source]):
                for right in sorted(graph[target] & graph[left]):
                    path = (labels[source, left], labels[left, right], labels[right, target])
                    # At least one arc of this path must be reversed to avoid a directed geodesic.
                    forbidden.append(tuple(-arc for arc in path))
                    forbidden.append(path)
    return edges, forbidden, pair_distances


def avoiding_orientation(edges, clauses):
    """Each decision fixes one edge. A clause with one available literal forces its edge."""
    n = len(edges)
    positive = [0] * n
    negative = [0] * n
    for index, clause in enumerate(clauses):
        for literal in clause:
            occurrence = positive if literal > 0 else negative
            occurrence[abs(literal) - 1] |= 1 << index
    stats = Counter()

    def visit(remaining, chosen, three, two, one):
        stats["nodes"] += 1

        def assign(var, upwards, remaining, chosen, three, two, one):
            true, false = positive[var], negative[var]
            if not upwards:
                true, false = false, true
            if one & false:
                return None
            touched = true | false
            return (remaining ^ (1 << var), chosen | ((1 << var) if upwards else 0),
                    three & ~touched, (two & ~touched) | (three & false),
                    (one & ~touched) | (two & false))

        while one:
            i = (one & -one).bit_length() - 1
            literal = next(lit for lit in clauses[i] if remaining & (1 << (abs(lit) - 1)))
            updated = assign(abs(literal) - 1, literal > 0, remaining, chosen, three, two, one)
            stats["forced"] += 1
            if updated is None:
                stats["contradictions"] += 1
                return None
            remaining, chosen, three, two, one = updated
        if not three and not two:
            return chosen
        # This heuristic only orders branches. Both directions are always explored.
        todo = remaining
        best = -1
        best_score = -1
        while todo:
            bit = todo & -todo
            todo ^= bit
            var = bit.bit_length() - 1
            a = 8 * (positive[var] & two).bit_count() + (positive[var] & three).bit_count()
            b = 8 * (negative[var] & two).bit_count() + (negative[var] & three).bit_count()
            score = (a + 1) * (b + 1)
            if score > best_score:
                best, best_score = var, score
        for direction in (True, False):
            updated = assign(best, direction, remaining, chosen, three, two, one)
            if updated is not None:
                witness = visit(*updated)
                if witness is not None:
                    return witness
        return None

    initial = (1 << len(clauses)) - 1
    return visit((1 << n) - 1, 0, initial, 0, 0), stats


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("adjacency", type=Path)
    args = parser.parse_args()
    graph = read_graph(args.adjacency)
    edges, clauses, distances = encoded_paths(graph)
    witness, stats = avoiding_orientation(edges, clauses)
    print(f"{len(graph)} vertices, {len(edges)} edges, {distances[3]} vertex pairs at distance 3, "
          f"{len(clauses) // 2} undirected geodesics of length 3")
    print(f"{stats['nodes']} search nodes, {stats['forced']} forced assignments, "
          f"{stats['contradictions']} contradictions")
    if witness is None:
        print("Every orientation contains a directed isometric path on four vertices.")
    else:
        print("An avoiding orientation exists.")
        arcs = [edge if witness >> i & 1 else edge[::-1] for i, edge in enumerate(edges)]
        print(json.dumps(arcs))
        raise SystemExit(1)


if __name__ == "__main__":
    main()

