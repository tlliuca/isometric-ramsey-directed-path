"""Construct the 24-vertex S4 witness or its 23-vertex identity deletion."""
import argparse
import json
from collections import deque
from itertools import permutations
from pathlib import Path


def permutation(*cycles):
    """Evaluate disjoint cycles on the alphabet 1, ..., 4."""
    images = [1, 2, 3, 4]
    for cycle in cycles:
        for old, new in zip(cycle, cycle[1:] + cycle[:1]):
            images[old - 1] = new
    return tuple(images)


def construct(order):
    if order not in (23, 24):
        raise ValueError("the order must be 23 or 24")
    vertices = list(permutations((1, 2, 3, 4)))
    if order == 23:
        vertices.remove((1, 2, 3, 4))
    labels = {p: i for i, p in enumerate(vertices)}
    generators = {
        permutation((2, 3, 4)), permutation((1, 2, 4)), permutation((1, 3, 2, 4)),
        permutation((1, 2), (3, 4)), permutation((1, 3)),
    }
    generators |= {tuple(p.index(i) + 1 for i in (1, 2, 3, 4)) for p in generators}
    neighbors = []
    for g in vertices:
        products = (tuple(g[i - 1] for i in s) for s in generators)
        neighbors.append(sorted(labels[p] for p in products if p in labels))
    return neighbors


def distances(graph, start):
    result = {start: 0}
    queue = deque([start])
    while queue:
        u = queue.popleft()
        for v in graph[u]:
            if v not in result:
                result[v] = result[u] + 1
                queue.append(v)
    return result


def statistics(graph):
    d = [distances(graph, u) for u in range(len(graph))]
    pairs = sum(z > u and dist == 3 for u, row in enumerate(d) for z, dist in row.items())
    paths = sum(z > u and d[u][z] == 3
                for u in range(len(graph)) for v in graph[u] for w in graph[v] for z in graph[w])
    return {
        "vertices": len(graph),
        "edges": sum(map(len, graph)) // 2,
        "endpoint_pairs_at_distance_3": pairs,
        "three_edge_geodesics_up_to_reversal": paths,
        "orientation_clauses": 2 * paths,
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--order", choices=(23, 24), type=int, default=23)
    parser.add_argument("--check", type=Path, metavar="JSON",
                        help="Compare the generated graph with the supplied adjacency table.")
    parser.add_argument("--write", type=Path, metavar="JSON", help="Write the generated adjacency table.")
    args = parser.parse_args()
    graph = construct(args.order)
    if args.check and graph != json.loads(args.check.read_text(encoding="utf-8-sig")):
        raise SystemExit(f"{args.check} differs from the constructed {args.order}-vertex graph")
    if args.write:
        args.write.write_text(json.dumps(graph) + "\n", encoding="utf-8")
    print(json.dumps(statistics(graph), indent=2))


if __name__ == "__main__":
    main()
