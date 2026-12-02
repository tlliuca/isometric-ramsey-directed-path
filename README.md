# A 23-vertex graph forcing an isometric directed path

Every orientation of the graph below contains four vertices $a,b,c,d$ with directed edges $a\to b\to c\to d$ and undirected distance $d_G(a,d)=3$. Thus the isometric Ramsey number of the consistently directed four-vertex path satisfies **$\mathsf{IR}(\vec I_4)\le 23$**. The exact minimum remains undetermined by this result. [Lean theorem](IsometricRamsey.lean)

Taras Banakh asked in 2018 whether the upper bound of 30 could be improved. The published 30-vertex construction is the Cartesian product of a 5-cycle and a complete graph on six vertices. [Original question](https://mathoverflow.net/questions/301400/what-is-the-smallest-number-of-vertices-in-a-graph-whose-every-orientation-conta) · [Banakh, Idzik, Pikhurko, Protasov and Pszczoła, Remark 3.8](https://pikhurko.github.io/E/BanachIdzikPikhurkoProtasovPszczola20jgt.pdf#page=7)

## Construct the graph

Start with the 24 permutations of four letters. Join each permutation $g$ to $gs$ for each of the eight elements of the inverse-closed set

$$
S=\{(2\,3\,4)^{\pm1},\ (1\,2\,4)^{\pm1},\ (1\,3\,2\,4)^{\pm1},\ (1\,2)(3\,4),\ (1\,3)\}.
$$

Composition acts from right to left. Delete the identity permutation and its eight incident edges. The remaining graph has 23 vertices and 88 edges. Number the vertices from 0 to 22 in lexicographic order of their one-line permutations. Distances below are measured after deletion. [Graph generator](verification/construct_s4.py) · [Adjacency list](verification/graph.json)

## Why the bound follows

Assign a Boolean variable to each edge. For $u<v$, let true mean the edge points from $u$ to $v$. An undirected three-edge path whose endpoints have distance three becomes directed under exactly two of the eight assignments to its three edges. Forbid each of these two assignments with one clause. An orientation avoids all directed three-edge geodesics exactly when it satisfies all of the clauses.

Breadth-first search finds 44 unordered endpoint pairs at distance three. They give 470 three-edge geodesics up to reversal, hence 940 clauses. Lean checks a transcript of 1,060 clause deductions. For each deduction the checker assumes the proposed clause false and follows earlier clauses that force edge directions until a contradiction is reached. The last deduction certifies the empty clause. [Certificate](RamseyMaskCertificate.lean) · [Proof of checker soundness](MaskTable.lean)

The geometry proof checks that every input clause represents the stated path in the actual graph and that its endpoints are distinct, nonadjacent, and share no neighbor. Those endpoints are therefore exactly three apart. Any shortcut between two intermediate vertices would also give a shortcut between the endpoints, so the path is isometric. [Geometry proof](RamseyGeometry.lean) · [Mathlib distance argument](IsometricRamsey/Distance.lean)

## Reproduce the result

With [Elan](https://github.com/leanprover/elan) installed, build the pinned Lean and Mathlib 4.33.1 package from the repository root.

```sh
lake exe cache get
lake build
```

The main theorem is `IsometricRamsey.bound_twenty_three`. Left to Solve uses one statement file and one proof file. Its statement format requires a placeholder. Its unmodified checker accepted the 255,034-byte standalone proof with SHA-256 `0a322d1bdccb6533143e5f887a349361ecc798917953cba0b241658450320948`. The kernel audit reported only `propext`, `Classical.choice`, and `Quot.sound`. [Registry statement](submission/statements/mo-301400.lean) · [Registry proof](submission/proofs/mo-301400.lean) · [Local registry checker verdict](verification/proof-verdict.json)

Left to Solve merged a statement for the three-vertex path, whose isometric Ramsey number is 5. Our proposed statement for Banakh’s four-vertex question is open. A review asks the registry to track that question separately so the 23-vertex proof can be submitted against it. [Four-vertex statement PR #165793](https://github.com/lefttosolve2/open-math-agents/pull/165793) · [Registry review #184797](https://github.com/lefttosolve2/open-math-agents/issues/184797)

An independent implementation uses Python 3.10 or later and its standard library.

```sh
python verification/construct_s4.py --order 23 --check verification/graph.json
python verification/verify_graph.py verification/graph.json
```

The second command reads only the adjacency list. It recomputes the distances and clauses, then exhaustively branches on the directions of undecided edges. Every one of its 1,556 leaves ends in contradiction. The run visits 3,111 nodes and makes 39,428 forced assignments. [Python verifier](verification/verify_graph.py)

## Additional witnesses

| Graph | Vertices | Edges | Pairs at distance 3 | Three-edge geodesics up to reversal |
| --- | ---: | ---: | ---: | ---: |
| Identity-deleted permutation graph | 23 | 88 | 44 | 470 |
| Full permutation graph | 24 | 96 | 48 | 564 |
| Five triangulated rings with a reflected seam | 25 | 75 | 75 | 380 |

The same Python verifier accepts the [24-vertex adjacency list](verification/s4-24.json) and the [25-vertex adjacency list](verification/strip-25.json). The generator also reconstructs the full permutation graph with `--order 24`. The earlier five-ring construction has its own [Lean package and checker verdict](https://github.com/tlliuca/isometric-ramsey-directed-path/tree/865c0af8b6973c20faecd85b11aa7ef440d17325).

## Attribution

Graph constructions, verification, and submission prepared by [@tlliuca](https://github.com/tlliuca) with OpenAI Codex. The original question and the published bound of 30 are credited above. [Left to Solve problem](https://lefttosolve.com/p/mo-301400)
