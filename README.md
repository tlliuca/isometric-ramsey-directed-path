# A 25-vertex graph forcing an isometric directed path

Every orientation of the graph below contains a directed path of three edges whose endpoints are three edges apart in the underlying undirected graph. This gives the upper bound $\mathsf{IR}(\vec I_4)\leq 25$. The exact minimum remains undetermined by this construction.

Taras Banakh asked for an improvement on 30 in 2018. The published 30-vertex construction is the Cartesian product of a 5-cycle and a complete graph on six vertices. The result here concerns the consistently directed path on four vertices. [Original question](https://mathoverflow.net/questions/301400/what-is-the-smallest-number-of-vertices-in-a-graph-whose-every-orientation-conta) · [Banakh, Idzik, Pikhurko, Protasov and Pszczoła, Remark 3.8](https://pikhurko.github.io/E/BanachIdzikPikhurkoProtasovPszczola20jgt.pdf#page=7)

## Construct the graph

Take five rows of five vertices. Write a vertex as $(r,c)$ with $0\le r<5$ and column indices taken modulo 5. The following pairs are undirected edges.

| Location | Join $(r,c)$ to |
| --- | --- |
| Each row | $(r,c+1)$ |
| Between rows $r$ and $r+1$, for $0\le r<4$ | $(r+1,c)$ and $(r+1,c+1)$ |
| From the last row $r=4$ back to the first | $(0,-c)$ and $(0,-c-1)$ |

Each vertex has six neighbors. Numbering $(r,c)$ by $5r+c$ gives the supplied [adjacency list](verification/graph.json). There are 75 edges.

## Why the bound follows

Give each edge one Boolean variable. For an edge $u<v$, a true value directs it from $u$ to $v$. For each undirected path $a,b,c,d$ of length three with endpoints at distance three, there are exactly two assignments to its three edges that make it directed all the way along the path. A clause forbids the first assignment and another forbids its reverse. A full orientation avoids all isometric directed paths precisely when it satisfies every clause.

Breadth-first search finds 75 unordered pairs of vertices at distance three. Across those pairs there are 380 distinct three-edge paths up to reversal, giving 760 clauses. The clauses have no satisfying assignment. Hence every orientation contains a directed path joining vertices at distance three. Every subpath is also shortest, since any shortcut would shorten the path between its endpoints. This proves that the four vertices form an isometric copy.

## Reproduce the exhaustive check

The independent verifier uses Python 3.10 or later and its standard library.

```sh
python verification/verify_graph.py verification/graph.json
```

It reads the adjacency list, computes distances from each vertex, generates the clauses, and branches on both directions of each undecided edge. A clause with a single remaining literal fixes its edge. When each branch ends with a false clause, the original formula is unsatisfiable. On the supplied input the verifier visits 2,287 search nodes, makes 27,612 forced assignments, and records 1,144 contradictory leaves.

## Attribution

Graph construction, verification and submission by [@tlliuca](https://github.com/tlliuca) with OpenAI Codex. The problem and the previous upper bound are credited above. [Left to Solve problem page](https://lefttosolve.com/p/mo-301400)
