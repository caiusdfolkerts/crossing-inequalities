# Four-planar graphs and the crossing lemma

Two independent proofs in Lean 4 establish Ackerman's four-planar edge bound and the linear crossing inequality of Pach, Radoičić, Tardos and Tóth. They share a construction that turns continuous paths into permutations of a finite set. This lets us count faces without perturbing the paths or assuming that each pair of edges meets at most once.

Let $G$ be a finite simple graph on $n$ vertices with $m$ edges and crossing number $c$. The first two bounds below are the two assumptions in [PaperLib's original development](https://github.com/google-deepmind/formal-papers/blob/a83cc06f548cf3e81555fba2de928e8d66fbe8e5/PaperLib/Combinatorics/StructuralDecomposition/AckermanCrossing.lean#L182-L269). Their proofs here make the four subsequent deductions unconditional.

| Result | Hypotheses | Bound |
| --- | --- | --- |
| [Ackerman, Theorem 4](https://arxiv.org/pdf/1509.01932v2#page=2) | $n\ge 4$, at most four meetings per edge in some drawing | $m\le 6(n-2)$ |
| [Pach, Radoičić, Tardos and Tóth, Corollary 4.1](https://doi.org/10.1007/s00454-006-1264-9) | $n\ge 3$ | $24m\le 6c+103(n-2)$ |
| Ackerman's linear bound | $n\ge 4$ | $30m\le 6c+139(n-2)$ |
| Linear estimate for sampling | All finite simple graphs | $5m-\frac{139}{6}n\le c$ |
| [Crossing lemma, unrounded coefficient](https://arxiv.org/pdf/1509.01932v2#page=39) | $n>0$, $m\ge 6.95n$ | $\frac{2000}{57963}\frac{m^3}{n^2}\le c$ |
| Crossing lemma | $n>0$, $m\ge 6.95n$ | $\frac{m^3}{29n^2}\le c$ |

The constants and thresholds follow the six PaperLib statements. These are historical bounds. For subsequent improvements see [Büngener and Kaufmann](https://arxiv.org/abs/2409.01733v2).

## What counts as a crossing?

Vertices are distinct points of the complex plane. Each edge is a continuous injective path whose image is independent of its orientation. Interiors avoid vertices. Edges with a common endpoint have disjoint interiors. Two different edges meet in finitely many interior points and no three share an interior point.

Count an unordered pair of edges **together with a point** common to their interiors. If two edges cross and later touch tangentially, they contribute two to the total and two to each of their individual counts. The minimum over all such drawings is $c$. The proof establishes that a minimum exists. It uses no equivalence with other definitions of the crossing number.

## Proofs

1. **Cut the paths.** [PlanarizationDrawing](CrossingBounds/PlanarizationDrawing.lean) lists the meeting points in order along each edge. Insert one more vertex in every gap. This keeps the subdivision simple even when two edges have the same two successive meeting points. [PlanarizationArcs](CrossingBounds/PlanarizationArcs.lean) transfers a planar rotation of the subdivision back to the oriented pieces, called darts. A separate pairing remembers which pieces continue the same edge.
2. **Simplify the rotation.** [PlanarizationSmoothing](CrossingBounds/PlanarizationSmoothing.lean) splits a nonalternating contact into the two continuations, losing at most one face. [PlanarizationDigon](CrossingBounds/PlanarizationDigon.lean) switches the sides of a two-sided face to make its ends eligible for splitting. These operations preserve the required Euler inequality and never increase the number of meetings along any edge.
3. **Four meetings per edge.** [AckermanReduction](CrossingBounds/AckermanReduction.lean) isolates triples of pairwise intersecting edges at a cost of at most six deletions per triple. A [second Euler count](CrossingBounds/AckermanTripleCharge.lean) on the isolated triples pays for those deletions. The [remaining face calculation](CrossingBounds/AckermanTriangleFreeCharge.lean) adapts [Büngener's argument](https://arxiv.org/abs/2509.20999v3) for triangles, strips of quadrilaterals and exceptional pentagons.
4. **The linear inequality.** Start with three vertices. In a minimum drawing, removing an edge with four or more meetings saves at least $6\cdot4=24$ on the right, exactly the cost of one edge on the left. A vertex of degree at most one can also be removed. In the remaining case [PachLinear](CrossingBounds/PachLinear.lean) redistributes $109d+49v-412$ on each face of length $d$ with $v$ original corners. Nonnegativity and Euler's inequality give the coefficient $103/6$ directly.
5. **Combine and sample.** [Solution](Solution.lean) applies the two bounds to a four-planar subgraph obtained by greedy edge deletion. Independent sampling of vertices gives the two cubic estimates.

The path and permutation arguments build on the [Lean formalization of Caius Folkerts's *Indecomposable generalized permutahedra*](https://github.com/caiusdfolkerts/research/tree/4b455f80df437627864bbf3b44ccd44e03a92de8/graphical_zonotopes). In particular, a disjoint-endpoint count for transitions in a word from [Theorem 8.5](https://doi.org/10.5281/zenodo.25635315) bounds the number of transpositions needed to split contacts. The parameter ordering also adapts [Álvaro Begué's Schoenflies development](https://github.com/alonamaloh/schoenflies-lean/blob/e983f268a552838c8a40d7a6bd35f033097f83ab/Schoenflies/Realization.lean). The [supplementary subdivision theorem](https://github.com/caiusdfolkerts/research/blob/90fa9aba5b43b0b7aaddb5b0d375681f7cd474d7/graphical_zonotopes/source/verified/subdivision.lean) shares the proofs about ordered cuts, oriented pieces and dart labels. It preserves the trace of each original path. [Source correspondences](THIRD_PARTY.md) identify the proofs used and the changes made.

## Checking the proofs

Install [elan](https://github.com/leanprover/elan), then run

```sh
lake exe cache get
lake build
```

The project pins Lean 4.37.0, Mathlib and Tau Ceti. The default build checks [Solution.lean](Solution.lean) and its supporting modules with warnings treated as errors. No checkout of PaperLib or of the graphical zonotopes project is needed. To inspect the two main results from the repository root, run

```sh
lake env lean --stdin <<'LEAN'
import Solution
#print axioms PaperLib.SimpleGraph.IsKPlanar.ackerman_fourPlanar_ncard_edgeSet_le
#print axioms PaperLib.SimpleGraph.pach_radoicic_tardos_toth_linear_crossing_le
LEAN
```

Each uses only `propext`, `Classical.choice` and `Quot.sound`.

[Challenge.lean](Challenge.lean) is a separate specification for Comparator. It spells out the definitions and leaves the six statements as `by sorry`, so `lake build Challenge` produces six expected warnings. The proof modules never import it. [comparator.json](comparator.json) lists the six names to compare and the three permitted axioms. The [manual preflight](.github/workflows/preflight.yml) invokes Palomar's pinned verification workflow. The [preview](.github/workflows/preview.yml) takes the Challenge digest from a passing report for the same commit.

See [formalization.yaml](formalization.yaml) for sources, theorem alignment, scope, automation and review. Code is distributed under [Apache 2.0](LICENSE). See [NOTICE](NOTICE) for attribution.
