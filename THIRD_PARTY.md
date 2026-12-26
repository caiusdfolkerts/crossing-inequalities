# Sources and adaptations

## PaperLib

The Formal Papers Authors, [*Formal Papers: A Shared Lean 4 Library and Formalized Paper Corpus*](https://github.com/google-deepmind/formal-papers/tree/a83cc06f548cf3e81555fba2de928e8d66fbe8e5), revision `a83cc06f548cf3e81555fba2de928e8d66fbe8e5`, [Apache 2.0](LICENSE).

This independent package keeps the definitions, namespaces and six theorem statements of that revision. [Challenge](Challenge.lean) gathers the definitions from `CrossingNumber` and `KPlanarDrawing` and the statements from [`AckermanCrossing`](https://github.com/google-deepmind/formal-papers/blob/a83cc06f548cf3e81555fba2de928e8d66fbe8e5/PaperLib/Combinatorics/StructuralDecomposition/AckermanCrossing.lean). [Solution](Solution.lean) supplies the two missing proofs and retains the four deductions from them. The induction for the linear inequality starts at three vertices. The original source includes the greedy deletion and sampling results and the proof that a minimum drawing exists.

The following files select the necessary definitions and proofs from PaperLib. Their imports, section scopes and documentation have been adjusted. The minor, grid and ribbon graph files support the proof that a graph drawn without crossings admits a planar rotation. The `KPlanarDrawing` file also includes additional lemmas about individual crossing incidences.

| Local file in [Preliminaries](CrossingBounds/Preliminaries) | PaperLib source at the revision above |
| --- | --- |
| [Arc](CrossingBounds/Preliminaries/Arc.lean) | [`Topology.Path.Arc`](https://github.com/google-deepmind/formal-papers/blob/a83cc06f548cf3e81555fba2de928e8d66fbe8e5/PaperLib/Topology/Path/Arc.lean) |
| [Contraction](CrossingBounds/Preliminaries/Contraction.lean) | [`Combinatorics.GraphMinor.Contraction`](https://github.com/google-deepmind/formal-papers/blob/a83cc06f548cf3e81555fba2de928e8d66fbe8e5/PaperLib/Combinatorics/GraphMinor/Contraction.lean) |
| [CrossingNumber](CrossingBounds/Preliminaries/CrossingNumber.lean) | [`Combinatorics.StructuralDecomposition.CrossingNumber`](https://github.com/google-deepmind/formal-papers/blob/a83cc06f548cf3e81555fba2de928e8d66fbe8e5/PaperLib/Combinatorics/StructuralDecomposition/CrossingNumber.lean) |
| [Dart](CrossingBounds/Preliminaries/Dart.lean) | [`Combinatorics.StructuralDecomposition.ThomassenPlanarMap`](https://github.com/google-deepmind/formal-papers/blob/a83cc06f548cf3e81555fba2de928e8d66fbe8e5/PaperLib/Combinatorics/StructuralDecomposition/ThomassenPlanarMap.lean) |
| [Grid](CrossingBounds/Preliminaries/Grid.lean) | [`Combinatorics.Grid.RectGrid`](https://github.com/google-deepmind/formal-papers/blob/a83cc06f548cf3e81555fba2de928e8d66fbe8e5/PaperLib/Combinatorics/Grid/RectGrid.lean) |
| [GridSnap](CrossingBounds/Preliminaries/GridSnap.lean) | [`Combinatorics.GraphMinor.GridForcing.PlanarGridSnap`](https://github.com/google-deepmind/formal-papers/blob/a83cc06f548cf3e81555fba2de928e8d66fbe8e5/PaperLib/Combinatorics/GraphMinor/GridForcing/PlanarGridSnap.lean) |
| [KPlanarDrawing](CrossingBounds/Preliminaries/KPlanarDrawing.lean) | [`Combinatorics.StructuralDecomposition.KPlanarDrawing`](https://github.com/google-deepmind/formal-papers/blob/a83cc06f548cf3e81555fba2de928e8d66fbe8e5/PaperLib/Combinatorics/StructuralDecomposition/KPlanarDrawing.lean) |
| [Minor](CrossingBounds/Preliminaries/Minor.lean) | [`GroupTheory.GeometricGroupTheory.GraphMinor`](https://github.com/google-deepmind/formal-papers/blob/a83cc06f548cf3e81555fba2de928e8d66fbe8e5/PaperLib/GroupTheory/GeometricGroupTheory/GraphMinor.lean) |
| [PlaneDrawing](CrossingBounds/Preliminaries/PlaneDrawing.lean) | [`Topology.JordanCurve.PlanarGraph.Basic`](https://github.com/google-deepmind/formal-papers/blob/a83cc06f548cf3e81555fba2de928e8d66fbe8e5/PaperLib/Topology/JordanCurve/PlanarGraph/Basic.lean) |
| [PlaneRotation](CrossingBounds/Preliminaries/PlaneRotation.lean) | [`Combinatorics.RibbonGraph.RotationMap.Planarity`](https://github.com/google-deepmind/formal-papers/blob/a83cc06f548cf3e81555fba2de928e8d66fbe8e5/PaperLib/Combinatorics/RibbonGraph/RotationMap/Planarity.lean) |
| [Ribbon](CrossingBounds/Preliminaries/Ribbon.lean) | [`Combinatorics.RibbonGraph.Contraction`](https://github.com/google-deepmind/formal-papers/blob/a83cc06f548cf3e81555fba2de928e8d66fbe8e5/PaperLib/Combinatorics/RibbonGraph/Contraction.lean) |
| [RibbonGenus](CrossingBounds/Preliminaries/RibbonGenus.lean) | [`Combinatorics.GraphMinor.GridForcing.RibbonGenus`](https://github.com/google-deepmind/formal-papers/blob/a83cc06f548cf3e81555fba2de928e8d66fbe8e5/PaperLib/Combinatorics/GraphMinor/GridForcing/RibbonGenus.lean) |
| [RotationFaces](CrossingBounds/Preliminaries/RotationFaces.lean) | [`Combinatorics.RibbonGraph.RotationMap.Faces`](https://github.com/google-deepmind/formal-papers/blob/a83cc06f548cf3e81555fba2de928e8d66fbe8e5/PaperLib/Combinatorics/RibbonGraph/RotationMap/Faces.lean) |

The twelve proof modules directly under [CrossingBounds](CrossingBounds) develop the planarization, its reduction and the two discharging arguments for this project. They use the adaptations below. [Mathlib](https://github.com/leanprover-community/mathlib4/tree/b19a33db3379b26e9dd8e640ee93c4f0548fca0a) and [Tau Ceti](https://github.com/TauCetiProject/TauCeti/tree/8da081f38942c3b2b4930ac863f772106d6ef9d8) are Lake dependencies. In particular, Tau Ceti supplies the permutation orbit counts.

## Graphical zonotopes

Caius Folkerts, [*Indecomposable generalized permutahedra*](https://doi.org/10.5281/zenodo.25635315), and its [Lean formalization](https://github.com/caiusdfolkerts/research/tree/4b455f80df437627864bbf3b44ccd44e03a92de8/graphical_zonotopes) at `4b455f80df437627864bbf3b44ccd44e03a92de8`, [Apache 2.0 for the code](https://github.com/caiusdfolkerts/research/blob/4b455f80df437627864bbf3b44ccd44e03a92de8/graphical_zonotopes/NOTICE).

| Research source | Use here | What changed |
|---|---|---|
| [Part 041, `HasPlaneStraightLineDrawing.hasPlaneDrawing`](https://github.com/caiusdfolkerts/research/blob/4b455f80df437627864bbf3b44ccd44e03a92de8/graphical_zonotopes/source/verified/parts/part041.lean#L2014-L2032) | `PlanarizationDrawing`, `out_adj` and `arc` | Adapted the Lean argument that chooses an orientation of an unordered edge using `Sym2.out` and recovers adjacency. Each edge now has one chosen parametrization of an arbitrary injective path. |
| [Part 019, `PathDrawing` preimages](https://github.com/caiusdfolkerts/research/blob/4b455f80df437627864bbf3b44ccd44e03a92de8/graphical_zonotopes/source/verified/parts/part019.lean#L1108-L1138) and [assembly](https://github.com/caiusdfolkerts/research/blob/4b455f80df437627864bbf3b44ccd44e03a92de8/graphical_zonotopes/source/verified/parts/part019.lean#L1370-L1417) | `PlanarizationDrawing`, `pieceArc_lift`, `pieceArc_avoids` and `pieceArc_disjoint` | Adapted the proofs of `plane_segment_preimage`, `plane_vertex_not_on_edge` and `plane_ordered_edges_meet` used in `path_plane_drawing`. Pull a putative intersection back through an injective map. The intervals now belong to individual edge paths, with a separate argument for two different parent edges. |
| [Part 021, `PathJoin.transition_endpoints_disjoint` and `transition_card_le`](https://github.com/caiusdfolkerts/research/blob/4b455f80df437627864bbf3b44ccd44e03a92de8/graphical_zonotopes/source/verified/parts/part021.lean#L145-L169) | `PlanarizationSmoothing`, `Cut.count_turns` | Adapted the disjoint-endpoint count from a word to a permutation. If `T` is the set of backward turns at discarded crossings, then `T` and its rotated image are disjoint, equally large and contained among the discarded crossing darts. This pays for the face loss in `Cut.split`. |
| [Part 023, `clique_degree_lower`](https://github.com/caiusdfolkerts/research/blob/4b455f80df437627864bbf3b44ccd44e03a92de8/graphical_zonotopes/source/verified/parts/part023.lean#L535-L544) | `AckermanReduction`, `IsolatedTriple.external_neighbors` | Partition the neighbourhood into clique vertices and external neighbours. Each member of a triangle in the intersection graph has two neighbours inside it, leaving at most two outside. Summing gives six. This use is specific to the four-planar theorem. |
| [Part 025, `PlaneDrawing.planeGraph_isLink`](https://github.com/caiusdfolkerts/research/blob/4b455f80df437627864bbf3b44ccd44e03a92de8/graphical_zonotopes/source/verified/parts/part025.lean#L1602-L1680) and [part 028, `Graph.IsArcK5.isDrawing`](https://github.com/caiusdfolkerts/research/blob/4b455f80df437627864bbf3b44ccd44e03a92de8/graphical_zonotopes/source/verified/parts/part028.lean#L867-L974) | `PlanarizationArcs.exists_rotation_of_disjoint_arcs` | Generalized the indexed-arc construction. The new proof transports a planar rotation back to arbitrary labels via an equivalence with graph darts. This is a reuse of the construction and proof technique. |

In particular, the transition count comes from the proof of Theorem 8.5, p. 44. Its application here is to a permutation of darts. The crossing bounds themselves are separate results in graph theory.

### Shared proofs in the revised formalization

[Revision `90fa9aba`](https://github.com/caiusdfolkerts/research/blob/90fa9aba5b43b0b7aaddb5b0d375681f7cd474d7/graphical_zonotopes/source/verified) generalizes three arguments in the earlier formalization.
The segment proofs in [part 019](https://github.com/caiusdfolkerts/research/blob/90fa9aba5b43b0b7aaddb5b0d375681f7cd474d7/graphical_zonotopes/source/verified/parts/part019.lean) and the subarc proofs here
both use Mathlib’s `Set.SurjOn.inter_inter`. The two projects use the same Lean proofs
of `count_transitions` in [part 021](https://github.com/caiusdfolkerts/research/blob/90fa9aba5b43b0b7aaddb5b0d375681f7cd474d7/graphical_zonotopes/source/verified/parts/part021.lean) and
`clique_neighbor_count` in [part 023](https://github.com/caiusdfolkerts/research/blob/90fa9aba5b43b0b7aaddb5b0d375681f7cd474d7/graphical_zonotopes/source/verified/parts/part023.lean).

The supplementary [subdivision theorem](https://github.com/caiusdfolkerts/research/blob/90fa9aba5b43b0b7aaddb5b0d375681f7cd474d7/graphical_zonotopes/source/verified/subdivision.lean) was developed alongside
the crossing proofs. The projects share the construction of the dart equivalence,
the ordering of cuts, and the index and disjointness arguments for consecutive pieces.
This part of the development went from the crossing project back into the drawing
theory. It is an extension of the paper’s formalization. Each package checks its
own sources against its own pinned dependencies.

## Schoenflies

Álvaro Begué’s [`Schoenflies/Realization.lean`](https://github.com/alonamaloh/schoenflies-lean/blob/e983f268a552838c8a40d7a6bd35f033097f83ab/Schoenflies/Realization.lean#L721-L825) also appears in [part 036](https://github.com/caiusdfolkerts/research/blob/4b455f80df437627864bbf3b44ccd44e03a92de8/graphical_zonotopes/source/verified/parts/part036.lean#L855-L957) of the graphical zonotopes project. The proofs of `exists_parameters`, `notMem_gap` and `gap_disjoint` in [PlanarizationDrawing](CrossingBounds/PlanarizationDrawing.lean) adapt the ordering and gap arguments from a loop to a path with terminal parameter 1. The source is licensed under Apache 2.0.

## Discharging and drawing conventions

* [Eyal Ackerman, Theorems 4–6](https://arxiv.org/abs/1509.01932v2). Theorem 4 treats simple topological drawings and is followed by a statement about greater generality. Here the graph is simple, the bound starts at four vertices and independent edges may meet repeatedly or tangentially. The cubic bounds cover the dense case.
* [Aaron Büngener, *A Simplified Proof for the Edge-Density of 4-Planar Graphs*, Theorem 1 and §3](https://arxiv.org/abs/2509.20999v3), [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The five `Ackerman` modules adapt the face transfers and exceptional pentagon analysis. We isolate triples by deletion and split their ends for a separate Euler count in place of the special configuration in Proposition 7. We allow disconnected simple graphs and count interior tangencies.
* [János Pach, Radoš Radoičić, Gábor Tardos and Géza Tóth, Corollary 4.1, p. 543](https://doi.org/10.1007/s00454-006-1264-9). After deletions the proof here uses one charge on three-plane maps.

No paper or manuscript source is included. See [formalization.yaml](formalization.yaml) for additional references and comparisons.
