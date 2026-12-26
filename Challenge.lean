/-
The drawing definitions and statements are from The Formal Papers Authors,
PaperLib (Apache-2.0), a83cc06f548cf3e81555fba2de928e8d66fbe8e5.
The imports, documentation and statement-only presentation have been adapted for Palomar.
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.Order.Lattice.Nat
public import Mathlib.Topology.Path

/-!
# Four-planar graphs and the crossing lemma

Write $n$ and $m$ for the vertex and edge counts of a finite simple graph.
Draw it in the complex plane. Each interior meeting contributes one to the count,
even for a tangency or a new meeting of a pair already counted. The graph may be
disconnected. Each edge is a continuous injective path.

Two results control the density of such drawings. Ackerman's theorem bounds $m$
when no edge has more than four crossings. The inequality of Pach, Radoičić, Tardos
and Tóth bounds the total number of crossings in terms of $m$ and $n$. Deleting
heavily crossed edges and sampling vertices then give the four stated consequences.

This file specifies the six claims for Comparator. Their proofs are in the separate
`Solution` module. Each drawing definition below has its full value.
-/

@[expose] public section

namespace SimpleGraph

open Complex Function Set
open scoped unitInterval

variable {V : Type*}

/-- Place distinct vertices at distinct points. Give each orientation of each edge
an injective path, with the same trace in both directions. Its interior contains
no vertex. Distinct incident edges have disjoint interiors. -/
def IsGoodDrawing (G : SimpleGraph V) (ν : V → ℂ)
    (γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)) : Prop :=
  Injective ν ∧
    (∀ ⦃u v : V⦄ (h : G.Adj u v), Injective (γ h)) ∧
    (∀ ⦃u v : V⦄ (h : G.Adj u v), range (γ h.symm) = range (γ h)) ∧
    (∀ ⦃u v : V⦄ (h : G.Adj u v) (w : V), ν w ∉ γ h '' Ioo (0 : I) 1) ∧
    ∀ ⦃u v u' v' : V⦄ (h : G.Adj u v) (h' : G.Adj u' v'),
      s(u, v) ≠ s(u', v') → (∃ w : V, w ∈ s(u, v) ∧ w ∈ s(u', v')) →
        Disjoint (γ h '' Ioo (0 : I) 1) (γ h' '' Ioo (0 : I) 1)

/-- Every pair of distinct edges has only finitely many common interior points.
No three distinct edges meet in their interiors. The term `simple` in this
predicate allows repeated crossings of independent edges. -/
def IsSimpleDrawing (G : SimpleGraph V) (ν : V → ℂ)
    (γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)) : Prop :=
  G.IsGoodDrawing ν γ ∧
    (∀ ⦃u₁ v₁ u₂ v₂ : V⦄ (h₁ : G.Adj u₁ v₁) (h₂ : G.Adj u₂ v₂), s(u₁, v₁) ≠ s(u₂, v₂) →
      ((γ h₁ '' Ioo (0 : I) 1) ∩ (γ h₂ '' Ioo (0 : I) 1)).Finite) ∧
    ∀ ⦃u₁ v₁ u₂ v₂ u₃ v₃ : V⦄ (h₁ : G.Adj u₁ v₁) (h₂ : G.Adj u₂ v₂) (h₃ : G.Adj u₃ v₃),
      s(u₁, v₁) ≠ s(u₂, v₂) → s(u₁, v₁) ≠ s(u₃, v₃) → s(u₂, v₂) ≠ s(u₃, v₃) →
        (γ h₁ '' Ioo (0 : I) 1) ∩ (γ h₂ '' Ioo (0 : I) 1) ∩ (γ h₃ '' Ioo (0 : I) 1) = ∅

/-- Count incidences consisting of an unordered pair of distinct edges and one
point common to their interiors. This set is finite for a simple drawing of a
finite graph. -/
noncomputable def crossingCount (G : SimpleGraph V) (ν : V → ℂ)
    (γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)) : ℕ :=
  {q : Sym2 (Sym2 V) × ℂ | ∃ (u v u' v' : V) (h : G.Adj u v) (h' : G.Adj u' v'),
    q.1 = s(s(u, v), s(u', v')) ∧ s(u, v) ≠ s(u', v') ∧
      q.2 ∈ (γ h '' Ioo (0 : I) 1) ∩ (γ h' '' Ioo (0 : I) 1)}.ncard

/-- The minimum crossing count among simple drawings. For a finite vertex set,
a general-position placement on a circle gives a drawing, so the infimum is attained. -/
noncomputable def topologicalCrossingNumber (G : SimpleGraph V) : ℕ :=
  sInf {c : ℕ | ∃ (ν : V → ℂ) (γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)),
    G.IsSimpleDrawing ν γ ∧ G.crossingCount ν γ = c}

/-- The number of crossing incidences in which a given edge participates. -/
noncomputable def edgeCrossingCount (G : SimpleGraph V) (ν : V → ℂ)
    (γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)) (e : Sym2 V) : ℕ :=
  {q : Sym2 (Sym2 V) × ℂ |
    (∃ (u v u' v' : V) (h : G.Adj u v) (h' : G.Adj u' v'),
      q.1 = s(s(u, v), s(u', v')) ∧ s(u, v) ≠ s(u', v') ∧
        q.2 ∈ (γ h '' Ioo (0 : I) 1) ∩ (γ h' '' Ioo (0 : I) 1)) ∧ e ∈ q.1}.ncard

/-- A simple drawing with at most `k` incidences on each edge. -/
def IsKPlanarDrawing (G : SimpleGraph V) (k : ℕ) (ν : V → ℂ)
    (γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)) : Prop :=
  G.IsSimpleDrawing ν γ ∧ ∀ e ∈ G.edgeSet, G.edgeCrossingCount ν γ e ≤ k

/-- Existence of a drawing with at most `k` crossings per edge. -/
def IsKPlanar (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ (ν : V → ℂ) (γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)),
    G.IsKPlanarDrawing k ν γ

end SimpleGraph

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph

universe u

/-- Ackerman's edge bound. If a simple graph on at least four vertices admits
a drawing with at most four crossings on each edge, then $m ≤ 6n-12$. -/
theorem IsKPlanar.ackerman_fourPlanar_ncard_edgeSet_le
    {V : Type u} [Finite V] {G : SimpleGraph V} (h4 : G.IsKPlanar 4) (hV : 4 ≤ Nat.card V) :
    G.edgeSet.ncard + 12 ≤ 6 * Nat.card V := by sorry

/-- The linear inequality of Pach, Radoičić, Tardos and Tóth. For $n ≥ 3$,
the crossing number is at least $4m-\frac{103}{6}(n-2)$. -/
theorem pach_radoicic_tardos_toth_linear_crossing_le
    {V : Type u} [Finite V] (G : SimpleGraph V) (hV : 3 ≤ Nat.card V) :
    24 * G.edgeSet.ncard ≤ 6 * G.topologicalCrossingNumber + 103 * (Nat.card V - 2) := by sorry

/-- Ackerman's linear bound for $n ≥ 4$, in integral form. The crossing number
is at least $5m-\frac{139}{6}(n-2)$. -/
theorem ackerman_linear_topologicalCrossingNumber_le_of_four_le
    {V : Type u} [Finite V] (G : SimpleGraph V) (hV : 4 ≤ Nat.card V) :
    30 * G.edgeSet.ncard ≤ 6 * G.topologicalCrossingNumber + 139 * (Nat.card V - 2) := by sorry

/-- The weaker estimate $5m-\frac{139}{6}n ≤ \mathrm{cr}(G)$ holds for every
finite simple graph, including the empty graph. -/
theorem ackerman_linear_topologicalCrossingNumber_ge
    {V : Type u} [Finite V] (G : SimpleGraph V) :
    5 * (G.edgeSet.ncard : ℝ) - (139 / 6 : ℝ) * (Nat.card V : ℝ) ≤
      (G.topologicalCrossingNumber : ℝ) := by sorry

/-- For $n > 0$ and $m ≥ 6.95n$, sampling gives the lower bound
$\frac{2000}{57963}m^3/n^2$ before rounding the coefficient. -/
theorem ackerman_sharp_div_le_topologicalCrossingNumber
    {V : Type u} [Finite V] (G : SimpleGraph V) (hn : 0 < Nat.card V)
    (hm : (695 / 100 : ℝ) * (Nat.card V : ℝ) ≤ (G.edgeSet.ncard : ℝ)) :
    (2000 / 57963 : ℝ) * (G.edgeSet.ncard : ℝ) ^ 3 / (Nat.card V : ℝ) ^ 2 ≤
      (G.topologicalCrossingNumber : ℝ) := by sorry

/-- Ackerman's crossing lemma. For $n > 0$ and $m ≥ 6.95n$, the crossing
number is at least $m^3/(29n^2)$. -/
theorem ackerman_div_le_topologicalCrossingNumber
    {V : Type u} [Finite V] (G : SimpleGraph V) (hn : 0 < Nat.card V)
    (hm : (695 / 100 : ℝ) * (Nat.card V : ℝ) ≤ (G.edgeSet.ncard : ℝ)) :
    (1 / 29 : ℝ) * (G.edgeSet.ncard : ℝ) ^ 3 / (Nat.card V : ℝ) ^ 2 ≤
      (G.topologicalCrossingNumber : ℝ) := by sorry

end PaperLib.SimpleGraph
