import Mathlib

/-!
# Unique-maximum colourings of open neighbourhoods in planar graphs

Source: https://arxiv.org/abs/2202.02570
I. Fabrici, B. Lužar, S. Rindošová and R. Soták (2022), Conjecture 9.1(c).
Credit: @EHRobinson

Let `G` be a finite simple graph without isolated vertices. A colouring `c : V(G) → {1, …, k}`
is a unique-maximum colouring with respect to open neighbourhoods if, for every vertex `v`, the
largest colour on the neighbours of `v` is used by exactly one neighbour of `v`; adjacent
vertices may share a colour. `χ_iUMo(G)` is the least such `k`, and `χ_iUMo(𝒫)` is the maximum
of `χ_iUMo(G)` over planar `G` without isolated vertices. The proposal asks to determine
`χ_iUMo(𝒫)`; we state the value conjectured in the source, `χ_iUMo(𝒫) = 5`.

Conventions. A graph on `n` vertices is a `SimpleGraph (Fin n)`. Colours `1, …, k` are
`Fin k` with its usual order (a shift does not change which colouring is unique-maximum).
Every graph without isolated vertices has such a colouring with `n` colours (all colours
distinct), so `χ_iUMo(𝒫) = 5` is: every planar graph without isolated vertices has one with
`5` colours, and some planar graph without isolated vertices has none with `4` colours.
Planarity is the drawing definition used by the merged statement
`opg-degenerate-colorings-of-planar-graphs`: distinct points for the vertices and a simple arc
for each edge, whose interiors are pairwise disjoint and contain no vertex.
-/

namespace OMA.S_unique_maximum_open_neighbourhood_colouring_planar

/-- Each edge is represented once, with its smaller vertex first. -/
def Edge {n : ℕ} (G : SimpleGraph (Fin n)) :=
  { e : Fin n × Fin n // e.1 < e.2 ∧ G.Adj e.1 e.2 }

/-- A planar drawing places vertices at distinct points and represents each edge by a simple
arc. Arc interiors are disjoint and contain no drawn vertex. -/
def Planar {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  ∃ pos : Fin n → ℝ × ℝ, Function.Injective pos ∧
    ∃ arc : Edge G → ℝ → ℝ × ℝ,
      (∀ e, ContinuousOn (arc e) (Set.Icc 0 1) ∧ Set.InjOn (arc e) (Set.Icc 0 1) ∧
        arc e 0 = pos e.val.1 ∧ arc e 1 = pos e.val.2) ∧
      (∀ e v, pos v ∉ arc e '' Set.Ioo 0 1) ∧
      (∀ e f, e ≠ f → Disjoint (arc e '' Set.Ioo 0 1) (arc f '' Set.Ioo 0 1))

/-- `G` has no isolated vertex. -/
def NoIsolated {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  ∀ v, ∃ u, G.Adj v u

/-- `c` is a unique-maximum colouring of the open neighbourhoods: every vertex `v` has a
neighbour `u` whose colour is larger than that of every other neighbour of `v`. -/
def UniqueMaxOpen {n k : ℕ} (G : SimpleGraph (Fin n)) (c : Fin n → Fin k) : Prop :=
  ∀ v, ∃ u, G.Adj v u ∧ ∀ w, G.Adj v w → w ≠ u → c w < c u

theorem main :
    (∀ (n : ℕ) (G : SimpleGraph (Fin n)), Planar G → NoIsolated G →
        ∃ c : Fin n → Fin 5, UniqueMaxOpen G c) ∧
      (∃ (n : ℕ) (G : SimpleGraph (Fin n)), Planar G ∧ NoIsolated G ∧
        ¬ ∃ c : Fin n → Fin 4, UniqueMaxOpen G c) := by
  sorry

end OMA.S_unique_maximum_open_neighbourhood_colouring_planar
