import OMAStatements.S_unique_maximum_open_neighbourhood_colouring_planar

/-! # unique-maximum-open-neighbourhood-colouring-planar: `main` is false

The counterexample is due to the Octopus Math Killer project (Entry #35, 28 Nov 2026), disproving Fabrici–Lužar–Rindošová–Soták Conjecture 9.1(c); this file formalizes and checks it in Lean.

The first conjunct of `main` fails for one planar graph `G` on 394 vertices without isolated
vertices that has no unique-maximum open-neighbourhood colouring with 5 colours.

* Backbone: `v₀, …, v₇` (vertices `0..7`), with `vᵢ ~ vⱼ` when `1 ≤ |i - j| ≤ 3`.
  Each of these 18 edges also gets a degree-2 test vertex (vertices `8..25`) joined to both ends.
* Branch: 23 new vertices, all joined to a root; seven sites `A, B, C, D, E, F, H` forming the
  triangles `ABC`, `ADE`, `BFH`; a tip on each of the 9 triangle edges, joined to both ends;
  a guard on each site, joined to it. Branch `k` (vertices `26 + 23k .. 48 + 23k`) has root
  `v_{k/2}`, so every `vᵢ` carries two branches.

Planarity: an explicit straight-line drawing with integer coordinates. Each branch is drawn inside
its own small triangle `T_k` with a corner at its root. The kernel checks, by evaluating integer
orientation tests: edges in the same group (backbone with tests, or one branch) pairwise meet at
most in common endpoints and pass through no vertex of the group; branch vertices lie strictly
inside `T_k`; backbone edges and vertices avoid the interior of every `T_k`; distinct `T_k` have
disjoint interiors.

No 5-colouring (colours `0..4`): if a root has colour `0`, the guards force every site above `0`,
the tips force each triangle to be properly coloured, and without colour `4` in the branch the
sites `A` and `B` would each see two neighbours of the largest colour `3`; so each branch at a root
of colour `0` has a vertex of colour `4`, and the two branches give the root two neighbours of
colour `4`. Hence every `vᵢ` has colour in `1..4`; the tests make the backbone properly coloured,
so `c(v_{i+4}) = c(vᵢ)`, and the neighbour `v_{i+1}` of both copies of colour `4` fails. -/

namespace OMA.D_umo_planar
open OMA.S_unique_maximum_open_neighbourhood_colouring_planar

/-! ## The graph -/

/-- Backbone neighbours (backbone vertices and tests) of `v₀ … v₇`. -/
def bbN : List (List ℕ) := [[1, 2, 3, 8, 9, 11], [0, 2, 3, 4, 8, 10, 12, 14], [0, 1, 3, 4, 5, 9, 10, 13, 15, 17], [0, 1, 2, 4, 5, 6, 11, 12, 13, 16, 18, 20], [1, 2, 3, 5, 6, 7, 14, 15, 16, 19, 21, 23], [2, 3, 4, 6, 7, 17, 18, 19, 22, 24], [3, 4, 5, 7, 20, 21, 22, 25], [4, 5, 6, 23, 24, 25]]

/-- The ends of the backbone edge carrying test vertex `8 + m`. -/
def testE : List (ℕ × ℕ) := [(0, 1), (0, 2), (1, 2), (0, 3), (1, 3), (2, 3), (1, 4), (2, 4), (3, 4), (2, 5), (3, 5), (4, 5), (3, 6), (4, 6), (5, 6), (4, 7), (5, 7), (6, 7)]

/-- Neighbours of local vertex `j` of a branch, inside the branch. -/
def locN : List (List ℕ) := [[1, 2, 3, 6, 8, 9, 10, 20, 22], [0], [0, 3], [0, 2, 4, 5, 6], [3], [3, 6], [0, 3, 5, 7, 8], [6], [0, 6], [0, 10], [0, 9, 11, 12, 13, 16, 18, 19, 20], [10], [10, 13], [10, 12, 14, 15, 16], [13], [13, 16], [10, 13, 15, 17, 18], [16], [10, 16], [10, 20], [0, 10, 19, 21, 22], [20], [0, 20]]

/-- The neighbour list of a vertex. -/
def nbr (v : ℕ) : List ℕ :=
  if v < 8 then
    bbN.getD v [] ++ (List.range 23).map (fun j => 26 + 23 * (2 * v) + j) ++
      (List.range 23).map (fun j => 26 + 23 * (2 * v + 1) + j)
  else if v < 26 then
    [(testE.getD (v - 8) (0, 0)).1, (testE.getD (v - 8) (0, 0)).2]
  else
    (v - 26) / 23 / 2 ::
      (locN.getD ((v - 26) % 23) []).map (fun i => 26 + 23 * ((v - 26) / 23) + i)

def allBelow (n : ℕ) (f : ℕ → Bool) : Bool := (List.range n).all f

theorem allBelow_spec {n : ℕ} {f : ℕ → Bool} (h : allBelow n f = true) {i : ℕ} (hi : i < n) :
    f i = true := by
  unfold allBelow at h
  rw [List.all_eq_true] at h
  exact h i (List.mem_range.2 hi)

def symmOK (u : ℕ) : Bool :=
  (nbr u).all (fun v => decide (v < 394) && decide (u ∈ nbr v) && decide (v ≠ u))

theorem symmOK_all : allBelow 394 symmOK = true := by decide +kernel

theorem nbr_facts {u v : ℕ} (hu : u < 394) (h : v ∈ nbr u) : v < 394 ∧ u ∈ nbr v ∧ v ≠ u := by
  have := allBelow_spec symmOK_all hu
  simp only [symmOK, List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq] at this
  exact ⟨(this v h).1.1, (this v h).1.2, (this v h).2⟩

/-- The graph. -/
def G : SimpleGraph (Fin 394) where
  Adj u v := v.val ∈ nbr u.val
  symm := ⟨fun u _ h => (nbr_facts u.isLt h).2.1⟩
  loopless := ⟨fun u h => (nbr_facts u.isLt h).2.2 rfl⟩

def isoOK (v : ℕ) : Bool := decide (nbr v ≠ [])

theorem isoOK_all : allBelow 394 isoOK = true := by decide +kernel

theorem noIso : NoIsolated G := by
  intro v
  have h := allBelow_spec isoOK_all v.isLt
  simp only [isoOK, decide_eq_true_eq] at h
  obtain ⟨u, hu⟩ := List.exists_mem_of_ne_nil _ h
  exact ⟨⟨u, (nbr_facts v.isLt hu).1⟩, hu⟩

/-! ## No unique-maximum colouring with 5 colours -/

/-- Guards `(guard, site)`, as local indices. -/
def guards : List (ℕ × ℕ) := [(1, 0), (11, 10), (21, 20), (4, 3), (7, 6), (14, 13), (17, 16)]

/-- Tips `(tip, x, y)` on the triangle edges `xy`, as local indices. -/
def tips : List (ℕ × ℕ × ℕ) := [(9, 0, 10), (22, 0, 20), (19, 10, 20), (2, 0, 3), (8, 0, 6), (5, 3, 6), (12, 10, 13), (18, 10, 16), (15, 13, 16)]

def guardOK (k : ℕ) : Bool :=
  guards.all (fun p =>
    (nbr (26 + 23 * k + p.1)).all (fun u => decide (u = k / 2 ∨ u = 26 + 23 * k + p.2)) &&
    decide (k / 2 ∈ nbr (26 + 23 * k + p.1)) &&
    decide (26 + 23 * k + p.2 ∈ nbr (26 + 23 * k + p.1)))

def tipOK (k : ℕ) : Bool :=
  tips.all (fun p =>
    (nbr (26 + 23 * k + p.1)).all (fun u =>
      decide (u = k / 2 ∨ u = 26 + 23 * k + p.2.1 ∨ u = 26 + 23 * k + p.2.2)) &&
    decide (26 + 23 * k + p.2.1 ∈ nbr (26 + 23 * k + p.1)) &&
    decide (26 + 23 * k + p.2.2 ∈ nbr (26 + 23 * k + p.1)))

def siteOK (k : ℕ) : Bool :=
  (nbr (26 + 23 * k + 0)).all (fun u =>
    decide (u = k / 2 ∨ (26 + 23 * k ≤ u ∧ u < 26 + 23 * k + 23))) &&
  (nbr (26 + 23 * k + 10)).all (fun u =>
    decide (u = k / 2 ∨ (26 + 23 * k ≤ u ∧ u < 26 + 23 * k + 23))) &&
  decide (26 + 23 * k + 10 ∈ nbr (26 + 23 * k + 0)) &&
  decide (26 + 23 * k + 20 ∈ nbr (26 + 23 * k + 0)) &&
  decide (26 + 23 * k + 3 ∈ nbr (26 + 23 * k + 0)) &&
  decide (26 + 23 * k + 6 ∈ nbr (26 + 23 * k + 0)) &&
  decide (26 + 23 * k + 0 ∈ nbr (26 + 23 * k + 10)) &&
  decide (26 + 23 * k + 13 ∈ nbr (26 + 23 * k + 10)) &&
  decide (26 + 23 * k + 16 ∈ nbr (26 + 23 * k + 10))

def rootOK (k : ℕ) : Bool := (List.range 23).all (fun j => decide (26 + 23 * k + j ∈ nbr (k / 2)))

def testOK (m : ℕ) : Bool :=
  (nbr (8 + m)).all (fun u => decide (u = (testE.getD m (0, 0)).1 ∨ u = (testE.getD m (0, 0)).2)) &&
  decide ((testE.getD m (0, 0)).1 ∈ nbr (8 + m)) &&
  decide ((testE.getD m (0, 0)).2 ∈ nbr (8 + m)) &&
  decide ((testE.getD m (0, 0)).1 ≠ (testE.getD m (0, 0)).2)

theorem guardAll : allBelow 16 guardOK = true := by decide +kernel
theorem tipAll : allBelow 16 tipOK = true := by decide +kernel
theorem siteAll : allBelow 16 siteOK = true := by decide +kernel
theorem rootAll : allBelow 16 rootOK = true := by decide +kernel
theorem testAll : allBelow 18 testOK = true := by decide +kernel

theorem guards_lt : ∀ p ∈ guards, p.1 < 23 ∧ p.2 < 23 := by decide
theorem tips_lt : ∀ p ∈ tips, p.1 < 23 ∧ p.2.1 < p.2.2 ∧ p.2.2 < 23 := by decide

theorem guard_facts {k : ℕ} (hk : guardOK k = true) {p : ℕ × ℕ} (hp : p ∈ guards) :
    (∀ u ∈ nbr (26 + 23 * k + p.1), u = k / 2 ∨ u = 26 + 23 * k + p.2) ∧
      k / 2 ∈ nbr (26 + 23 * k + p.1) ∧ 26 + 23 * k + p.2 ∈ nbr (26 + 23 * k + p.1) := by
  unfold guardOK at hk
  rw [List.all_eq_true] at hk
  have := hk p hp
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at this
  exact ⟨this.1.1, this.1.2, this.2⟩

theorem tip_facts {k : ℕ} (hk : tipOK k = true) {p : ℕ × ℕ × ℕ} (hp : p ∈ tips) :
    (∀ u ∈ nbr (26 + 23 * k + p.1),
        u = k / 2 ∨ u = 26 + 23 * k + p.2.1 ∨ u = 26 + 23 * k + p.2.2) ∧
      26 + 23 * k + p.2.1 ∈ nbr (26 + 23 * k + p.1) ∧
      26 + 23 * k + p.2.2 ∈ nbr (26 + 23 * k + p.1) := by
  unfold tipOK at hk
  rw [List.all_eq_true] at hk
  have := hk p hp
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at this
  exact ⟨this.1.1, this.1.2, this.2⟩

/-- Colours as natural numbers (`0` off the vertex set). -/
def cc (c : Fin 394 → Fin 5) (n : ℕ) : ℕ := if h : n < 394 then (c ⟨n, h⟩).val else 0

theorem cc_le (c : Fin 394 → Fin 5) (n : ℕ) : cc c n ≤ 4 := by
  unfold cc
  split
  · exact Nat.lt_succ_iff.mp (c _).isLt
  · omega

theorem um {c : Fin 394 → Fin 5} (hc : UniqueMaxOpen G c) {v : ℕ} (hv : v < 394) :
    ∃ u ∈ nbr v, ∀ w ∈ nbr v, w ≠ u → cc c w < cc c u := by
  obtain ⟨u, hu, hm⟩ := hc ⟨v, hv⟩
  refine ⟨u.val, hu, fun w hw hne => ?_⟩
  have hw' := (nbr_facts hv hw).1
  have h := hm ⟨w, hw'⟩ hw (fun h => hne (congrArg Fin.val h))
  have hu' := u.isLt
  simp only [cc, hw', hu', dite_true, Fin.eta]
  exact h

theorem two_ne {c : Fin 394 → Fin 5} (hc : UniqueMaxOpen G c) {v a b : ℕ} (hv : v < 394)
    (hN : ∀ u ∈ nbr v, u = a ∨ u = b) (ha : a ∈ nbr v) (hb : b ∈ nbr v) (hab : a ≠ b) :
    cc c a ≠ cc c b := by
  obtain ⟨u, hu, hm⟩ := um hc hv
  rcases hN u hu with rfl | rfl
  · have := hm b hb (Ne.symm hab); omega
  · have := hm a ha hab; omega

theorem three_ne {c : Fin 394 → Fin 5} (hc : UniqueMaxOpen G c) {v r a b : ℕ} (hv : v < 394)
    (hN : ∀ u ∈ nbr v, u = r ∨ u = a ∨ u = b) (ha : a ∈ nbr v) (hb : b ∈ nbr v) (hab : a ≠ b)
    (har : a ≠ r) (hr : cc c r = 0) : cc c a ≠ cc c b := by
  obtain ⟨u, hu, hm⟩ := um hc hv
  rcases hN u hu with rfl | rfl | rfl
  · have := hm a ha har; omega
  · have := hm b hb (Ne.symm hab); omega
  · have := hm a ha hab; omega

theorem no_two_top {c : Fin 394 → Fin 5} (hc : UniqueMaxOpen G c) {v x y m : ℕ} (hv : v < 394)
    (hx : x ∈ nbr v) (hy : y ∈ nbr v) (hxy : x ≠ y) (hcx : cc c x = m) (hcy : cc c y = m)
    (hle : ∀ w ∈ nbr v, cc c w ≤ m) : False := by
  obtain ⟨u, hu, hm⟩ := um hc hv
  have hu' := hle u hu
  by_cases hux : x = u
  · subst hux
    have := hm y hy (Ne.symm hxy)
    omega
  · have := hm x hx hux
    omega

theorem tri3 {a b c : ℕ} (ha : a ≠ 0) (ha' : a ≤ 3) (hb : b ≠ 0) (hb' : b ≤ 3) (hc : c ≠ 0)
    (hc' : c ≤ 3) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) : a = 3 ∨ b = 3 ∨ c = 3 := by
  omega

theorem le_of_site {c : Fin 394 → Fin 5} {k : ℕ} {L : List ℕ} (hr : cc c (k / 2) = 0)
    (hle : ∀ j < 23, cc c (26 + 23 * k + j) ≤ 3)
    (hN : ∀ u ∈ L, u = k / 2 ∨ (26 + 23 * k ≤ u ∧ u < 26 + 23 * k + 23)) :
    ∀ w ∈ L, cc c w ≤ 3 := by
  intro w hw
  rcases hN w hw with h | ⟨h1, h2⟩
  · rw [h, hr]; omega
  · have := hle (w - (26 + 23 * k)) (by omega)
    rwa [show 26 + 23 * k + (w - (26 + 23 * k)) = w by omega] at this

/-- Branch lemma: a branch whose root has colour `0` contains a vertex of colour `4`. -/
theorem branch {c : Fin 394 → Fin 5} (hc : UniqueMaxOpen G c) {k : ℕ} (hk : k < 16)
    (hr : cc c (k / 2) = 0) (h4 : ∀ j < 23, cc c (26 + 23 * k + j) ≠ 4) : False := by
  have hidx : ∀ j < 23, 26 + 23 * k + j < 394 := fun j hj => by omega
  have hrk : ∀ j, k / 2 ≠ 26 + 23 * k + j := fun j => by omega
  have hg := allBelow_spec guardAll hk
  have ht := allBelow_spec tipAll hk
  have hs := allBelow_spec siteAll hk
  have g : ∀ p ∈ guards, cc c (26 + 23 * k + p.2) ≠ 0 := by
    intro p hp
    obtain ⟨hN, h1, h2⟩ := guard_facts hg hp
    have hp23 := guards_lt p hp
    have := two_ne hc (hidx p.1 hp23.1) hN h1 h2 (hrk p.2)
    omega
  have tp : ∀ p ∈ tips, cc c (26 + 23 * k + p.2.1) ≠ cc c (26 + 23 * k + p.2.2) := by
    intro p hp
    obtain ⟨hN, h1, h2⟩ := tip_facts ht hp
    have hp23 := tips_lt p hp
    exact three_ne hc (hidx p.1 hp23.1) hN h1 h2 (by omega) (fun h => hrk _ h.symm) hr
  have hle : ∀ j < 23, cc c (26 + 23 * k + j) ≤ 3 := fun j hj => by
    have := h4 j hj
    have := cc_le c (26 + 23 * k + j)
    omega
  simp only [siteOK, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hs
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hNA, hNB⟩, mAB⟩, mAC⟩, mAD⟩, mAE⟩, mBA⟩, mBF⟩, mBH⟩ := hs
  have leA := le_of_site hr hle hNA
  have leB := le_of_site hr hle hNB
  have gA : cc c (26 + 23 * k + 0) ≠ 0 := g (1, 0) (by decide)
  have gB : cc c (26 + 23 * k + 10) ≠ 0 := g (11, 10) (by decide)
  have gC : cc c (26 + 23 * k + 20) ≠ 0 := g (21, 20) (by decide)
  have gD : cc c (26 + 23 * k + 3) ≠ 0 := g (4, 3) (by decide)
  have gE : cc c (26 + 23 * k + 6) ≠ 0 := g (7, 6) (by decide)
  have gF : cc c (26 + 23 * k + 13) ≠ 0 := g (14, 13) (by decide)
  have gH : cc c (26 + 23 * k + 16) ≠ 0 := g (17, 16) (by decide)
  have lA := hle 0 (by norm_num)
  have lB := hle 10 (by norm_num)
  have lC := hle 20 (by norm_num)
  have lD := hle 3 (by norm_num)
  have lE := hle 6 (by norm_num)
  have lF := hle 13 (by norm_num)
  have lH := hle 16 (by norm_num)
  have tAB : cc c (26 + 23 * k + 0) ≠ cc c (26 + 23 * k + 10) :=
    tp (9, 0, 10) (by decide)
  have tAC : cc c (26 + 23 * k + 0) ≠ cc c (26 + 23 * k + 20) :=
    tp (22, 0, 20) (by decide)
  have tBC : cc c (26 + 23 * k + 10) ≠ cc c (26 + 23 * k + 20) :=
    tp (19, 10, 20) (by decide)
  have tAD : cc c (26 + 23 * k + 0) ≠ cc c (26 + 23 * k + 3) :=
    tp (2, 0, 3) (by decide)
  have tAE : cc c (26 + 23 * k + 0) ≠ cc c (26 + 23 * k + 6) :=
    tp (8, 0, 6) (by decide)
  have tDE : cc c (26 + 23 * k + 3) ≠ cc c (26 + 23 * k + 6) :=
    tp (5, 3, 6) (by decide)
  have tBF : cc c (26 + 23 * k + 10) ≠ cc c (26 + 23 * k + 13) :=
    tp (12, 10, 13) (by decide)
  have tBH : cc c (26 + 23 * k + 10) ≠ cc c (26 + 23 * k + 16) :=
    tp (18, 10, 16) (by decide)
  have tFH : cc c (26 + 23 * k + 13) ≠ cc c (26 + 23 * k + 16) :=
    tp (15, 13, 16) (by decide)
  by_cases hA : cc c (26 + 23 * k + 0) = 3
  · have hB3 : cc c (26 + 23 * k + 10) ≠ 3 := fun h => tAB (hA.trans h.symm)
    rcases tri3 gB lB gF lF gH lH tBF tBH tFH with h | h | h
    · exact hB3 h
    · exact no_two_top hc (hidx _ (by norm_num)) mBA mBF (by omega) hA h leB
    · exact no_two_top hc (hidx _ (by norm_num)) mBA mBH (by omega) hA h leB
  · have h1 := tri3 gA lA gB lB gC lC tAB tAC tBC
    have h2 := tri3 gA lA gD lD gE lE tAD tAE tDE
    rcases h1 with h1 | h1 | h1
    · exact hA h1
    · rcases h2 with h2 | h2 | h2
      · exact hA h2
      · exact no_two_top hc (hidx _ (by norm_num)) mAB mAD (by omega) h1 h2 leA
      · exact no_two_top hc (hidx _ (by norm_num)) mAB mAE (by omega) h1 h2 leA
    · rcases h2 with h2 | h2 | h2
      · exact hA h2
      · exact no_two_top hc (hidx _ (by norm_num)) mAC mAD (by omega) h1 h2 leA
      · exact no_two_top hc (hidx _ (by norm_num)) mAC mAE (by omega) h1 h2 leA

/-- Every backbone vertex has a colour above `0`. -/
theorem root_pos {c : Fin 394 → Fin 5} (hc : UniqueMaxOpen G c) {i : ℕ} (hi : i < 8) :
    cc c i ≠ 0 := by
  intro h0
  have e1 : ∃ j < 23, cc c (26 + 23 * (2 * i) + j) = 4 := by
    by_contra hne
    push Not at hne
    exact branch hc (k := 2 * i) (by omega) (by rw [show 2 * i / 2 = i by omega]; exact h0) hne
  have e2 : ∃ j < 23, cc c (26 + 23 * (2 * i + 1) + j) = 4 := by
    by_contra hne
    push Not at hne
    exact branch hc (k := 2 * i + 1) (by omega)
      (by rw [show (2 * i + 1) / 2 = i by omega]; exact h0) hne
  obtain ⟨j1, hj1, c1⟩ := e1
  obtain ⟨j2, hj2, c2⟩ := e2
  have r1 := allBelow_spec rootAll (show 2 * i < 16 by omega)
  have r2 := allBelow_spec rootAll (show 2 * i + 1 < 16 by omega)
  simp only [rootOK, List.all_eq_true, List.mem_range, decide_eq_true_eq] at r1 r2
  have m1 := r1 j1 hj1
  have m2 := r2 j2 hj2
  rw [show 2 * i / 2 = i by omega] at m1
  rw [show (2 * i + 1) / 2 = i by omega] at m2
  exact no_two_top hc (by omega) m1 m2 (by omega) c1 c2 (fun w _ => cc_le c w)

theorem test_ne {c : Fin 394 → Fin 5} (hc : UniqueMaxOpen G c) (m : ℕ) (hm : m < 18) :
    cc c (testE.getD m (0, 0)).1 ≠ cc c (testE.getD m (0, 0)).2 := by
  have := allBelow_spec testAll hm
  simp only [testOK, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at this
  obtain ⟨⟨⟨hN, h1⟩, h2⟩, h3⟩ := this
  exact two_ne hc (by omega) hN h1 h2 h3

theorem period {a b c d e : ℕ} (ha : a ≠ 0) (ha' : a ≤ 4) (hb : b ≠ 0) (hb' : b ≤ 4) (hc : c ≠ 0)
    (hc' : c ≤ 4) (hd : d ≠ 0) (hd' : d ≤ 4) (he : e ≠ 0) (he' : e ≤ 4) (hab : a ≠ b)
    (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) (hbe : b ≠ e)
    (hce : c ≠ e) (hde : d ≠ e) : e = a := by
  omega

theorem four {a b c d : ℕ} (ha : a ≠ 0) (ha' : a ≤ 4) (hb : b ≠ 0) (hb' : b ≤ 4) (hc : c ≠ 0)
    (hc' : c ≤ 4) (hd : d ≠ 0) (hd' : d ≤ 4) (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) : a = 4 ∨ b = 4 ∨ c = 4 ∨ d = 4 := by
  omega

theorem no_colouring {c : Fin 394 → Fin 5} (hc : UniqueMaxOpen G c) : False := by
  have p0 := root_pos hc (i := 0) (by norm_num)
  have p1 := root_pos hc (i := 1) (by norm_num)
  have p2 := root_pos hc (i := 2) (by norm_num)
  have p3 := root_pos hc (i := 3) (by norm_num)
  have p4 := root_pos hc (i := 4) (by norm_num)
  have p5 := root_pos hc (i := 5) (by norm_num)
  have p6 := root_pos hc (i := 6) (by norm_num)
  have p7 := root_pos hc (i := 7) (by norm_num)
  have l0 := cc_le c 0
  have l1 := cc_le c 1
  have l2 := cc_le c 2
  have l3 := cc_le c 3
  have l4 := cc_le c 4
  have l5 := cc_le c 5
  have l6 := cc_le c 6
  have l7 := cc_le c 7
  have h01 : cc c 0 ≠ cc c 1 := test_ne hc 0 (by norm_num)
  have h02 : cc c 0 ≠ cc c 2 := test_ne hc 1 (by norm_num)
  have h12 : cc c 1 ≠ cc c 2 := test_ne hc 2 (by norm_num)
  have h03 : cc c 0 ≠ cc c 3 := test_ne hc 3 (by norm_num)
  have h13 : cc c 1 ≠ cc c 3 := test_ne hc 4 (by norm_num)
  have h23 : cc c 2 ≠ cc c 3 := test_ne hc 5 (by norm_num)
  have h14 : cc c 1 ≠ cc c 4 := test_ne hc 6 (by norm_num)
  have h24 : cc c 2 ≠ cc c 4 := test_ne hc 7 (by norm_num)
  have h34 : cc c 3 ≠ cc c 4 := test_ne hc 8 (by norm_num)
  have h25 : cc c 2 ≠ cc c 5 := test_ne hc 9 (by norm_num)
  have h35 : cc c 3 ≠ cc c 5 := test_ne hc 10 (by norm_num)
  have h45 : cc c 4 ≠ cc c 5 := test_ne hc 11 (by norm_num)
  have h36 : cc c 3 ≠ cc c 6 := test_ne hc 12 (by norm_num)
  have h46 : cc c 4 ≠ cc c 6 := test_ne hc 13 (by norm_num)
  have h56 : cc c 5 ≠ cc c 6 := test_ne hc 14 (by norm_num)
  have h47 : cc c 4 ≠ cc c 7 := test_ne hc 15 (by norm_num)
  have h57 : cc c 5 ≠ cc c 7 := test_ne hc 16 (by norm_num)
  have h67 : cc c 6 ≠ cc c 7 := test_ne hc 17 (by norm_num)
  have e4 := period p0 l0 p1 l1 p2 l2 p3 l3 p4 l4 h01 h02 h03 h12 h13 h23 h14 h24 h34
  have e5 := period p1 l1 p2 l2 p3 l3 p4 l4 p5 l5 h12 h13 h14 h23 h24 h34 h25 h35 h45
  have e6 := period p2 l2 p3 l3 p4 l4 p5 l5 p6 l6 h23 h24 h25 h34 h35 h45 h36 h46 h56
  have e7 := period p3 l3 p4 l4 p5 l5 p6 l6 p7 l7 h34 h35 h36 h45 h46 h56 h47 h57 h67
  rcases four p0 l0 p1 l1 p2 l2 p3 l3 h01 h02 h03 h12 h13 h23 with h | h | h | h
  · exact no_two_top hc (v := 1) (by norm_num) (by decide) (by decide) (by norm_num) h
      (e4.trans h) (fun w _ => cc_le c w)
  · exact no_two_top hc (v := 2) (by norm_num) (by decide) (by decide) (by norm_num) h
      (e5.trans h) (fun w _ => cc_le c w)
  · exact no_two_top hc (v := 3) (by norm_num) (by decide) (by decide) (by norm_num) h
      (e6.trans h) (fun w _ => cc_le c w)
  · exact no_two_top hc (v := 4) (by norm_num) (by decide) (by decide) (by norm_num) h
      (e7.trans h) (fun w _ => cc_le c w)

/-! ## The drawing -/

/-- Coordinates of the backbone and test vertices. -/
def tab0 : List (ℤ × ℤ) := [(0, 0), (5184000, 0), (2592000, 5184000), (2376000, 1296000), (3168000, 2592000), (2778000, 3132000), (2740500, 2187000), (2898625, 2715750), (2586600, 32400), (1323000, 2559600), (3870000, 2592000), (1287900, 631800), (3685500, 631800), (2421900, 3159000), (4136400, 1393200), (2937600, 3790800), (2832300, 1895400), (2677275, 4086450), (2577375, 2288250), (2963475, 2920050), (2573493, 1762762), (2939793, 2362162), (2749668, 2625412), (3026929, 2665828), (2846554, 2915578), (2818522, 2468390)]

/-- Per branch: the vectors `U` and `W` of its affine copy. -/
def tabU : List (ℤ × ℤ) := [(649, (-626)), (223, (-874)), (641, 807), (221, 1007), ((-1255), 333), ((-834), (-296)), ((-902), (-30)), (482, 763), (377, (-801)), ((-505), (-28)), (39, 625), (78, (-208)), (67, 308), ((-111), (-162)), (1, 144), (64, (-75))]

def tabW : List (ℤ × ℤ) := [(626, 649), (874, 223), ((-807), 641), ((-1007), 221), ((-333), (-1255)), (296, (-834)), (30, (-902)), ((-763), 482), (801, 377), (28, (-505)), ((-625), 39), (208, 78), ((-308), 67), (162, (-111)), ((-144), 1), (75, 64)]

/-- Integer coordinates: local vertex `j` of branch `k` sits at `root + x U + (x² + 200) W`,
with `x = j - 11`. -/
def pxy (v : ℕ) : ℤ × ℤ :=
  if v < 26 then tab0.getD v (0, 0) else
    ((tab0.getD ((v - 26) / 23 / 2) (0, 0)).1 +
        (((v - 26) % 23 : ℕ) - 11 : ℤ) * (tabU.getD ((v - 26) / 23) (0, 0)).1 +
        ((((v - 26) % 23 : ℕ) - 11 : ℤ) * (((v - 26) % 23 : ℕ) - 11 : ℤ) + 200) *
          (tabW.getD ((v - 26) / 23) (0, 0)).1,
     (tab0.getD ((v - 26) / 23 / 2) (0, 0)).2 +
        (((v - 26) % 23 : ℕ) - 11 : ℤ) * (tabU.getD ((v - 26) / 23) (0, 0)).2 +
        ((((v - 26) % 23 : ℕ) - 11 : ℤ) * (((v - 26) % 23 : ℕ) - 11 : ℤ) + 200) *
          (tabW.getD ((v - 26) / 23) (0, 0)).2)

/-- Orientation of three integer points. -/
def o (p q r : ℤ × ℤ) : ℤ := (q.1 - p.1) * (r.2 - p.2) - (q.2 - p.2) * (r.1 - p.1)

/-- The triangle `T_k` holding branch `k`. -/
def Ta (k : ℕ) : ℤ × ℤ := pxy (k / 2)

def Tb (k : ℕ) : ℤ × ℤ :=
  ((Ta k).1 + 20 * (tabU.getD k (0, 0)).1 + 330 * (tabW.getD k (0, 0)).1,
   (Ta k).2 + 20 * (tabU.getD k (0, 0)).2 + 330 * (tabW.getD k (0, 0)).2)

def Tc (k : ℕ) : ℤ × ℤ :=
  ((Ta k).1 - 20 * (tabU.getD k (0, 0)).1 + 330 * (tabW.getD k (0, 0)).1,
   (Ta k).2 - 20 * (tabU.getD k (0, 0)).2 + 330 * (tabW.getD k (0, 0)).2)

/-- Groups: `0` is the backbone with its tests, `k + 1` is branch `k`. -/
def grp (v : ℕ) : ℕ := if v < 26 then 0 else (v - 26) / 23 + 1

def Vg (g : ℕ) : List ℕ :=
  if g = 0 then List.range 26 else (List.range 23).map (fun j => 26 + 23 * (g - 1) + j)

/-- The edges `(a, b)`, `a < b`, whose larger end is in group `g`. -/
def EG (g : ℕ) : List (ℕ × ℕ) :=
  (Vg g).flatMap (fun b => ((nbr b).filter (fun a => decide (a < b))).map (fun a => (a, b)))

theorem grp_lt {v : ℕ} (hv : v < 394) : grp v < 17 := by
  unfold grp; split <;> omega

theorem mem_Vg {v : ℕ} (hv : v < 394) : v ∈ Vg (grp v) := by
  unfold Vg grp
  by_cases h : v < 26
  · simp only [h, if_true]
    exact List.mem_range.2 h
  · simp only [h, if_false, Nat.add_one_ne_zero, List.mem_map, List.mem_range]
    exact ⟨(v - 26) % 23, Nat.mod_lt _ (by norm_num), by omega⟩

theorem edge_mem {a b : ℕ} (hb : b < 394) (hab : a < b) (h : a ∈ nbr b) : (a, b) ∈ EG (grp b) := by
  unfold EG
  rw [List.mem_flatMap]
  exact ⟨b, mem_Vg hb, List.mem_map.2 ⟨a, List.mem_filter.2 ⟨h, by simpa using hab⟩, rfl⟩⟩

/-! ### Integer tests -/

/-- `a` and `b` are weakly on one side of `0`, not both `0` (each argument is evaluated once). -/
def sameSide : ℤ → ℤ → Bool
  | Int.ofNat 0, Int.ofNat 0 => false
  | Int.ofNat _, Int.ofNat _ => true
  | Int.negSucc _, Int.negSucc _ => true
  | Int.ofNat 0, Int.negSucc _ => true
  | Int.negSucc _, Int.ofNat 0 => true
  | _, _ => false

theorem sameSide_spec {a b : ℤ} (h : sameSide a b = true) :
    (0 ≤ a ∧ 0 ≤ b ∧ (0 < a ∨ 0 < b)) ∨ (a ≤ 0 ∧ b ≤ 0 ∧ (a < 0 ∨ b < 0)) := by
  rcases a with (_ | a) | a <;> rcases b with (_ | b) | b <;>
    first
    | exact absurd h Bool.false_ne_true
    | (simp only [Int.negSucc_eq, Int.ofNat_eq_natCast]; omega)

def sepBy (p q r s : ℤ × ℤ) : Bool := sameSide (o p q r) (o p q s)

/-- `a` and `b` are weakly on one side of `0`, not both `0`. -/
def sideP (a b : ℤ) : Prop := (0 ≤ a ∧ 0 ≤ b ∧ (0 < a ∨ 0 < b)) ∨ (a ≤ 0 ∧ b ≤ 0 ∧ (a < 0 ∨ b < 0))

/-- The line `pq` weakly separates nothing from the segment `rs`: `r`, `s` lie weakly on one side. -/
def sepP (p q r s : ℤ × ℤ) : Prop := sideP (o p q r) (o p q s)

/-- One of the two segments `pq`, `rs` has the other weakly on one side of its line. -/
def segP (p q r s : ℤ × ℤ) : Prop := sepP p q r s ∨ sepP r s p q

theorem segP_symm {p q r s : ℤ × ℤ} (h : segP p q r s) : segP r s p q := Or.symm h

theorem sideP_mul {d a b : ℤ} (hd : 0 < d) (h : sideP a b) : sideP (d * a) (d * b) := by
  rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
  · refine Or.inl ⟨mul_nonneg hd.le h1, mul_nonneg hd.le h2, ?_⟩
    rcases h3 with h3 | h3
    · exact Or.inl (mul_pos hd h3)
    · exact Or.inr (mul_pos hd h3)
  · refine Or.inr ⟨mul_nonpos_iff.2 (Or.inl ⟨hd.le, h1⟩), mul_nonpos_iff.2 (Or.inl ⟨hd.le, h2⟩), ?_⟩
    rcases h3 with h3 | h3
    · exact Or.inl (mul_neg_of_pos_of_neg hd h3)
    · exact Or.inr (mul_neg_of_pos_of_neg hd h3)

/-- Literal tables of each group's edges and vertices with their coordinates (checked against
`EG`, `Vg` and `pxy` by `litAll`), so that the kernel does not recompute them. -/
def ELs : List (List ((ℕ × ℕ) × ((ℤ × ℤ) × (ℤ × ℤ)))) := [[((0, 1), ((0, 0), (5184000, 0))), ((0, 2), ((0, 0), (2592000, 5184000))), ((1, 2), ((5184000, 0), (2592000, 5184000))), ((0, 3), ((0, 0), (2376000, 1296000))), ((1, 3), ((5184000, 0), (2376000, 1296000))), ((2, 3), ((2592000, 5184000), (2376000, 1296000))), ((1, 4), ((5184000, 0), (3168000, 2592000))), ((2, 4), ((2592000, 5184000), (3168000, 2592000))), ((3, 4), ((2376000, 1296000), (3168000, 2592000))), ((2, 5), ((2592000, 5184000), (2778000, 3132000))), ((3, 5), ((2376000, 1296000), (2778000, 3132000))), ((4, 5), ((3168000, 2592000), (2778000, 3132000))), ((3, 6), ((2376000, 1296000), (2740500, 2187000))), ((4, 6), ((3168000, 2592000), (2740500, 2187000))), ((5, 6), ((2778000, 3132000), (2740500, 2187000))), ((4, 7), ((3168000, 2592000), (2898625, 2715750))), ((5, 7), ((2778000, 3132000), (2898625, 2715750))), ((6, 7), ((2740500, 2187000), (2898625, 2715750))), ((0, 8), ((0, 0), (2586600, 32400))), ((1, 8), ((5184000, 0), (2586600, 32400))), ((0, 9), ((0, 0), (1323000, 2559600))), ((2, 9), ((2592000, 5184000), (1323000, 2559600))), ((1, 10), ((5184000, 0), (3870000, 2592000))), ((2, 10), ((2592000, 5184000), (3870000, 2592000))), ((0, 11), ((0, 0), (1287900, 631800))), ((3, 11), ((2376000, 1296000), (1287900, 631800))), ((1, 12), ((5184000, 0), (3685500, 631800))), ((3, 12), ((2376000, 1296000), (3685500, 631800))), ((2, 13), ((2592000, 5184000), (2421900, 3159000))), ((3, 13), ((2376000, 1296000), (2421900, 3159000))), ((1, 14), ((5184000, 0), (4136400, 1393200))), ((4, 14), ((3168000, 2592000), (4136400, 1393200))), ((2, 15), ((2592000, 5184000), (2937600, 3790800))), ((4, 15), ((3168000, 2592000), (2937600, 3790800))), ((3, 16), ((2376000, 1296000), (2832300, 1895400))), ((4, 16), ((3168000, 2592000), (2832300, 1895400))), ((2, 17), ((2592000, 5184000), (2677275, 4086450))), ((5, 17), ((2778000, 3132000), (2677275, 4086450))), ((3, 18), ((2376000, 1296000), (2577375, 2288250))), ((5, 18), ((2778000, 3132000), (2577375, 2288250))), ((4, 19), ((3168000, 2592000), (2963475, 2920050))), ((5, 19), ((2778000, 3132000), (2963475, 2920050))), ((3, 20), ((2376000, 1296000), (2573493, 1762762))), ((6, 20), ((2740500, 2187000), (2573493, 1762762))), ((4, 21), ((3168000, 2592000), (2939793, 2362162))), ((6, 21), ((2740500, 2187000), (2939793, 2362162))), ((5, 22), ((2778000, 3132000), (2749668, 2625412))), ((6, 22), ((2740500, 2187000), (2749668, 2625412))), ((4, 23), ((3168000, 2592000), (3026929, 2665828))), ((7, 23), ((2898625, 2715750), (3026929, 2665828))), ((5, 24), ((2778000, 3132000), (2846554, 2915578))), ((7, 24), ((2898625, 2715750), (2846554, 2915578))), ((6, 25), ((2740500, 2187000), (2818522, 2468390))), ((7, 25), ((2898625, 2715750), (2818522, 2468390)))], [((0, 26), ((0, 0), (193807, 215215))), ((0, 27), ((0, 0), (181310, 200960))), ((26, 27), ((193807, 215215), (181310, 200960))), ((0, 28), ((0, 0), (170065, 188003))), ((26, 28), ((193807, 215215), (170065, 188003))), ((0, 29), ((0, 0), (160072, 176344))), ((26, 29), ((193807, 215215), (160072, 176344))), ((28, 29), ((170065, 188003), (160072, 176344))), ((0, 30), ((0, 0), (151331, 165983))), ((29, 30), ((160072, 176344), (151331, 165983))), ((0, 31), ((0, 0), (143842, 156920))), ((29, 31), ((160072, 176344), (143842, 156920))), ((0, 32), ((0, 0), (137605, 149155))), ((26, 32), ((193807, 215215), (137605, 149155))), ((29, 32), ((160072, 176344), (137605, 149155))), ((31, 32), ((143842, 156920), (137605, 149155))), ((0, 33), ((0, 0), (132620, 142688))), ((32, 33), ((137605, 149155), (132620, 142688))), ((0, 34), ((0, 0), (128887, 137519))), ((26, 34), ((193807, 215215), (128887, 137519))), ((32, 34), ((137605, 149155), (128887, 137519))), ((0, 35), ((0, 0), (126406, 133648))), ((26, 35), ((193807, 215215), (126406, 133648))), ((0, 36), ((0, 0), (125177, 131075))), ((26, 36), ((193807, 215215), (125177, 131075))), ((35, 36), ((126406, 133648), (125177, 131075))), ((0, 37), ((0, 0), (125200, 129800))), ((36, 37), ((125177, 131075), (125200, 129800))), ((0, 38), ((0, 0), (126475, 129823))), ((36, 38), ((125177, 131075), (126475, 129823))), ((0, 39), ((0, 0), (129002, 131144))), ((36, 39), ((125177, 131075), (129002, 131144))), ((38, 39), ((126475, 129823), (129002, 131144))), ((0, 40), ((0, 0), (132781, 133763))), ((39, 40), ((129002, 131144), (132781, 133763))), ((0, 41), ((0, 0), (137812, 137680))), ((39, 41), ((129002, 131144), (137812, 137680))), ((0, 42), ((0, 0), (144095, 142895))), ((36, 42), ((125177, 131075), (144095, 142895))), ((39, 42), ((129002, 131144), (144095, 142895))), ((41, 42), ((137812, 137680), (144095, 142895))), ((0, 43), ((0, 0), (151630, 149408))), ((42, 43), ((144095, 142895), (151630, 149408))), ((0, 44), ((0, 0), (160417, 157219))), ((36, 44), ((125177, 131075), (160417, 157219))), ((42, 44), ((144095, 142895), (160417, 157219))), ((0, 45), ((0, 0), (170456, 166328))), ((36, 45), ((125177, 131075), (170456, 166328))), ((0, 46), ((0, 0), (181747, 176735))), ((26, 46), ((193807, 215215), (181747, 176735))), ((36, 46), ((125177, 131075), (181747, 176735))), ((45, 46), ((170456, 166328), (181747, 176735))), ((0, 47), ((0, 0), (194290, 188440))), ((46, 47), ((181747, 176735), (194290, 188440))), ((0, 48), ((0, 0), (208085, 201443))), ((26, 48), ((193807, 215215), (208085, 201443))), ((46, 48), ((181747, 176735), (208085, 201443)))], [((0, 49), ((0, 0), (278101, 81197))), ((0, 50), ((0, 0), (259970, 75640))), ((49, 50), ((278101, 81197), (259970, 75640))), ((0, 51), ((0, 0), (243587, 70529))), ((49, 51), ((278101, 81197), (243587, 70529))), ((0, 52), ((0, 0), (228952, 65864))), ((49, 52), ((278101, 81197), (228952, 65864))), ((51, 52), ((243587, 70529), (228952, 65864))), ((0, 53), ((0, 0), (216065, 61645))), ((52, 53), ((228952, 65864), (216065, 61645))), ((0, 54), ((0, 0), (204926, 57872))), ((52, 54), ((228952, 65864), (204926, 57872))), ((0, 55), ((0, 0), (195535, 54545))), ((49, 55), ((278101, 81197), (195535, 54545))), ((52, 55), ((228952, 65864), (195535, 54545))), ((54, 55), ((204926, 57872), (195535, 54545))), ((0, 56), ((0, 0), (187892, 51664))), ((55, 56), ((195535, 54545), (187892, 51664))), ((0, 57), ((0, 0), (181997, 49229))), ((49, 57), ((278101, 81197), (181997, 49229))), ((55, 57), ((195535, 54545), (181997, 49229))), ((0, 58), ((0, 0), (177850, 47240))), ((49, 58), ((278101, 81197), (177850, 47240))), ((0, 59), ((0, 0), (175451, 45697))), ((49, 59), ((278101, 81197), (175451, 45697))), ((58, 59), ((177850, 47240), (175451, 45697))), ((0, 60), ((0, 0), (174800, 44600))), ((59, 60), ((175451, 45697), (174800, 44600))), ((0, 61), ((0, 0), (175897, 43949))), ((59, 61), ((175451, 45697), (175897, 43949))), ((0, 62), ((0, 0), (178742, 43744))), ((59, 62), ((175451, 45697), (178742, 43744))), ((61, 62), ((175897, 43949), (178742, 43744))), ((0, 63), ((0, 0), (183335, 43985))), ((62, 63), ((178742, 43744), (183335, 43985))), ((0, 64), ((0, 0), (189676, 44672))), ((62, 64), ((178742, 43744), (189676, 44672))), ((0, 65), ((0, 0), (197765, 45805))), ((59, 65), ((175451, 45697), (197765, 45805))), ((62, 65), ((178742, 43744), (197765, 45805))), ((64, 65), ((189676, 44672), (197765, 45805))), ((0, 66), ((0, 0), (207602, 47384))), ((65, 66), ((197765, 45805), (207602, 47384))), ((0, 67), ((0, 0), (219187, 49409))), ((59, 67), ((175451, 45697), (219187, 49409))), ((65, 67), ((197765, 45805), (219187, 49409))), ((0, 68), ((0, 0), (232520, 51880))), ((59, 68), ((175451, 45697), (232520, 51880))), ((0, 69), ((0, 0), (247601, 54797))), ((49, 69), ((278101, 81197), (247601, 54797))), ((59, 69), ((175451, 45697), (247601, 54797))), ((68, 69), ((232520, 51880), (247601, 54797))), ((0, 70), ((0, 0), (264430, 58160))), ((69, 70), ((247601, 54797), (264430, 58160))), ((0, 71), ((0, 0), (283007, 61969))), ((49, 71), ((278101, 81197), (283007, 61969))), ((69, 71), ((247601, 54797), (283007, 61969)))], [((1, 72), ((5184000, 0), (4917902, 196884))), ((1, 73), ((5184000, 0), (4935490, 184230))), ((72, 73), ((4917902, 196884), (4935490, 184230))), ((1, 74), ((5184000, 0), (4951464, 172858))), ((72, 74), ((4917902, 196884), (4951464, 172858))), ((1, 75), ((5184000, 0), (4965824, 162768))), ((72, 75), ((4917902, 196884), (4965824, 162768))), ((74, 75), ((4951464, 172858), (4965824, 162768))), ((1, 76), ((5184000, 0), (4978570, 153960))), ((75, 76), ((4965824, 162768), (4978570, 153960))), ((1, 77), ((5184000, 0), (4989702, 146434))), ((75, 77), ((4965824, 162768), (4989702, 146434))), ((1, 78), ((5184000, 0), (4999220, 140190))), ((72, 78), ((4917902, 196884), (4999220, 140190))), ((75, 78), ((4965824, 162768), (4999220, 140190))), ((77, 78), ((4989702, 146434), (4999220, 140190))), ((1, 79), ((5184000, 0), (5007124, 135228))), ((78, 79), ((4999220, 140190), (5007124, 135228))), ((1, 80), ((5184000, 0), (5013414, 131548))), ((72, 80), ((4917902, 196884), (5013414, 131548))), ((78, 80), ((4999220, 140190), (5013414, 131548))), ((1, 81), ((5184000, 0), (5018090, 129150))), ((72, 81), ((4917902, 196884), (5018090, 129150))), ((1, 82), ((5184000, 0), (5021152, 128034))), ((72, 82), ((4917902, 196884), (5021152, 128034))), ((81, 82), ((5018090, 129150), (5021152, 128034))), ((1, 83), ((5184000, 0), (5022600, 128200))), ((82, 83), ((5021152, 128034), (5022600, 128200))), ((1, 84), ((5184000, 0), (5022434, 129648))), ((82, 84), ((5021152, 128034), (5022434, 129648))), ((1, 85), ((5184000, 0), (5020654, 132378))), ((82, 85), ((5021152, 128034), (5020654, 132378))), ((84, 85), ((5022434, 129648), (5020654, 132378))), ((1, 86), ((5184000, 0), (5017260, 136390))), ((85, 86), ((5020654, 132378), (5017260, 136390))), ((1, 87), ((5184000, 0), (5012252, 141684))), ((85, 87), ((5020654, 132378), (5012252, 141684))), ((1, 88), ((5184000, 0), (5005630, 148260))), ((82, 88), ((5021152, 128034), (5005630, 148260))), ((85, 88), ((5020654, 132378), (5005630, 148260))), ((87, 88), ((5012252, 141684), (5005630, 148260))), ((1, 89), ((5184000, 0), (4997394, 156118))), ((88, 89), ((5005630, 148260), (4997394, 156118))), ((1, 90), ((5184000, 0), (4987544, 165258))), ((82, 90), ((5021152, 128034), (4987544, 165258))), ((88, 90), ((5005630, 148260), (4987544, 165258))), ((1, 91), ((5184000, 0), (4976080, 175680))), ((82, 91), ((5021152, 128034), (4976080, 175680))), ((1, 92), ((5184000, 0), (4963002, 187384))), ((72, 92), ((4917902, 196884), (4963002, 187384))), ((82, 92), ((5021152, 128034), (4963002, 187384))), ((91, 92), ((4976080, 175680), (4963002, 187384))), ((1, 93), ((5184000, 0), (4948310, 200370))), ((92, 93), ((4963002, 187384), (4948310, 200370))), ((1, 94), ((5184000, 0), (4932004, 214638))), ((72, 94), ((4917902, 196884), (4932004, 214638))), ((92, 94), ((4963002, 187384), (4932004, 214638)))], [((1, 95), ((5184000, 0), (4858322, 59864))), ((1, 96), ((5184000, 0), (4879690, 56230))), ((95, 96), ((4858322, 59864), (4879690, 56230))), ((1, 97), ((5184000, 0), (4899044, 53038))), ((95, 97), ((4858322, 59864), (4899044, 53038))), ((1, 98), ((5184000, 0), (4916384, 50288))), ((95, 98), ((4858322, 59864), (4916384, 50288))), ((97, 98), ((4899044, 53038), (4916384, 50288))), ((1, 99), ((5184000, 0), (4931710, 47980))), ((98, 99), ((4916384, 50288), (4931710, 47980))), ((1, 100), ((5184000, 0), (4945022, 46114))), ((98, 100), ((4916384, 50288), (4945022, 46114))), ((1, 101), ((5184000, 0), (4956320, 44690))), ((95, 101), ((4858322, 59864), (4956320, 44690))), ((98, 101), ((4916384, 50288), (4956320, 44690))), ((100, 101), ((4945022, 46114), (4956320, 44690))), ((1, 102), ((5184000, 0), (4965604, 43708))), ((101, 102), ((4956320, 44690), (4965604, 43708))), ((1, 103), ((5184000, 0), (4972874, 43168))), ((95, 103), ((4858322, 59864), (4972874, 43168))), ((101, 103), ((4956320, 44690), (4972874, 43168))), ((1, 104), ((5184000, 0), (4978130, 43070))), ((95, 104), ((4858322, 59864), (4978130, 43070))), ((1, 105), ((5184000, 0), (4981372, 43414))), ((95, 105), ((4858322, 59864), (4981372, 43414))), ((104, 105), ((4978130, 43070), (4981372, 43414))), ((1, 106), ((5184000, 0), (4982600, 44200))), ((105, 106), ((4981372, 43414), (4982600, 44200))), ((1, 107), ((5184000, 0), (4981814, 45428))), ((105, 107), ((4981372, 43414), (4981814, 45428))), ((1, 108), ((5184000, 0), (4979014, 47098))), ((105, 108), ((4981372, 43414), (4979014, 47098))), ((107, 108), ((4981814, 45428), (4979014, 47098))), ((1, 109), ((5184000, 0), (4974200, 49210))), ((108, 109), ((4979014, 47098), (4974200, 49210))), ((1, 110), ((5184000, 0), (4967372, 51764))), ((108, 110), ((4979014, 47098), (4967372, 51764))), ((1, 111), ((5184000, 0), (4958530, 54760))), ((105, 111), ((4981372, 43414), (4958530, 54760))), ((108, 111), ((4979014, 47098), (4958530, 54760))), ((110, 111), ((4967372, 51764), (4958530, 54760))), ((1, 112), ((5184000, 0), (4947674, 58198))), ((111, 112), ((4958530, 54760), (4947674, 58198))), ((1, 113), ((5184000, 0), (4934804, 62078))), ((105, 113), ((4981372, 43414), (4934804, 62078))), ((111, 113), ((4958530, 54760), (4934804, 62078))), ((1, 114), ((5184000, 0), (4919920, 66400))), ((105, 114), ((4981372, 43414), (4919920, 66400))), ((1, 115), ((5184000, 0), (4903022, 71164))), ((95, 115), ((4858322, 59864), (4903022, 71164))), ((105, 115), ((4981372, 43414), (4903022, 71164))), ((114, 115), ((4919920, 66400), (4903022, 71164))), ((1, 116), ((5184000, 0), (4884110, 76370))), ((115, 116), ((4903022, 71164), (4884110, 76370))), ((1, 117), ((5184000, 0), (4863184, 82018))), ((95, 117), ((4858322, 59864), (4863184, 82018))), ((115, 117), ((4903022, 71164), (4863184, 82018)))], [((2, 118), ((2592000, 5184000), (2498912, 4777482))), ((2, 119), ((2592000, 5184000), (2504650, 4804170))), ((118, 119), ((2498912, 4777482), (2504650, 4804170))), ((2, 120), ((2592000, 5184000), (2509722, 4828348))), ((118, 120), ((2498912, 4777482), (2509722, 4828348))), ((2, 121), ((2592000, 5184000), (2514128, 4850016))), ((118, 121), ((2498912, 4777482), (2514128, 4850016))), ((120, 121), ((2509722, 4828348), (2514128, 4850016))), ((2, 122), ((2592000, 5184000), (2517868, 4869174))), ((121, 122), ((2514128, 4850016), (2517868, 4869174))), ((2, 123), ((2592000, 5184000), (2520942, 4885822))), ((121, 123), ((2514128, 4850016), (2520942, 4885822))), ((2, 124), ((2592000, 5184000), (2523350, 4899960))), ((118, 124), ((2498912, 4777482), (2523350, 4899960))), ((121, 124), ((2514128, 4850016), (2523350, 4899960))), ((123, 124), ((2520942, 4885822), (2523350, 4899960))), ((2, 125), ((2592000, 5184000), (2525092, 4911588))), ((124, 125), ((2523350, 4899960), (2525092, 4911588))), ((2, 126), ((2592000, 5184000), (2526168, 4920706))), ((118, 126), ((2498912, 4777482), (2526168, 4920706))), ((124, 126), ((2523350, 4899960), (2526168, 4920706))), ((2, 127), ((2592000, 5184000), (2526578, 4927314))), ((118, 127), ((2498912, 4777482), (2526578, 4927314))), ((2, 128), ((2592000, 5184000), (2526322, 4931412))), ((118, 128), ((2498912, 4777482), (2526322, 4931412))), ((127, 128), ((2526578, 4927314), (2526322, 4931412))), ((2, 129), ((2592000, 5184000), (2525400, 4933000))), ((128, 129), ((2526322, 4931412), (2525400, 4933000))), ((2, 130), ((2592000, 5184000), (2523812, 4932078))), ((128, 130), ((2526322, 4931412), (2523812, 4932078))), ((2, 131), ((2592000, 5184000), (2521558, 4928646))), ((128, 131), ((2526322, 4931412), (2521558, 4928646))), ((130, 131), ((2523812, 4932078), (2521558, 4928646))), ((2, 132), ((2592000, 5184000), (2518638, 4922704))), ((131, 132), ((2521558, 4928646), (2518638, 4922704))), ((2, 133), ((2592000, 5184000), (2515052, 4914252))), ((131, 133), ((2521558, 4928646), (2515052, 4914252))), ((2, 134), ((2592000, 5184000), (2510800, 4903290))), ((128, 134), ((2526322, 4931412), (2510800, 4903290))), ((131, 134), ((2521558, 4928646), (2510800, 4903290))), ((133, 134), ((2515052, 4914252), (2510800, 4903290))), ((2, 135), ((2592000, 5184000), (2505882, 4889818))), ((134, 135), ((2510800, 4903290), (2505882, 4889818))), ((2, 136), ((2592000, 5184000), (2500298, 4873836))), ((128, 136), ((2526322, 4931412), (2500298, 4873836))), ((134, 136), ((2510800, 4903290), (2500298, 4873836))), ((2, 137), ((2592000, 5184000), (2494048, 4855344))), ((128, 137), ((2526322, 4931412), (2494048, 4855344))), ((2, 138), ((2592000, 5184000), (2487132, 4834342))), ((118, 138), ((2498912, 4777482), (2487132, 4834342))), ((128, 138), ((2526322, 4931412), (2487132, 4834342))), ((137, 138), ((2494048, 4855344), (2487132, 4834342))), ((2, 139), ((2592000, 5184000), (2479550, 4810830))), ((138, 139), ((2487132, 4834342), (2479550, 4810830))), ((2, 140), ((2592000, 5184000), (2471302, 4784808))), ((118, 140), ((2498912, 4777482), (2471302, 4784808))), ((138, 140), ((2487132, 4834342), (2471302, 4784808)))], [((2, 141), ((2592000, 5184000), (2696190, 4919542))), ((2, 142), ((2592000, 5184000), (2689140, 4936760))), ((141, 142), ((2696190, 4919542), (2689140, 4936760))), ((2, 143), ((2592000, 5184000), (2682682, 4952310))), ((141, 143), ((2696190, 4919542), (2682682, 4952310))), ((2, 144), ((2592000, 5184000), (2676816, 4966192))), ((141, 144), ((2696190, 4919542), (2676816, 4966192))), ((143, 144), ((2682682, 4952310), (2676816, 4966192))), ((2, 145), ((2592000, 5184000), (2671542, 4978406))), ((144, 145), ((2676816, 4966192), (2671542, 4978406))), ((2, 146), ((2592000, 5184000), (2666860, 4988952))), ((144, 146), ((2676816, 4966192), (2666860, 4988952))), ((2, 147), ((2592000, 5184000), (2662770, 4997830))), ((141, 147), ((2696190, 4919542), (2662770, 4997830))), ((144, 147), ((2676816, 4966192), (2662770, 4997830))), ((146, 147), ((2666860, 4988952), (2662770, 4997830))), ((2, 148), ((2592000, 5184000), (2659272, 5005040))), ((147, 148), ((2662770, 4997830), (2659272, 5005040))), ((2, 149), ((2592000, 5184000), (2656366, 5010582))), ((141, 149), ((2696190, 4919542), (2656366, 5010582))), ((147, 149), ((2662770, 4997830), (2656366, 5010582))), ((2, 150), ((2592000, 5184000), (2654052, 5014456))), ((141, 150), ((2696190, 4919542), (2654052, 5014456))), ((2, 151), ((2592000, 5184000), (2652330, 5016662))), ((141, 151), ((2696190, 4919542), (2652330, 5016662))), ((150, 151), ((2654052, 5014456), (2652330, 5016662))), ((2, 152), ((2592000, 5184000), (2651200, 5017200))), ((151, 152), ((2652330, 5016662), (2651200, 5017200))), ((2, 153), ((2592000, 5184000), (2650662, 5016070))), ((151, 153), ((2652330, 5016662), (2650662, 5016070))), ((2, 154), ((2592000, 5184000), (2650716, 5013272))), ((151, 154), ((2652330, 5016662), (2650716, 5013272))), ((153, 154), ((2650662, 5016070), (2650716, 5013272))), ((2, 155), ((2592000, 5184000), (2651362, 5008806))), ((154, 155), ((2650716, 5013272), (2651362, 5008806))), ((2, 156), ((2592000, 5184000), (2652600, 5002672))), ((154, 156), ((2650716, 5013272), (2652600, 5002672))), ((2, 157), ((2592000, 5184000), (2654430, 4994870))), ((151, 157), ((2652330, 5016662), (2654430, 4994870))), ((154, 157), ((2650716, 5013272), (2654430, 4994870))), ((156, 157), ((2652600, 5002672), (2654430, 4994870))), ((2, 158), ((2592000, 5184000), (2656852, 4985400))), ((157, 158), ((2654430, 4994870), (2656852, 4985400))), ((2, 159), ((2592000, 5184000), (2659866, 4974262))), ((151, 159), ((2652330, 5016662), (2659866, 4974262))), ((157, 159), ((2654430, 4994870), (2659866, 4974262))), ((2, 160), ((2592000, 5184000), (2663472, 4961456))), ((151, 160), ((2652330, 5016662), (2663472, 4961456))), ((2, 161), ((2592000, 5184000), (2667670, 4946982))), ((141, 161), ((2696190, 4919542), (2667670, 4946982))), ((151, 161), ((2652330, 5016662), (2667670, 4946982))), ((160, 161), ((2663472, 4961456), (2667670, 4946982))), ((2, 162), ((2592000, 5184000), (2672460, 4930840))), ((161, 162), ((2667670, 4946982), (2672460, 4930840))), ((2, 163), ((2592000, 5184000), (2677842, 4913030))), ((141, 163), ((2696190, 4919542), (2677842, 4913030))), ((161, 163), ((2667670, 4946982), (2677842, 4913030)))], [((3, 164), ((2376000, 1296000), (2395552, 1006788))), ((3, 165), ((2376000, 1296000), (2394020, 1025700))), ((164, 165), ((2395552, 1006788), (2394020, 1025700))), ((3, 166), ((2376000, 1296000), (2392548, 1042808))), ((164, 166), ((2395552, 1006788), (2392548, 1042808))), ((3, 167), ((2376000, 1296000), (2391136, 1058112))), ((164, 167), ((2395552, 1006788), (2391136, 1058112))), ((166, 167), ((2392548, 1042808), (2391136, 1058112))), ((3, 168), ((2376000, 1296000), (2389784, 1071612))), ((167, 168), ((2391136, 1058112), (2389784, 1071612))), ((3, 169), ((2376000, 1296000), (2388492, 1083308))), ((167, 169), ((2391136, 1058112), (2388492, 1083308))), ((3, 170), ((2376000, 1296000), (2387260, 1093200))), ((164, 170), ((2395552, 1006788), (2387260, 1093200))), ((167, 170), ((2391136, 1058112), (2387260, 1093200))), ((169, 170), ((2388492, 1083308), (2387260, 1093200))), ((3, 171), ((2376000, 1296000), (2386088, 1101288))), ((170, 171), ((2387260, 1093200), (2386088, 1101288))), ((3, 172), ((2376000, 1296000), (2384976, 1107572))), ((164, 172), ((2395552, 1006788), (2384976, 1107572))), ((170, 172), ((2387260, 1093200), (2384976, 1107572))), ((3, 173), ((2376000, 1296000), (2383924, 1112052))), ((164, 173), ((2395552, 1006788), (2383924, 1112052))), ((3, 174), ((2376000, 1296000), (2382932, 1114728))), ((164, 174), ((2395552, 1006788), (2382932, 1114728))), ((173, 174), ((2383924, 1112052), (2382932, 1114728))), ((3, 175), ((2376000, 1296000), (2382000, 1115600))), ((174, 175), ((2382932, 1114728), (2382000, 1115600))), ((3, 176), ((2376000, 1296000), (2381128, 1114668))), ((174, 176), ((2382932, 1114728), (2381128, 1114668))), ((3, 177), ((2376000, 1296000), (2380316, 1111932))), ((174, 177), ((2382932, 1114728), (2380316, 1111932))), ((176, 177), ((2381128, 1114668), (2380316, 1111932))), ((3, 178), ((2376000, 1296000), (2379564, 1107392))), ((177, 178), ((2380316, 1111932), (2379564, 1107392))), ((3, 179), ((2376000, 1296000), (2378872, 1101048))), ((177, 179), ((2380316, 1111932), (2378872, 1101048))), ((3, 180), ((2376000, 1296000), (2378240, 1092900))), ((174, 180), ((2382932, 1114728), (2378240, 1092900))), ((177, 180), ((2380316, 1111932), (2378240, 1092900))), ((179, 180), ((2378872, 1101048), (2378240, 1092900))), ((3, 181), ((2376000, 1296000), (2377668, 1082948))), ((180, 181), ((2378240, 1092900), (2377668, 1082948))), ((3, 182), ((2376000, 1296000), (2377156, 1071192))), ((174, 182), ((2382932, 1114728), (2377156, 1071192))), ((180, 182), ((2378240, 1092900), (2377156, 1071192))), ((3, 183), ((2376000, 1296000), (2376704, 1057632))), ((174, 183), ((2382932, 1114728), (2376704, 1057632))), ((3, 184), ((2376000, 1296000), (2376312, 1042268))), ((164, 184), ((2395552, 1006788), (2376312, 1042268))), ((174, 184), ((2382932, 1114728), (2376312, 1042268))), ((183, 184), ((2376704, 1057632), (2376312, 1042268))), ((3, 185), ((2376000, 1296000), (2375980, 1025100))), ((184, 185), ((2376312, 1042268), (2375980, 1025100))), ((3, 186), ((2376000, 1296000), (2375708, 1006128))), ((164, 186), ((2395552, 1006788), (2375708, 1006128))), ((184, 186), ((2376312, 1042268), (2375708, 1006128)))], [((3, 187), ((2376000, 1296000), (2125775, 1442329))), ((3, 188), ((2376000, 1296000), (2142280, 1432970))), ((187, 188), ((2125775, 1442329), (2142280, 1432970))), ((3, 189), ((2376000, 1296000), (2157259, 1424575))), ((187, 189), ((2125775, 1442329), (2157259, 1424575))), ((3, 190), ((2376000, 1296000), (2170712, 1417144))), ((187, 190), ((2125775, 1442329), (2170712, 1417144))), ((189, 190), ((2157259, 1424575), (2170712, 1417144))), ((3, 191), ((2376000, 1296000), (2182639, 1410677))), ((190, 191), ((2170712, 1417144), (2182639, 1410677))), ((3, 192), ((2376000, 1296000), (2193040, 1405174))), ((190, 192), ((2170712, 1417144), (2193040, 1405174))), ((3, 193), ((2376000, 1296000), (2201915, 1400635))), ((187, 193), ((2125775, 1442329), (2201915, 1400635))), ((190, 193), ((2170712, 1417144), (2201915, 1400635))), ((192, 193), ((2193040, 1405174), (2201915, 1400635))), ((3, 194), ((2376000, 1296000), (2209264, 1397060))), ((193, 194), ((2201915, 1400635), (2209264, 1397060))), ((3, 195), ((2376000, 1296000), (2215087, 1394449))), ((187, 195), ((2125775, 1442329), (2215087, 1394449))), ((193, 195), ((2201915, 1400635), (2215087, 1394449))), ((3, 196), ((2376000, 1296000), (2219384, 1392802))), ((187, 196), ((2125775, 1442329), (2219384, 1392802))), ((3, 197), ((2376000, 1296000), (2222155, 1392119))), ((187, 197), ((2125775, 1442329), (2222155, 1392119))), ((196, 197), ((2219384, 1392802), (2222155, 1392119))), ((3, 198), ((2376000, 1296000), (2223400, 1392400))), ((197, 198), ((2222155, 1392119), (2223400, 1392400))), ((3, 199), ((2376000, 1296000), (2223119, 1393645))), ((197, 199), ((2222155, 1392119), (2223119, 1393645))), ((3, 200), ((2376000, 1296000), (2221312, 1395854))), ((197, 200), ((2222155, 1392119), (2221312, 1395854))), ((199, 200), ((2223119, 1393645), (2221312, 1395854))), ((3, 201), ((2376000, 1296000), (2217979, 1399027))), ((200, 201), ((2221312, 1395854), (2217979, 1399027))), ((3, 202), ((2376000, 1296000), (2213120, 1403164))), ((200, 202), ((2221312, 1395854), (2213120, 1403164))), ((3, 203), ((2376000, 1296000), (2206735, 1408265))), ((197, 203), ((2222155, 1392119), (2206735, 1408265))), ((200, 203), ((2221312, 1395854), (2206735, 1408265))), ((202, 203), ((2213120, 1403164), (2206735, 1408265))), ((3, 204), ((2376000, 1296000), (2198824, 1414330))), ((203, 204), ((2206735, 1408265), (2198824, 1414330))), ((3, 205), ((2376000, 1296000), (2189387, 1421359))), ((197, 205), ((2222155, 1392119), (2189387, 1421359))), ((203, 205), ((2206735, 1408265), (2189387, 1421359))), ((3, 206), ((2376000, 1296000), (2178424, 1429352))), ((197, 206), ((2222155, 1392119), (2178424, 1429352))), ((3, 207), ((2376000, 1296000), (2165935, 1438309))), ((187, 207), ((2125775, 1442329), (2165935, 1438309))), ((197, 207), ((2222155, 1392119), (2165935, 1438309))), ((206, 207), ((2178424, 1429352), (2165935, 1438309))), ((3, 208), ((2376000, 1296000), (2151920, 1448230))), ((207, 208), ((2165935, 1438309), (2151920, 1448230))), ((3, 209), ((2376000, 1296000), (2136379, 1459115))), ((187, 209), ((2125775, 1442329), (2136379, 1459115))), ((207, 209), ((2165935, 1438309), (2136379, 1459115)))], [((4, 210), ((3168000, 2592000), (3420974, 2721828))), ((4, 211), ((3168000, 2592000), (3404530, 2713110))), ((210, 211), ((3420974, 2721828), (3404530, 2713110))), ((4, 212), ((3168000, 2592000), (3389688, 2705146))), ((210, 212), ((3420974, 2721828), (3389688, 2705146))), ((4, 213), ((3168000, 2592000), (3376448, 2697936))), ((210, 213), ((3420974, 2721828), (3376448, 2697936))), ((212, 213), ((3389688, 2705146), (3376448, 2697936))), ((4, 214), ((3168000, 2592000), (3364810, 2691480))), ((213, 214), ((3376448, 2697936), (3364810, 2691480))), ((4, 215), ((3168000, 2592000), (3354774, 2685778))), ((213, 215), ((3376448, 2697936), (3354774, 2685778))), ((4, 216), ((3168000, 2592000), (3346340, 2680830))), ((210, 216), ((3420974, 2721828), (3346340, 2680830))), ((213, 216), ((3376448, 2697936), (3346340, 2680830))), ((215, 216), ((3354774, 2685778), (3346340, 2680830))), ((4, 217), ((3168000, 2592000), (3339508, 2676636))), ((216, 217), ((3346340, 2680830), (3339508, 2676636))), ((4, 218), ((3168000, 2592000), (3334278, 2673196))), ((210, 218), ((3420974, 2721828), (3334278, 2673196))), ((216, 218), ((3346340, 2680830), (3334278, 2673196))), ((4, 219), ((3168000, 2592000), (3330650, 2670510))), ((210, 219), ((3420974, 2721828), (3330650, 2670510))), ((4, 220), ((3168000, 2592000), (3328624, 2668578))), ((210, 220), ((3420974, 2721828), (3328624, 2668578))), ((219, 220), ((3330650, 2670510), (3328624, 2668578))), ((4, 221), ((3168000, 2592000), (3328200, 2667400))), ((220, 221), ((3328624, 2668578), (3328200, 2667400))), ((4, 222), ((3168000, 2592000), (3329378, 2666976))), ((220, 222), ((3328624, 2668578), (3329378, 2666976))), ((4, 223), ((3168000, 2592000), (3332158, 2667306))), ((220, 223), ((3328624, 2668578), (3332158, 2667306))), ((222, 223), ((3329378, 2666976), (3332158, 2667306))), ((4, 224), ((3168000, 2592000), (3336540, 2668390))), ((223, 224), ((3332158, 2667306), (3336540, 2668390))), ((4, 225), ((3168000, 2592000), (3342524, 2670228))), ((223, 225), ((3332158, 2667306), (3342524, 2670228))), ((4, 226), ((3168000, 2592000), (3350110, 2672820))), ((220, 226), ((3328624, 2668578), (3350110, 2672820))), ((223, 226), ((3332158, 2667306), (3350110, 2672820))), ((225, 226), ((3342524, 2670228), (3350110, 2672820))), ((4, 227), ((3168000, 2592000), (3359298, 2676166))), ((226, 227), ((3350110, 2672820), (3359298, 2676166))), ((4, 228), ((3168000, 2592000), (3370088, 2680266))), ((220, 228), ((3328624, 2668578), (3370088, 2680266))), ((226, 228), ((3350110, 2672820), (3370088, 2680266))), ((4, 229), ((3168000, 2592000), (3382480, 2685120))), ((220, 229), ((3328624, 2668578), (3382480, 2685120))), ((4, 230), ((3168000, 2592000), (3396474, 2690728))), ((210, 230), ((3420974, 2721828), (3396474, 2690728))), ((220, 230), ((3328624, 2668578), (3396474, 2690728))), ((229, 230), ((3382480, 2685120), (3396474, 2690728))), ((4, 231), ((3168000, 2592000), (3412070, 2697090))), ((230, 231), ((3396474, 2690728), (3412070, 2697090))), ((4, 232), ((3168000, 2592000), (3429268, 2704206))), ((210, 232), ((3420974, 2721828), (3429268, 2704206))), ((230, 232), ((3396474, 2690728), (3429268, 2704206)))], [((4, 233), ((3168000, 2592000), (3182543, 2430203))), ((4, 234), ((3168000, 2592000), (3181450, 2440780))), ((233, 234), ((3182543, 2430203), (3181450, 2440780))), ((4, 235), ((3168000, 2592000), (3180413, 2450347))), ((233, 235), ((3182543, 2430203), (3180413, 2450347))), ((4, 236), ((3168000, 2592000), (3179432, 2458904))), ((233, 236), ((3182543, 2430203), (3179432, 2458904))), ((235, 236), ((3180413, 2450347), (3179432, 2458904))), ((4, 237), ((3168000, 2592000), (3178507, 2466451))), ((236, 237), ((3179432, 2458904), (3178507, 2466451))), ((4, 238), ((3168000, 2592000), (3177638, 2472988))), ((236, 238), ((3179432, 2458904), (3177638, 2472988))), ((4, 239), ((3168000, 2592000), (3176825, 2478515))), ((233, 239), ((3182543, 2430203), (3176825, 2478515))), ((236, 239), ((3179432, 2458904), (3176825, 2478515))), ((238, 239), ((3177638, 2472988), (3176825, 2478515))), ((4, 240), ((3168000, 2592000), (3176068, 2483032))), ((239, 240), ((3176825, 2478515), (3176068, 2483032))), ((4, 241), ((3168000, 2592000), (3175367, 2486539))), ((233, 241), ((3182543, 2430203), (3175367, 2486539))), ((239, 241), ((3176825, 2478515), (3175367, 2486539))), ((4, 242), ((3168000, 2592000), (3174722, 2489036))), ((233, 242), ((3182543, 2430203), (3174722, 2489036))), ((4, 243), ((3168000, 2592000), (3174133, 2490523))), ((233, 243), ((3182543, 2430203), (3174133, 2490523))), ((242, 243), ((3174722, 2489036), (3174133, 2490523))), ((4, 244), ((3168000, 2592000), (3173600, 2491000))), ((243, 244), ((3174133, 2490523), (3173600, 2491000))), ((4, 245), ((3168000, 2592000), (3173123, 2490467))), ((243, 245), ((3174133, 2490523), (3173123, 2490467))), ((4, 246), ((3168000, 2592000), (3172702, 2488924))), ((243, 246), ((3174133, 2490523), (3172702, 2488924))), ((245, 246), ((3173123, 2490467), (3172702, 2488924))), ((4, 247), ((3168000, 2592000), (3172337, 2486371))), ((246, 247), ((3172702, 2488924), (3172337, 2486371))), ((4, 248), ((3168000, 2592000), (3172028, 2482808))), ((246, 248), ((3172702, 2488924), (3172028, 2482808))), ((4, 249), ((3168000, 2592000), (3171775, 2478235))), ((243, 249), ((3174133, 2490523), (3171775, 2478235))), ((246, 249), ((3172702, 2488924), (3171775, 2478235))), ((248, 249), ((3172028, 2482808), (3171775, 2478235))), ((4, 250), ((3168000, 2592000), (3171578, 2472652))), ((249, 250), ((3171775, 2478235), (3171578, 2472652))), ((4, 251), ((3168000, 2592000), (3171437, 2466059))), ((243, 251), ((3174133, 2490523), (3171437, 2466059))), ((249, 251), ((3171775, 2478235), (3171437, 2466059))), ((4, 252), ((3168000, 2592000), (3171352, 2458456))), ((243, 252), ((3174133, 2490523), (3171352, 2458456))), ((4, 253), ((3168000, 2592000), (3171323, 2449843))), ((233, 253), ((3182543, 2430203), (3171323, 2449843))), ((243, 253), ((3174133, 2490523), (3171323, 2449843))), ((252, 253), ((3171352, 2458456), (3171323, 2449843))), ((4, 254), ((3168000, 2592000), (3171350, 2440220))), ((253, 254), ((3171323, 2449843), (3171350, 2440220))), ((4, 255), ((3168000, 2592000), (3171433, 2429587))), ((233, 255), ((3182543, 2430203), (3171433, 2429587))), ((253, 255), ((3171323, 2449843), (3171433, 2429587)))], [((5, 256), ((2778000, 3132000), (2576946, 3137644))), ((5, 257), ((2778000, 3132000), (2590110, 3137450))), ((256, 257), ((2576946, 3137644), (2590110, 3137450))), ((5, 258), ((2778000, 3132000), (2602024, 3137334))), ((256, 258), ((2576946, 3137644), (2602024, 3137334))), ((5, 259), ((2778000, 3132000), (2612688, 3137296))), ((256, 259), ((2576946, 3137644), (2612688, 3137296))), ((258, 259), ((2602024, 3137334), (2612688, 3137296))), ((5, 260), ((2778000, 3132000), (2622102, 3137336))), ((259, 260), ((2612688, 3137296), (2622102, 3137336))), ((5, 261), ((2778000, 3132000), (2630266, 3137454))), ((259, 261), ((2612688, 3137296), (2630266, 3137454))), ((5, 262), ((2778000, 3132000), (2637180, 3137650))), ((256, 262), ((2576946, 3137644), (2637180, 3137650))), ((259, 262), ((2612688, 3137296), (2637180, 3137650))), ((261, 262), ((2630266, 3137454), (2637180, 3137650))), ((5, 263), ((2778000, 3132000), (2642844, 3137924))), ((262, 263), ((2637180, 3137650), (2642844, 3137924))), ((5, 264), ((2778000, 3132000), (2647258, 3138276))), ((256, 264), ((2576946, 3137644), (2647258, 3138276))), ((262, 264), ((2637180, 3137650), (2647258, 3138276))), ((5, 265), ((2778000, 3132000), (2650422, 3138706))), ((256, 265), ((2576946, 3137644), (2650422, 3138706))), ((5, 266), ((2778000, 3132000), (2652336, 3139214))), ((256, 266), ((2576946, 3137644), (2652336, 3139214))), ((265, 266), ((2650422, 3138706), (2652336, 3139214))), ((5, 267), ((2778000, 3132000), (2653000, 3139800))), ((266, 267), ((2652336, 3139214), (2653000, 3139800))), ((5, 268), ((2778000, 3132000), (2652414, 3140464))), ((266, 268), ((2652336, 3139214), (2652414, 3140464))), ((5, 269), ((2778000, 3132000), (2650578, 3141206))), ((266, 269), ((2652336, 3139214), (2650578, 3141206))), ((268, 269), ((2652414, 3140464), (2650578, 3141206))), ((5, 270), ((2778000, 3132000), (2647492, 3142026))), ((269, 270), ((2650578, 3141206), (2647492, 3142026))), ((5, 271), ((2778000, 3132000), (2643156, 3142924))), ((269, 271), ((2650578, 3141206), (2643156, 3142924))), ((5, 272), ((2778000, 3132000), (2637570, 3143900))), ((266, 272), ((2652336, 3139214), (2637570, 3143900))), ((269, 272), ((2650578, 3141206), (2637570, 3143900))), ((271, 272), ((2643156, 3142924), (2637570, 3143900))), ((5, 273), ((2778000, 3132000), (2630734, 3144954))), ((272, 273), ((2637570, 3143900), (2630734, 3144954))), ((5, 274), ((2778000, 3132000), (2622648, 3146086))), ((266, 274), ((2652336, 3139214), (2622648, 3146086))), ((272, 274), ((2637570, 3143900), (2622648, 3146086))), ((5, 275), ((2778000, 3132000), (2613312, 3147296))), ((266, 275), ((2652336, 3139214), (2613312, 3147296))), ((5, 276), ((2778000, 3132000), (2602726, 3148584))), ((256, 276), ((2576946, 3137644), (2602726, 3148584))), ((266, 276), ((2652336, 3139214), (2602726, 3148584))), ((275, 276), ((2613312, 3147296), (2602726, 3148584))), ((5, 277), ((2778000, 3132000), (2590890, 3149950))), ((276, 277), ((2602726, 3148584), (2590890, 3149950))), ((5, 278), ((2778000, 3132000), (2577804, 3151394))), ((256, 278), ((2576946, 3137644), (2577804, 3151394))), ((276, 278), ((2602726, 3148584), (2577804, 3151394)))], [((5, 279), ((2778000, 3132000), (2843910, 3159326))), ((5, 280), ((2778000, 3132000), (2839620, 3157480))), ((279, 280), ((2843910, 3159326), (2839620, 3157480))), ((5, 281), ((2778000, 3132000), (2835746, 3155790))), ((279, 281), ((2843910, 3159326), (2835746, 3155790))), ((5, 282), ((2778000, 3132000), (2832288, 3154256))), ((279, 282), ((2843910, 3159326), (2832288, 3154256))), ((281, 282), ((2835746, 3155790), (2832288, 3154256))), ((5, 283), ((2778000, 3132000), (2829246, 3152878))), ((282, 283), ((2832288, 3154256), (2829246, 3152878))), ((5, 284), ((2778000, 3132000), (2826620, 3151656))), ((282, 284), ((2832288, 3154256), (2826620, 3151656))), ((5, 285), ((2778000, 3132000), (2824410, 3150590))), ((279, 285), ((2843910, 3159326), (2824410, 3150590))), ((282, 285), ((2832288, 3154256), (2824410, 3150590))), ((284, 285), ((2826620, 3151656), (2824410, 3150590))), ((5, 286), ((2778000, 3132000), (2822616, 3149680))), ((285, 286), ((2824410, 3150590), (2822616, 3149680))), ((5, 287), ((2778000, 3132000), (2821238, 3148926))), ((279, 287), ((2843910, 3159326), (2821238, 3148926))), ((285, 287), ((2824410, 3150590), (2821238, 3148926))), ((5, 288), ((2778000, 3132000), (2820276, 3148328))), ((279, 288), ((2843910, 3159326), (2820276, 3148328))), ((5, 289), ((2778000, 3132000), (2819730, 3147886))), ((279, 289), ((2843910, 3159326), (2819730, 3147886))), ((288, 289), ((2820276, 3148328), (2819730, 3147886))), ((5, 290), ((2778000, 3132000), (2819600, 3147600))), ((289, 290), ((2819730, 3147886), (2819600, 3147600))), ((5, 291), ((2778000, 3132000), (2819886, 3147470))), ((289, 291), ((2819730, 3147886), (2819886, 3147470))), ((5, 292), ((2778000, 3132000), (2820588, 3147496))), ((289, 292), ((2819730, 3147886), (2820588, 3147496))), ((291, 292), ((2819886, 3147470), (2820588, 3147496))), ((5, 293), ((2778000, 3132000), (2821706, 3147678))), ((292, 293), ((2820588, 3147496), (2821706, 3147678))), ((5, 294), ((2778000, 3132000), (2823240, 3148016))), ((292, 294), ((2820588, 3147496), (2823240, 3148016))), ((5, 295), ((2778000, 3132000), (2825190, 3148510))), ((289, 295), ((2819730, 3147886), (2825190, 3148510))), ((292, 295), ((2820588, 3147496), (2825190, 3148510))), ((294, 295), ((2823240, 3148016), (2825190, 3148510))), ((5, 296), ((2778000, 3132000), (2827556, 3149160))), ((295, 296), ((2825190, 3148510), (2827556, 3149160))), ((5, 297), ((2778000, 3132000), (2830338, 3149966))), ((289, 297), ((2819730, 3147886), (2830338, 3149966))), ((295, 297), ((2825190, 3148510), (2830338, 3149966))), ((5, 298), ((2778000, 3132000), (2833536, 3150928))), ((289, 298), ((2819730, 3147886), (2833536, 3150928))), ((5, 299), ((2778000, 3132000), (2837150, 3152046))), ((279, 299), ((2843910, 3159326), (2837150, 3152046))), ((289, 299), ((2819730, 3147886), (2837150, 3152046))), ((298, 299), ((2833536, 3150928), (2837150, 3152046))), ((5, 300), ((2778000, 3132000), (2841180, 3153320))), ((299, 300), ((2837150, 3152046), (2841180, 3153320))), ((5, 301), ((2778000, 3132000), (2845626, 3154750))), ((279, 301), ((2843910, 3159326), (2845626, 3154750))), ((299, 301), ((2837150, 3152046), (2845626, 3154750)))], [((6, 302), ((2740500, 2187000), (2640895, 2205119))), ((6, 303), ((2740500, 2187000), (2647430, 2204020))), ((302, 303), ((2640895, 2205119), (2647430, 2204020))), ((6, 304), ((2740500, 2187000), (2653349, 2203055))), ((302, 304), ((2640895, 2205119), (2653349, 2203055))), ((6, 305), ((2740500, 2187000), (2658652, 2202224))), ((302, 305), ((2640895, 2205119), (2658652, 2202224))), ((304, 305), ((2653349, 2203055), (2658652, 2202224))), ((6, 306), ((2740500, 2187000), (2663339, 2201527))), ((305, 306), ((2658652, 2202224), (2663339, 2201527))), ((6, 307), ((2740500, 2187000), (2667410, 2200964))), ((305, 307), ((2658652, 2202224), (2667410, 2200964))), ((6, 308), ((2740500, 2187000), (2670865, 2200535))), ((302, 308), ((2640895, 2205119), (2670865, 2200535))), ((305, 308), ((2658652, 2202224), (2670865, 2200535))), ((307, 308), ((2667410, 2200964), (2670865, 2200535))), ((6, 309), ((2740500, 2187000), (2673704, 2200240))), ((308, 309), ((2670865, 2200535), (2673704, 2200240))), ((6, 310), ((2740500, 2187000), (2675927, 2200079))), ((302, 310), ((2640895, 2205119), (2675927, 2200079))), ((308, 310), ((2670865, 2200535), (2675927, 2200079))), ((6, 311), ((2740500, 2187000), (2677534, 2200052))), ((302, 311), ((2640895, 2205119), (2677534, 2200052))), ((6, 312), ((2740500, 2187000), (2678525, 2200159))), ((302, 312), ((2640895, 2205119), (2678525, 2200159))), ((311, 312), ((2677534, 2200052), (2678525, 2200159))), ((6, 313), ((2740500, 2187000), (2678900, 2200400))), ((312, 313), ((2678525, 2200159), (2678900, 2200400))), ((6, 314), ((2740500, 2187000), (2678659, 2200775))), ((312, 314), ((2678525, 2200159), (2678659, 2200775))), ((6, 315), ((2740500, 2187000), (2677802, 2201284))), ((312, 315), ((2678525, 2200159), (2677802, 2201284))), ((314, 315), ((2678659, 2200775), (2677802, 2201284))), ((6, 316), ((2740500, 2187000), (2676329, 2201927))), ((315, 316), ((2677802, 2201284), (2676329, 2201927))), ((6, 317), ((2740500, 2187000), (2674240, 2202704))), ((315, 317), ((2677802, 2201284), (2674240, 2202704))), ((6, 318), ((2740500, 2187000), (2671535, 2203615))), ((312, 318), ((2678525, 2200159), (2671535, 2203615))), ((315, 318), ((2677802, 2201284), (2671535, 2203615))), ((317, 318), ((2674240, 2202704), (2671535, 2203615))), ((6, 319), ((2740500, 2187000), (2668214, 2204660))), ((318, 319), ((2671535, 2203615), (2668214, 2204660))), ((6, 320), ((2740500, 2187000), (2664277, 2205839))), ((312, 320), ((2678525, 2200159), (2664277, 2205839))), ((318, 320), ((2671535, 2203615), (2664277, 2205839))), ((6, 321), ((2740500, 2187000), (2659724, 2207152))), ((312, 321), ((2678525, 2200159), (2659724, 2207152))), ((6, 322), ((2740500, 2187000), (2654555, 2208599))), ((302, 322), ((2640895, 2205119), (2654555, 2208599))), ((312, 322), ((2678525, 2200159), (2654555, 2208599))), ((321, 322), ((2659724, 2207152), (2654555, 2208599))), ((6, 323), ((2740500, 2187000), (2648770, 2210180))), ((322, 323), ((2654555, 2208599), (2648770, 2210180))), ((6, 324), ((2740500, 2187000), (2642369, 2211895))), ((302, 324), ((2640895, 2205119), (2642369, 2211895))), ((322, 324), ((2654555, 2208599), (2642369, 2211895)))], [((6, 325), ((2740500, 2187000), (2793723, 2153151))), ((6, 326), ((2740500, 2187000), (2790210, 2155320))), ((325, 326), ((2793723, 2153151), (2790210, 2155320))), ((6, 327), ((2740500, 2187000), (2787021, 2157267))), ((325, 327), ((2793723, 2153151), (2787021, 2157267))), ((6, 328), ((2740500, 2187000), (2784156, 2158992))), ((325, 328), ((2793723, 2153151), (2784156, 2158992))), ((327, 328), ((2787021, 2157267), (2784156, 2158992))), ((6, 329), ((2740500, 2187000), (2781615, 2160495))), ((328, 329), ((2784156, 2158992), (2781615, 2160495))), ((6, 330), ((2740500, 2187000), (2779398, 2161776))), ((328, 330), ((2784156, 2158992), (2779398, 2161776))), ((6, 331), ((2740500, 2187000), (2777505, 2162835))), ((325, 331), ((2793723, 2153151), (2777505, 2162835))), ((328, 331), ((2784156, 2158992), (2777505, 2162835))), ((330, 331), ((2779398, 2161776), (2777505, 2162835))), ((6, 332), ((2740500, 2187000), (2775936, 2163672))), ((331, 332), ((2777505, 2162835), (2775936, 2163672))), ((6, 333), ((2740500, 2187000), (2774691, 2164287))), ((325, 333), ((2793723, 2153151), (2774691, 2164287))), ((331, 333), ((2777505, 2162835), (2774691, 2164287))), ((6, 334), ((2740500, 2187000), (2773770, 2164680))), ((325, 334), ((2793723, 2153151), (2773770, 2164680))), ((6, 335), ((2740500, 2187000), (2773173, 2164851))), ((325, 335), ((2793723, 2153151), (2773173, 2164851))), ((334, 335), ((2773770, 2164680), (2773173, 2164851))), ((6, 336), ((2740500, 2187000), (2772900, 2164800))), ((335, 336), ((2773173, 2164851), (2772900, 2164800))), ((6, 337), ((2740500, 2187000), (2772951, 2164527))), ((335, 337), ((2773173, 2164851), (2772951, 2164527))), ((6, 338), ((2740500, 2187000), (2773326, 2164032))), ((335, 338), ((2773173, 2164851), (2773326, 2164032))), ((337, 338), ((2772951, 2164527), (2773326, 2164032))), ((6, 339), ((2740500, 2187000), (2774025, 2163315))), ((338, 339), ((2773326, 2164032), (2774025, 2163315))), ((6, 340), ((2740500, 2187000), (2775048, 2162376))), ((338, 340), ((2773326, 2164032), (2775048, 2162376))), ((6, 341), ((2740500, 2187000), (2776395, 2161215))), ((335, 341), ((2773173, 2164851), (2776395, 2161215))), ((338, 341), ((2773326, 2164032), (2776395, 2161215))), ((340, 341), ((2775048, 2162376), (2776395, 2161215))), ((6, 342), ((2740500, 2187000), (2778066, 2159832))), ((341, 342), ((2776395, 2161215), (2778066, 2159832))), ((6, 343), ((2740500, 2187000), (2780061, 2158227))), ((335, 343), ((2773173, 2164851), (2780061, 2158227))), ((341, 343), ((2776395, 2161215), (2780061, 2158227))), ((6, 344), ((2740500, 2187000), (2782380, 2156400))), ((335, 344), ((2773173, 2164851), (2782380, 2156400))), ((6, 345), ((2740500, 2187000), (2785023, 2154351))), ((325, 345), ((2793723, 2153151), (2785023, 2154351))), ((335, 345), ((2773173, 2164851), (2785023, 2154351))), ((344, 345), ((2782380, 2156400), (2785023, 2154351))), ((6, 346), ((2740500, 2187000), (2787990, 2152080))), ((345, 346), ((2785023, 2154351), (2787990, 2152080))), ((6, 347), ((2740500, 2187000), (2791281, 2149587))), ((325, 347), ((2793723, 2153151), (2791281, 2149587))), ((345, 347), ((2785023, 2154351), (2791281, 2149587)))], [((7, 348), ((2898625, 2715750), (2852390, 2714487))), ((7, 349), ((2898625, 2715750), (2855415, 2714610))), ((348, 349), ((2852390, 2714487), (2855415, 2714610))), ((7, 350), ((2898625, 2715750), (2858152, 2714735))), ((348, 350), ((2852390, 2714487), (2858152, 2714735))), ((7, 351), ((2898625, 2715750), (2860601, 2714862))), ((348, 351), ((2852390, 2714487), (2860601, 2714862))), ((350, 351), ((2858152, 2714735), (2860601, 2714862))), ((7, 352), ((2898625, 2715750), (2862762, 2714991))), ((351, 352), ((2860601, 2714862), (2862762, 2714991))), ((7, 353), ((2898625, 2715750), (2864635, 2715122))), ((351, 353), ((2860601, 2714862), (2864635, 2715122))), ((7, 354), ((2898625, 2715750), (2866220, 2715255))), ((348, 354), ((2852390, 2714487), (2866220, 2715255))), ((351, 354), ((2860601, 2714862), (2866220, 2715255))), ((353, 354), ((2864635, 2715122), (2866220, 2715255))), ((7, 355), ((2898625, 2715750), (2867517, 2715390))), ((354, 355), ((2866220, 2715255), (2867517, 2715390))), ((7, 356), ((2898625, 2715750), (2868526, 2715527))), ((348, 356), ((2852390, 2714487), (2868526, 2715527))), ((354, 356), ((2866220, 2715255), (2868526, 2715527))), ((7, 357), ((2898625, 2715750), (2869247, 2715666))), ((348, 357), ((2852390, 2714487), (2869247, 2715666))), ((7, 358), ((2898625, 2715750), (2869680, 2715807))), ((348, 358), ((2852390, 2714487), (2869680, 2715807))), ((357, 358), ((2869247, 2715666), (2869680, 2715807))), ((7, 359), ((2898625, 2715750), (2869825, 2715950))), ((358, 359), ((2869680, 2715807), (2869825, 2715950))), ((7, 360), ((2898625, 2715750), (2869682, 2716095))), ((358, 360), ((2869680, 2715807), (2869682, 2716095))), ((7, 361), ((2898625, 2715750), (2869251, 2716242))), ((358, 361), ((2869680, 2715807), (2869251, 2716242))), ((360, 361), ((2869682, 2716095), (2869251, 2716242))), ((7, 362), ((2898625, 2715750), (2868532, 2716391))), ((361, 362), ((2869251, 2716242), (2868532, 2716391))), ((7, 363), ((2898625, 2715750), (2867525, 2716542))), ((361, 363), ((2869251, 2716242), (2867525, 2716542))), ((7, 364), ((2898625, 2715750), (2866230, 2716695))), ((358, 364), ((2869680, 2715807), (2866230, 2716695))), ((361, 364), ((2869251, 2716242), (2866230, 2716695))), ((363, 364), ((2867525, 2716542), (2866230, 2716695))), ((7, 365), ((2898625, 2715750), (2864647, 2716850))), ((364, 365), ((2866230, 2716695), (2864647, 2716850))), ((7, 366), ((2898625, 2715750), (2862776, 2717007))), ((358, 366), ((2869680, 2715807), (2862776, 2717007))), ((364, 366), ((2866230, 2716695), (2862776, 2717007))), ((7, 367), ((2898625, 2715750), (2860617, 2717166))), ((358, 367), ((2869680, 2715807), (2860617, 2717166))), ((7, 368), ((2898625, 2715750), (2858170, 2717327))), ((348, 368), ((2852390, 2714487), (2858170, 2717327))), ((358, 368), ((2869680, 2715807), (2858170, 2717327))), ((367, 368), ((2860617, 2717166), (2858170, 2717327))), ((7, 369), ((2898625, 2715750), (2855435, 2717490))), ((368, 369), ((2858170, 2717327), (2855435, 2717490))), ((7, 370), ((2898625, 2715750), (2852412, 2717655))), ((348, 370), ((2852390, 2714487), (2852412, 2717655))), ((368, 370), ((2858170, 2717327), (2852412, 2717655)))], [((7, 371), ((2898625, 2715750), (2921996, 2737119))), ((7, 372), ((2898625, 2715750), (2920485, 2735700))), ((371, 372), ((2921996, 2737119), (2920485, 2735700))), ((7, 373), ((2898625, 2715750), (2919124, 2734409))), ((371, 373), ((2921996, 2737119), (2919124, 2734409))), ((7, 374), ((2898625, 2715750), (2917913, 2733246))), ((371, 374), ((2921996, 2737119), (2917913, 2733246))), ((373, 374), ((2919124, 2734409), (2917913, 2733246))), ((7, 375), ((2898625, 2715750), (2916852, 2732211))), ((374, 375), ((2917913, 2733246), (2916852, 2732211))), ((7, 376), ((2898625, 2715750), (2915941, 2731304))), ((374, 376), ((2917913, 2733246), (2915941, 2731304))), ((7, 377), ((2898625, 2715750), (2915180, 2730525))), ((371, 377), ((2921996, 2737119), (2915180, 2730525))), ((374, 377), ((2917913, 2733246), (2915180, 2730525))), ((376, 377), ((2915941, 2731304), (2915180, 2730525))), ((7, 378), ((2898625, 2715750), (2914569, 2729874))), ((377, 378), ((2915180, 2730525), (2914569, 2729874))), ((7, 379), ((2898625, 2715750), (2914108, 2729351))), ((371, 379), ((2921996, 2737119), (2914108, 2729351))), ((377, 379), ((2915180, 2730525), (2914108, 2729351))), ((7, 380), ((2898625, 2715750), (2913797, 2728956))), ((371, 380), ((2921996, 2737119), (2913797, 2728956))), ((7, 381), ((2898625, 2715750), (2913636, 2728689))), ((371, 381), ((2921996, 2737119), (2913636, 2728689))), ((380, 381), ((2913797, 2728956), (2913636, 2728689))), ((7, 382), ((2898625, 2715750), (2913625, 2728550))), ((381, 382), ((2913636, 2728689), (2913625, 2728550))), ((7, 383), ((2898625, 2715750), (2913764, 2728539))), ((381, 383), ((2913636, 2728689), (2913764, 2728539))), ((7, 384), ((2898625, 2715750), (2914053, 2728656))), ((381, 384), ((2913636, 2728689), (2914053, 2728656))), ((383, 384), ((2913764, 2728539), (2914053, 2728656))), ((7, 385), ((2898625, 2715750), (2914492, 2728901))), ((384, 385), ((2914053, 2728656), (2914492, 2728901))), ((7, 386), ((2898625, 2715750), (2915081, 2729274))), ((384, 386), ((2914053, 2728656), (2915081, 2729274))), ((7, 387), ((2898625, 2715750), (2915820, 2729775))), ((381, 387), ((2913636, 2728689), (2915820, 2729775))), ((384, 387), ((2914053, 2728656), (2915820, 2729775))), ((386, 387), ((2915081, 2729274), (2915820, 2729775))), ((7, 388), ((2898625, 2715750), (2916709, 2730404))), ((387, 388), ((2915820, 2729775), (2916709, 2730404))), ((7, 389), ((2898625, 2715750), (2917748, 2731161))), ((381, 389), ((2913636, 2728689), (2917748, 2731161))), ((387, 389), ((2915820, 2729775), (2917748, 2731161))), ((7, 390), ((2898625, 2715750), (2918937, 2732046))), ((381, 390), ((2913636, 2728689), (2918937, 2732046))), ((7, 391), ((2898625, 2715750), (2920276, 2733059))), ((371, 391), ((2921996, 2737119), (2920276, 2733059))), ((381, 391), ((2913636, 2728689), (2920276, 2733059))), ((390, 391), ((2918937, 2732046), (2920276, 2733059))), ((7, 392), ((2898625, 2715750), (2921765, 2734200))), ((391, 392), ((2920276, 2733059), (2921765, 2734200))), ((7, 393), ((2898625, 2715750), (2923404, 2735469))), ((371, 393), ((2921996, 2737119), (2923404, 2735469))), ((391, 393), ((2920276, 2733059), (2923404, 2735469)))]]

def VLs : List (List (ℕ × (ℤ × ℤ))) := [[(0, (0, 0)), (1, (5184000, 0)), (2, (2592000, 5184000)), (3, (2376000, 1296000)), (4, (3168000, 2592000)), (5, (2778000, 3132000)), (6, (2740500, 2187000)), (7, (2898625, 2715750)), (8, (2586600, 32400)), (9, (1323000, 2559600)), (10, (3870000, 2592000)), (11, (1287900, 631800)), (12, (3685500, 631800)), (13, (2421900, 3159000)), (14, (4136400, 1393200)), (15, (2937600, 3790800)), (16, (2832300, 1895400)), (17, (2677275, 4086450)), (18, (2577375, 2288250)), (19, (2963475, 2920050)), (20, (2573493, 1762762)), (21, (2939793, 2362162)), (22, (2749668, 2625412)), (23, (3026929, 2665828)), (24, (2846554, 2915578)), (25, (2818522, 2468390))], [(26, (193807, 215215)), (27, (181310, 200960)), (28, (170065, 188003)), (29, (160072, 176344)), (30, (151331, 165983)), (31, (143842, 156920)), (32, (137605, 149155)), (33, (132620, 142688)), (34, (128887, 137519)), (35, (126406, 133648)), (36, (125177, 131075)), (37, (125200, 129800)), (38, (126475, 129823)), (39, (129002, 131144)), (40, (132781, 133763)), (41, (137812, 137680)), (42, (144095, 142895)), (43, (151630, 149408)), (44, (160417, 157219)), (45, (170456, 166328)), (46, (181747, 176735)), (47, (194290, 188440)), (48, (208085, 201443))], [(49, (278101, 81197)), (50, (259970, 75640)), (51, (243587, 70529)), (52, (228952, 65864)), (53, (216065, 61645)), (54, (204926, 57872)), (55, (195535, 54545)), (56, (187892, 51664)), (57, (181997, 49229)), (58, (177850, 47240)), (59, (175451, 45697)), (60, (174800, 44600)), (61, (175897, 43949)), (62, (178742, 43744)), (63, (183335, 43985)), (64, (189676, 44672)), (65, (197765, 45805)), (66, (207602, 47384)), (67, (219187, 49409)), (68, (232520, 51880)), (69, (247601, 54797)), (70, (264430, 58160)), (71, (283007, 61969))], [(72, (4917902, 196884)), (73, (4935490, 184230)), (74, (4951464, 172858)), (75, (4965824, 162768)), (76, (4978570, 153960)), (77, (4989702, 146434)), (78, (4999220, 140190)), (79, (5007124, 135228)), (80, (5013414, 131548)), (81, (5018090, 129150)), (82, (5021152, 128034)), (83, (5022600, 128200)), (84, (5022434, 129648)), (85, (5020654, 132378)), (86, (5017260, 136390)), (87, (5012252, 141684)), (88, (5005630, 148260)), (89, (4997394, 156118)), (90, (4987544, 165258)), (91, (4976080, 175680)), (92, (4963002, 187384)), (93, (4948310, 200370)), (94, (4932004, 214638))], [(95, (4858322, 59864)), (96, (4879690, 56230)), (97, (4899044, 53038)), (98, (4916384, 50288)), (99, (4931710, 47980)), (100, (4945022, 46114)), (101, (4956320, 44690)), (102, (4965604, 43708)), (103, (4972874, 43168)), (104, (4978130, 43070)), (105, (4981372, 43414)), (106, (4982600, 44200)), (107, (4981814, 45428)), (108, (4979014, 47098)), (109, (4974200, 49210)), (110, (4967372, 51764)), (111, (4958530, 54760)), (112, (4947674, 58198)), (113, (4934804, 62078)), (114, (4919920, 66400)), (115, (4903022, 71164)), (116, (4884110, 76370)), (117, (4863184, 82018))], [(118, (2498912, 4777482)), (119, (2504650, 4804170)), (120, (2509722, 4828348)), (121, (2514128, 4850016)), (122, (2517868, 4869174)), (123, (2520942, 4885822)), (124, (2523350, 4899960)), (125, (2525092, 4911588)), (126, (2526168, 4920706)), (127, (2526578, 4927314)), (128, (2526322, 4931412)), (129, (2525400, 4933000)), (130, (2523812, 4932078)), (131, (2521558, 4928646)), (132, (2518638, 4922704)), (133, (2515052, 4914252)), (134, (2510800, 4903290)), (135, (2505882, 4889818)), (136, (2500298, 4873836)), (137, (2494048, 4855344)), (138, (2487132, 4834342)), (139, (2479550, 4810830)), (140, (2471302, 4784808))], [(141, (2696190, 4919542)), (142, (2689140, 4936760)), (143, (2682682, 4952310)), (144, (2676816, 4966192)), (145, (2671542, 4978406)), (146, (2666860, 4988952)), (147, (2662770, 4997830)), (148, (2659272, 5005040)), (149, (2656366, 5010582)), (150, (2654052, 5014456)), (151, (2652330, 5016662)), (152, (2651200, 5017200)), (153, (2650662, 5016070)), (154, (2650716, 5013272)), (155, (2651362, 5008806)), (156, (2652600, 5002672)), (157, (2654430, 4994870)), (158, (2656852, 4985400)), (159, (2659866, 4974262)), (160, (2663472, 4961456)), (161, (2667670, 4946982)), (162, (2672460, 4930840)), (163, (2677842, 4913030))], [(164, (2395552, 1006788)), (165, (2394020, 1025700)), (166, (2392548, 1042808)), (167, (2391136, 1058112)), (168, (2389784, 1071612)), (169, (2388492, 1083308)), (170, (2387260, 1093200)), (171, (2386088, 1101288)), (172, (2384976, 1107572)), (173, (2383924, 1112052)), (174, (2382932, 1114728)), (175, (2382000, 1115600)), (176, (2381128, 1114668)), (177, (2380316, 1111932)), (178, (2379564, 1107392)), (179, (2378872, 1101048)), (180, (2378240, 1092900)), (181, (2377668, 1082948)), (182, (2377156, 1071192)), (183, (2376704, 1057632)), (184, (2376312, 1042268)), (185, (2375980, 1025100)), (186, (2375708, 1006128))], [(187, (2125775, 1442329)), (188, (2142280, 1432970)), (189, (2157259, 1424575)), (190, (2170712, 1417144)), (191, (2182639, 1410677)), (192, (2193040, 1405174)), (193, (2201915, 1400635)), (194, (2209264, 1397060)), (195, (2215087, 1394449)), (196, (2219384, 1392802)), (197, (2222155, 1392119)), (198, (2223400, 1392400)), (199, (2223119, 1393645)), (200, (2221312, 1395854)), (201, (2217979, 1399027)), (202, (2213120, 1403164)), (203, (2206735, 1408265)), (204, (2198824, 1414330)), (205, (2189387, 1421359)), (206, (2178424, 1429352)), (207, (2165935, 1438309)), (208, (2151920, 1448230)), (209, (2136379, 1459115))], [(210, (3420974, 2721828)), (211, (3404530, 2713110)), (212, (3389688, 2705146)), (213, (3376448, 2697936)), (214, (3364810, 2691480)), (215, (3354774, 2685778)), (216, (3346340, 2680830)), (217, (3339508, 2676636)), (218, (3334278, 2673196)), (219, (3330650, 2670510)), (220, (3328624, 2668578)), (221, (3328200, 2667400)), (222, (3329378, 2666976)), (223, (3332158, 2667306)), (224, (3336540, 2668390)), (225, (3342524, 2670228)), (226, (3350110, 2672820)), (227, (3359298, 2676166)), (228, (3370088, 2680266)), (229, (3382480, 2685120)), (230, (3396474, 2690728)), (231, (3412070, 2697090)), (232, (3429268, 2704206))], [(233, (3182543, 2430203)), (234, (3181450, 2440780)), (235, (3180413, 2450347)), (236, (3179432, 2458904)), (237, (3178507, 2466451)), (238, (3177638, 2472988)), (239, (3176825, 2478515)), (240, (3176068, 2483032)), (241, (3175367, 2486539)), (242, (3174722, 2489036)), (243, (3174133, 2490523)), (244, (3173600, 2491000)), (245, (3173123, 2490467)), (246, (3172702, 2488924)), (247, (3172337, 2486371)), (248, (3172028, 2482808)), (249, (3171775, 2478235)), (250, (3171578, 2472652)), (251, (3171437, 2466059)), (252, (3171352, 2458456)), (253, (3171323, 2449843)), (254, (3171350, 2440220)), (255, (3171433, 2429587))], [(256, (2576946, 3137644)), (257, (2590110, 3137450)), (258, (2602024, 3137334)), (259, (2612688, 3137296)), (260, (2622102, 3137336)), (261, (2630266, 3137454)), (262, (2637180, 3137650)), (263, (2642844, 3137924)), (264, (2647258, 3138276)), (265, (2650422, 3138706)), (266, (2652336, 3139214)), (267, (2653000, 3139800)), (268, (2652414, 3140464)), (269, (2650578, 3141206)), (270, (2647492, 3142026)), (271, (2643156, 3142924)), (272, (2637570, 3143900)), (273, (2630734, 3144954)), (274, (2622648, 3146086)), (275, (2613312, 3147296)), (276, (2602726, 3148584)), (277, (2590890, 3149950)), (278, (2577804, 3151394))], [(279, (2843910, 3159326)), (280, (2839620, 3157480)), (281, (2835746, 3155790)), (282, (2832288, 3154256)), (283, (2829246, 3152878)), (284, (2826620, 3151656)), (285, (2824410, 3150590)), (286, (2822616, 3149680)), (287, (2821238, 3148926)), (288, (2820276, 3148328)), (289, (2819730, 3147886)), (290, (2819600, 3147600)), (291, (2819886, 3147470)), (292, (2820588, 3147496)), (293, (2821706, 3147678)), (294, (2823240, 3148016)), (295, (2825190, 3148510)), (296, (2827556, 3149160)), (297, (2830338, 3149966)), (298, (2833536, 3150928)), (299, (2837150, 3152046)), (300, (2841180, 3153320)), (301, (2845626, 3154750))], [(302, (2640895, 2205119)), (303, (2647430, 2204020)), (304, (2653349, 2203055)), (305, (2658652, 2202224)), (306, (2663339, 2201527)), (307, (2667410, 2200964)), (308, (2670865, 2200535)), (309, (2673704, 2200240)), (310, (2675927, 2200079)), (311, (2677534, 2200052)), (312, (2678525, 2200159)), (313, (2678900, 2200400)), (314, (2678659, 2200775)), (315, (2677802, 2201284)), (316, (2676329, 2201927)), (317, (2674240, 2202704)), (318, (2671535, 2203615)), (319, (2668214, 2204660)), (320, (2664277, 2205839)), (321, (2659724, 2207152)), (322, (2654555, 2208599)), (323, (2648770, 2210180)), (324, (2642369, 2211895))], [(325, (2793723, 2153151)), (326, (2790210, 2155320)), (327, (2787021, 2157267)), (328, (2784156, 2158992)), (329, (2781615, 2160495)), (330, (2779398, 2161776)), (331, (2777505, 2162835)), (332, (2775936, 2163672)), (333, (2774691, 2164287)), (334, (2773770, 2164680)), (335, (2773173, 2164851)), (336, (2772900, 2164800)), (337, (2772951, 2164527)), (338, (2773326, 2164032)), (339, (2774025, 2163315)), (340, (2775048, 2162376)), (341, (2776395, 2161215)), (342, (2778066, 2159832)), (343, (2780061, 2158227)), (344, (2782380, 2156400)), (345, (2785023, 2154351)), (346, (2787990, 2152080)), (347, (2791281, 2149587))], [(348, (2852390, 2714487)), (349, (2855415, 2714610)), (350, (2858152, 2714735)), (351, (2860601, 2714862)), (352, (2862762, 2714991)), (353, (2864635, 2715122)), (354, (2866220, 2715255)), (355, (2867517, 2715390)), (356, (2868526, 2715527)), (357, (2869247, 2715666)), (358, (2869680, 2715807)), (359, (2869825, 2715950)), (360, (2869682, 2716095)), (361, (2869251, 2716242)), (362, (2868532, 2716391)), (363, (2867525, 2716542)), (364, (2866230, 2716695)), (365, (2864647, 2716850)), (366, (2862776, 2717007)), (367, (2860617, 2717166)), (368, (2858170, 2717327)), (369, (2855435, 2717490)), (370, (2852412, 2717655))], [(371, (2921996, 2737119)), (372, (2920485, 2735700)), (373, (2919124, 2734409)), (374, (2917913, 2733246)), (375, (2916852, 2732211)), (376, (2915941, 2731304)), (377, (2915180, 2730525)), (378, (2914569, 2729874)), (379, (2914108, 2729351)), (380, (2913797, 2728956)), (381, (2913636, 2728689)), (382, (2913625, 2728550)), (383, (2913764, 2728539)), (384, (2914053, 2728656)), (385, (2914492, 2728901)), (386, (2915081, 2729274)), (387, (2915820, 2729775)), (388, (2916709, 2730404)), (389, (2917748, 2731161)), (390, (2918937, 2732046)), (391, (2920276, 2733059)), (392, (2921765, 2734200)), (393, (2923404, 2735469))]]

def EL (g : ℕ) : List ((ℕ × ℕ) × ((ℤ × ℤ) × (ℤ × ℤ))) := ELs.getD g []

def VL (g : ℕ) : List (ℕ × (ℤ × ℤ)) := VLs.getD g []

def litOK (g : ℕ) : Bool :=
  decide ((EG g).map (fun e => (e, (pxy e.1, pxy e.2))) = EL g) &&
  decide ((Vg g).map (fun v => (v, pxy v)) = VL g)

theorem litAll : allBelow 17 litOK = true := by decide +kernel

theorem lit_facts {g : ℕ} (hg : g < 17) :
    (EG g).map (fun e => (e, (pxy e.1, pxy e.2))) = EL g ∧
      (Vg g).map (fun v => (v, pxy v)) = VL g := by
  have h := allBelow_spec litAll hg
  simp only [litOK, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h

theorem mem_EL {g : ℕ} (hg : g < 17) {e : ℕ × ℕ} (he : e ∈ EG g) :
    (e, (pxy e.1, pxy e.2)) ∈ EL g := by
  rw [← (lit_facts hg).1]
  exact List.mem_map_of_mem he

theorem mem_VL {g : ℕ} (hg : g < 17) {v : ℕ} (hv : v ∈ Vg g) : (v, pxy v) ∈ VL g := by
  rw [← (lit_facts hg).2]
  exact List.mem_map_of_mem hv

def segZ (s s' : (ℤ × ℤ) × (ℤ × ℤ)) : Bool := sepBy s.1 s.2 s'.1 s'.2 || sepBy s'.1 s'.2 s.1 s.2

theorem segZ_sound {s s' : (ℤ × ℤ) × (ℤ × ℤ)} (h : segZ s s' = true) : segP s.1 s.2 s'.1 s'.2 := by
  simp only [segZ, sepBy, Bool.or_eq_true] at h
  rcases h with h | h
  · exact Or.inl (sameSide_spec h)
  · exact Or.inr (sameSide_spec h)

/-- `R` holds between every element and each later one. -/
def pw {α : Type} (R : α → α → Bool) : List α → Bool
  | [] => true
  | x :: L => L.all (R x) && pw R L

theorem pw_sound {α : Type} {R : α → α → Bool} {L : List α} (h : pw R L = true) :
    L.Pairwise (fun a b => R a b = true) := by
  induction L with
  | nil => exact List.Pairwise.nil
  | cons x L ih =>
    simp only [pw, Bool.and_eq_true, List.all_eq_true] at h
    exact List.Pairwise.cons h.1 (ih h.2)

theorem pw_mem {α : Type} {R : α → α → Prop} {L : List α} (h : L.Pairwise R) {a b : α}
    (ha : a ∈ L) (hb : b ∈ L) (hab : a ≠ b) : R a b ∨ R b a := by
  induction h with
  | nil => simp at ha
  | @cons x l hx _ ih =>
    rcases List.mem_cons.1 ha with rfl | ha' <;> rcases List.mem_cons.1 hb with rfl | hb'
    · exact absurd rfl hab
    · exact Or.inl (hx _ hb')
    · exact Or.inr (hx _ ha')
    · exact ih ha' hb'

def groupOK (g : ℕ) : Bool :=
  pw (fun x y => segZ x.2 y.2) (EL g) && pw (fun x y => decide (x.2 ≠ y.2)) (VL g) &&
  (VL g).all (fun x => (EL g).all (fun y =>
    decide (x.1 = y.1.1) || decide (x.1 = y.1.2) || decide (o y.2.1 y.2.2 x.2 ≠ 0)))

/-- The backbone group is checked directly. -/
theorem group0 : groupOK 0 = true := by decide +kernel

/-! ### Branch groups: one base gadget and its 16 affine copies

Branch `k` is the image of one base gadget under the affine map `aff k`, whose linear part has
determinant `det k > 0`. Orientations scale by `det k` (`o_aff`), so the within-group tests are
evaluated once, on the base gadget, and transferred to every copy. -/

/-- The affine map `p ↦ r + p.1 U + p.2 W`. -/
def affG (r U W p : ℤ × ℤ) : ℤ × ℤ := (r.1 + p.1 * U.1 + p.2 * W.1, r.2 + p.1 * U.2 + p.2 * W.2)

theorem o_affG (r U W p q s : ℤ × ℤ) :
    o (affG r U W p) (affG r U W q) (affG r U W s) = (U.1 * W.2 - U.2 * W.1) * o p q s := by
  simp only [o, affG]
  ring

theorem affG_inj {r U W p q : ℤ × ℤ} (hd : U.1 * W.2 - U.2 * W.1 ≠ 0)
    (h : affG r U W p = affG r U W q) : p = q := by
  simp only [affG, Prod.mk.injEq] at h
  obtain ⟨h1, h2⟩ := h
  have e1 : (p.1 - q.1) * (U.1 * W.2 - U.2 * W.1) = 0 := by linear_combination W.2 * h1 - W.1 * h2
  have e2 : (p.2 - q.2) * (U.1 * W.2 - U.2 * W.1) = 0 := by linear_combination U.1 * h2 - U.2 * h1
  have f1 := sub_eq_zero.1 ((mul_eq_zero.1 e1).resolve_right hd)
  have f2 := sub_eq_zero.1 ((mul_eq_zero.1 e2).resolve_right hd)
  exact Prod.ext f1 f2

/-- The affine map of branch `k`: root `v_{k/2}`, vectors `U_k`, `W_k`. -/
def aff (k : ℕ) (p : ℤ × ℤ) : ℤ × ℤ :=
  affG (tab0.getD (k / 2) (0, 0)) (tabU.getD k (0, 0)) (tabW.getD k (0, 0)) p

def det (k : ℕ) : ℤ :=
  (tabU.getD k (0, 0)).1 * (tabW.getD k (0, 0)).2 - (tabU.getD k (0, 0)).2 * (tabW.getD k (0, 0)).1

theorem o_aff (k : ℕ) (p q s : ℤ × ℤ) : o (aff k p) (aff k q) (aff k s) = det k * o p q s :=
  o_affG _ _ _ _ _ _

theorem aff_inj {k : ℕ} (hd : det k ≠ 0) {p q : ℤ × ℤ} (h : aff k p = aff k q) : p = q := by
  unfold aff at h
  unfold det at hd
  exact affG_inj hd h

theorem segP_aff {k : ℕ} (hd : 0 < det k) {p q r s : ℤ × ℤ} (h : segP p q r s) :
    segP (aff k p) (aff k q) (aff k r) (aff k s) := by
  unfold segP sepP at h ⊢
  rw [o_aff, o_aff, o_aff, o_aff]
  rcases h with h | h
  · exact Or.inl (sideP_mul hd h)
  · exact Or.inr (sideP_mul hd h)

/-- Base gadget coordinates: local vertex `j < 23` at `(j - 11, (j - 11)² + 200)`; the root,
local index `23`, at `(0, 0)`. -/
def qb (j : ℕ) : ℤ × ℤ :=
  if j = 23 then (0, 0) else ((j : ℤ) - 11, ((j : ℤ) - 11) * ((j : ℤ) - 11) + 200)

/-- Local index of a vertex of branch `k`; the root `v_{k/2}` is `23`. -/
def lc (k v : ℕ) : ℕ := if v = k / 2 then 23 else (v - 26) % 23

def lcp (k : ℕ) (e : ℕ × ℕ) : ℕ × ℕ := (lc k e.1, lc k e.2)

def qE (e : ℕ × ℕ) : (ℤ × ℤ) × (ℤ × ℤ) := (qb e.1, qb e.2)

/-- The base gadget's edges in local indices (read off branch `0`). -/
def Eb : List (ℕ × ℕ) := (EG 1).map (lcp 0)

/-- `v` is the root of branch `k` or one of its 23 vertices. -/
def endOK (k v : ℕ) : Bool :=
  decide (v = k / 2) || (decide (26 + 23 * k ≤ v) && decide (v < 26 + 23 * k + 23))

/-- Branch `k` has the base gadget's edges (in local indices), its edges stay in the branch and
its root, and `det k > 0`. -/
def copyOK (k : ℕ) : Bool :=
  decide ((EG (k + 1)).map (lcp k) = Eb) &&
    (EG (k + 1)).all (fun e => endOK k e.1 && endOK k e.2) && decide (0 < det k)

theorem copyAll : allBelow 16 copyOK = true := by decide +kernel

/-- The within-group tests on the base gadget. -/
def baseOK : Bool :=
  pw (fun x y => segZ (qE x) (qE y)) Eb && pw (fun i j => decide (qb i ≠ qb j)) (List.range 23) &&
  (List.range 23).all (fun j => Eb.all (fun e =>
    decide (j = e.1) || decide (j = e.2) || decide (o (qb e.1) (qb e.2) (qb j) ≠ 0)))

theorem baseAll : baseOK = true := by decide +kernel

theorem copy_facts {k : ℕ} (hk : k < 16) :
    ((EG (k + 1)).map (lcp k) = Eb ∧ ∀ e ∈ EG (k + 1), endOK k e.1 = true ∧ endOK k e.2 = true) ∧
      0 < det k := by
  have h := allBelow_spec copyAll hk
  simp only [copyOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  exact h

theorem base_facts :
    (pw (fun x y => segZ (qE x) (qE y)) Eb = true ∧
        pw (fun i j => decide (qb i ≠ qb j)) (List.range 23) = true) ∧
      (List.range 23).all (fun j => Eb.all (fun e =>
        decide (j = e.1) || decide (j = e.2) || decide (o (qb e.1) (qb e.2) (qb j) ≠ 0))) = true := by
  have h := baseAll
  simp only [baseOK, Bool.and_eq_true] at h
  exact h

theorem pxy_lc {k v : ℕ} (hk : k < 16) (h : endOK k v = true) : pxy v = aff k (qb (lc k v)) := by
  simp only [endOK, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with h | ⟨h1, h2⟩
  · subst h
    have h26 : k / 2 < 26 := by omega
    have hl : lc k (k / 2) = 23 := if_pos rfl
    have hq : qb 23 = (0, 0) := if_pos rfl
    rw [hl, hq, pxy, if_pos h26]
    simp only [aff, affG, zero_mul, add_zero]
  · have hv : ¬ v < 26 := by omega
    have hd : (v - 26) / 23 = k := by omega
    have hl : lc k v = (v - 26) % 23 := if_neg (by omega)
    have hr : (v - 26) % 23 ≠ 23 := by omega
    rw [hl, qb, if_neg hr, pxy, if_neg hv, hd]
    simp only [aff, affG]

theorem mem_Vg_succ {k v : ℕ} (h : v ∈ Vg (k + 1)) : 26 + 23 * k ≤ v ∧ v < 26 + 23 * k + 23 := by
  simp only [Vg, Nat.add_one_ne_zero, if_false, List.mem_map, List.mem_range] at h
  obtain ⟨j, hj, rfl⟩ := h
  omega

theorem endOK_of_Vg {k v : ℕ} (h : v ∈ Vg (k + 1)) : endOK k v = true := by
  have := mem_Vg_succ h
  simp only [endOK, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  exact Or.inr this

theorem lc_lt {k v : ℕ} (h : 26 + 23 * k ≤ v) : lc k v < 23 := by
  unfold lc
  rw [if_neg (by omega)]
  omega

theorem lc_inj {k a b : ℕ} (ha : endOK k a = true) (hb : endOK k b = true) (h : lc k a = lc k b) :
    a = b := by
  simp only [endOK, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at ha hb
  unfold lc at h
  split at h <;> split at h <;> omega

def inTZ (k : ℕ) (x : ℤ × ℤ) : Bool :=
  decide (0 < o (Ta k) (Tb k) x) && decide (0 < o (Tb k) (Tc k) x) && decide (0 < o (Tc k) (Ta k) x)

def clTZ (k : ℕ) (x : ℤ × ℤ) : Bool :=
  decide (0 ≤ o (Ta k) (Tb k) x) && decide (0 ≤ o (Tb k) (Tc k) x) && decide (0 ≤ o (Tc k) (Ta k) x)

def outTZ (k : ℕ) (x : ℤ × ℤ) : Bool :=
  decide (o (Ta k) (Tb k) x ≤ 0) || decide (o (Tb k) (Tc k) x ≤ 0) || decide (o (Tc k) (Ta k) x ≤ 0)

def sideOff (u v p q : ℤ × ℤ) : Bool := decide (o u v p ≤ 0) && decide (o u v q ≤ 0)

def lineSep (p q a b c : ℤ × ℤ) : Bool :=
  (decide (0 ≤ o p q a) && decide (0 ≤ o p q b) && decide (0 ≤ o p q c) &&
    (decide (0 < o p q a) || decide (0 < o p q b) || decide (0 < o p q c))) ||
  (decide (o p q a ≤ 0) && decide (o p q b ≤ 0) && decide (o p q c ≤ 0) &&
    (decide (o p q a < 0) || decide (o p q b < 0) || decide (o p q c < 0)))

def segOffZ (k : ℕ) (s : (ℤ × ℤ) × (ℤ × ℤ)) : Bool :=
  sideOff (Ta k) (Tb k) s.1 s.2 || sideOff (Tb k) (Tc k) s.1 s.2 ||
    sideOff (Tc k) (Ta k) s.1 s.2 || lineSep s.1 s.2 (Ta k) (Tb k) (Tc k)

def sideAll (u v a b c : ℤ × ℤ) : Bool :=
  decide (o u v a ≤ 0) && decide (o u v b ≤ 0) && decide (o u v c ≤ 0)

def triSepZ (k l : ℕ) : Bool :=
  sideAll (Ta k) (Tb k) (Ta l) (Tb l) (Tc l) || sideAll (Tb k) (Tc k) (Ta l) (Tb l) (Tc l) ||
    sideAll (Tc k) (Ta k) (Ta l) (Tb l) (Tc l) || sideAll (Ta l) (Tb l) (Ta k) (Tb k) (Tc k) ||
    sideAll (Tb l) (Tc l) (Ta k) (Tb k) (Tc k) || sideAll (Tc l) (Ta l) (Ta k) (Tb k) (Tc k)

def regionOK (k : ℕ) : Bool :=
  (VL (k + 1)).all (fun x => inTZ k x.2) &&
  (EL (k + 1)).all (fun y => clTZ k y.2.1 && inTZ k y.2.2) &&
  (VL 0).all (fun x => outTZ k x.2) &&
  (EL 0).all (fun y => segOffZ k y.2) &&
  (List.range 16).all (fun l => decide (k = l) || triSepZ k l)

theorem regionAll : allBelow 16 regionOK = true := by decide +kernel

/-! ### From integer tests to the plane -/

noncomputable def castP (p : ℤ × ℤ) : ℝ × ℝ := ((p.1 : ℝ), (p.2 : ℝ))

noncomputable def P (v : ℕ) : ℝ × ℝ := castP (pxy v)

noncomputable def oR (p q r : ℝ × ℝ) : ℝ := (q.1 - p.1) * (r.2 - p.2) - (q.2 - p.2) * (r.1 - p.1)

noncomputable def seg (p q : ℝ × ℝ) (t : ℝ) : ℝ × ℝ := (p.1 + t * (q.1 - p.1), p.2 + t * (q.2 - p.2))

theorem castP_inj {p q : ℤ × ℤ} (h : castP p = castP q) : p = q := by
  simp only [castP, Prod.mk.injEq, Int.cast_inj] at h
  exact Prod.ext h.1 h.2

theorem oR_cast (p q r : ℤ × ℤ) : oR (castP p) (castP q) (castP r) = ((o p q r : ℤ) : ℝ) := by
  simp only [oR, castP, o]
  push_cast
  ring

theorem oR_seg (p q r s : ℝ × ℝ) (t : ℝ) :
    oR p q (seg r s t) = (1 - t) * oR p q r + t * oR p q s := by
  simp only [oR, seg]
  ring

theorem oR_seg_self (p q : ℝ × ℝ) (t : ℝ) : oR p q (seg p q t) = 0 := by
  simp only [oR, seg]
  ring

theorem seg_zero (p q : ℝ × ℝ) : seg p q 0 = p := by
  simp [seg]

theorem seg_one (p q : ℝ × ℝ) : seg p q 1 = q := by
  simp [seg]

theorem seg_cont (p q : ℝ × ℝ) : Continuous (seg p q) := by
  unfold seg
  fun_prop

theorem seg_inj {p q : ℝ × ℝ} (hpq : p ≠ q) : Function.Injective (seg p q) := by
  intro t t' h
  simp only [seg, Prod.mk.injEq] at h
  by_cases h1 : q.1 - p.1 = 0
  · have h2 : q.2 - p.2 ≠ 0 := by
      intro h2
      exact hpq (Prod.ext (by linarith) (by linarith))
    have : (t - t') * (q.2 - p.2) = 0 := by linarith [h.2]
    rcases mul_eq_zero.1 this with h3 | h3
    · linarith
    · exact absurd h3 h2
  · have : (t - t') * (q.1 - p.1) = 0 := by linarith [h.1]
    rcases mul_eq_zero.1 this with h3 | h3
    · linarith
    · exact absurd h3 h1

theorem comb_pos {a b t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : 0 < a ∨ 0 < b) : 0 < (1 - t) * a + t * b := by
  obtain ⟨h0, h1⟩ := ht
  have h1' : 0 < 1 - t := by linarith
  rcases h with h | h
  · have := mul_pos h1' h
    have := mul_nonneg h0.le hb
    linarith
  · have := mul_nonneg h1'.le ha
    have := mul_pos h0 h
    linarith

theorem comb_nonpos {a b t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) (ha : a ≤ 0) (hb : b ≤ 0) :
    (1 - t) * a + t * b ≤ 0 := by
  obtain ⟨h0, h1⟩ := ht
  have h1' : 0 ≤ 1 - t := by linarith
  have := mul_nonpos_iff.2 (Or.inl ⟨h1', ha⟩)
  have := mul_nonpos_iff.2 (Or.inl ⟨h0.le, hb⟩)
  linarith

theorem sepBy_sound {p q r s : ℤ × ℤ} (h : sepP p q r s) {t t' : ℝ}
    (_ht : t ∈ Set.Ioo (0 : ℝ) 1) (ht' : t' ∈ Set.Ioo (0 : ℝ) 1) :
    seg (castP p) (castP q) t ≠ seg (castP r) (castP s) t' := by
  intro heq
  have h1 := oR_seg_self (castP p) (castP q) t
  rw [heq, oR_seg, oR_cast, oR_cast] at h1
  unfold sepP sideP at h
  rcases h with ⟨ha, hb, hab⟩ | ⟨ha, hb, hab⟩
  · have := comb_pos ht' (a := ((o p q r : ℤ) : ℝ)) (b := ((o p q s : ℤ) : ℝ))
      (by exact_mod_cast ha) (by exact_mod_cast hb)
      (by rcases hab with h | h
          · left; exact_mod_cast h
          · right; exact_mod_cast h)
    linarith
  · have := comb_pos ht' (a := -((o p q r : ℤ) : ℝ)) (b := -((o p q s : ℤ) : ℝ))
      (by have : ((o p q r : ℤ) : ℝ) ≤ 0 := by exact_mod_cast ha
          linarith)
      (by have : ((o p q s : ℤ) : ℝ) ≤ 0 := by exact_mod_cast hb
          linarith)
      (by rcases hab with h | h
          · left
            have : ((o p q r : ℤ) : ℝ) < 0 := by exact_mod_cast h
            linarith
          · right
            have : ((o p q s : ℤ) : ℝ) < 0 := by exact_mod_cast h
            linarith)
    linarith

theorem segOK_sound {e f : ℕ × ℕ} (h : segP (pxy e.1) (pxy e.2) (pxy f.1) (pxy f.2)) {t t' : ℝ}
    (ht : t ∈ Set.Ioo (0 : ℝ) 1) (ht' : t' ∈ Set.Ioo (0 : ℝ) 1) :
    seg (P e.1) (P e.2) t ≠ seg (P f.1) (P f.2) t' := by
  rcases h with h | h
  · exact sepBy_sound h ht ht'
  · exact (sepBy_sound h ht' ht).symm

/-- Open interior of a triangle. -/
def inT (a b c x : ℝ × ℝ) : Prop := 0 < oR a b x ∧ 0 < oR b c x ∧ 0 < oR c a x

def inK (k : ℕ) (x : ℝ × ℝ) : Prop := inT (castP (Ta k)) (castP (Tb k)) (castP (Tc k)) x

theorem bary (a b c p q x : ℝ × ℝ) :
    oR a b c * oR p q x = oR b c x * oR p q a + oR c a x * oR p q b + oR a b x * oR p q c := by
  simp only [oR]
  ring

theorem sum3 (a b c x : ℝ × ℝ) : oR b c x + oR c a x + oR a b x = oR a b c := by
  simp only [oR]
  ring

theorem oR_swap (p q x : ℝ × ℝ) : oR q p x = -oR p q x := by
  simp only [oR]
  ring

theorem inT_nonpos {a b c x p q : ℝ × ℝ} (hx : inT a b c x) (h1 : oR p q a ≤ 0)
    (h2 : oR p q b ≤ 0) (h3 : oR p q c ≤ 0) : oR p q x ≤ 0 := by
  obtain ⟨x1, x2, x3⟩ := hx
  have habc : 0 < oR a b c := by linarith [sum3 a b c x]
  have t1 : oR b c x * oR p q a ≤ 0 := mul_nonpos_iff.2 (Or.inl ⟨x2.le, h1⟩)
  have t2 : oR c a x * oR p q b ≤ 0 := mul_nonpos_iff.2 (Or.inl ⟨x3.le, h2⟩)
  have t3 : oR a b x * oR p q c ≤ 0 := mul_nonpos_iff.2 (Or.inl ⟨x1.le, h3⟩)
  have hb := bary a b c p q x
  by_contra hpos
  push Not at hpos
  have := mul_pos habc hpos
  linarith

theorem inT_pos {a b c x p q : ℝ × ℝ} (hx : inT a b c x) (h1 : 0 ≤ oR p q a)
    (h2 : 0 ≤ oR p q b) (h3 : 0 ≤ oR p q c)
    (h : 0 < oR p q a ∨ 0 < oR p q b ∨ 0 < oR p q c) : 0 < oR p q x := by
  obtain ⟨x1, x2, x3⟩ := hx
  have habc : 0 < oR a b c := by linarith [sum3 a b c x]
  have t1 : 0 ≤ oR b c x * oR p q a := mul_nonneg x2.le h1
  have t2 : 0 ≤ oR c a x * oR p q b := mul_nonneg x3.le h2
  have t3 : 0 ≤ oR a b x * oR p q c := mul_nonneg x1.le h3
  have hsum : 0 < oR a b c * oR p q x := by
    rw [bary a b c p q x]
    rcases h with h | h | h
    · have := mul_pos x2 h; linarith
    · have := mul_pos x3 h; linarith
    · have := mul_pos x1 h; linarith
  by_contra hpos
  push Not at hpos
  have := mul_nonpos_iff.2 (Or.inl ⟨habc.le, hpos⟩)
  linarith

theorem inT_neg {a b c x p q : ℝ × ℝ} (hx : inT a b c x) (h1 : oR p q a ≤ 0)
    (h2 : oR p q b ≤ 0) (h3 : oR p q c ≤ 0)
    (h : oR p q a < 0 ∨ oR p q b < 0 ∨ oR p q c < 0) : oR p q x < 0 := by
  obtain ⟨x1, x2, x3⟩ := hx
  have habc : 0 < oR a b c := by linarith [sum3 a b c x]
  have t1 : oR b c x * oR p q a ≤ 0 := mul_nonpos_iff.2 (Or.inl ⟨x2.le, h1⟩)
  have t2 : oR c a x * oR p q b ≤ 0 := mul_nonpos_iff.2 (Or.inl ⟨x3.le, h2⟩)
  have t3 : oR a b x * oR p q c ≤ 0 := mul_nonpos_iff.2 (Or.inl ⟨x1.le, h3⟩)
  have hsum : oR a b c * oR p q x < 0 := by
    rw [bary a b c p q x]
    rcases h with h | h | h
    · have := mul_neg_of_pos_of_neg x2 h; linarith
    · have := mul_neg_of_pos_of_neg x3 h; linarith
    · have := mul_neg_of_pos_of_neg x1 h; linarith
  by_contra hpos
  push Not at hpos
  have := mul_nonneg habc.le hpos
  linarith

theorem inTZ_sound {k : ℕ} {x : ℤ × ℤ} (h : inTZ k x = true) : inK k (castP x) := by
  simp only [inTZ, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  refine ⟨?_, ?_, ?_⟩ <;> rw [oR_cast] <;> exact_mod_cast ‹_›

theorem outTZ_sound {k : ℕ} {x : ℤ × ℤ} (h : outTZ k x = true) : ¬ inK k (castP x) := by
  simp only [outTZ, Bool.or_eq_true, decide_eq_true_eq] at h
  rintro ⟨h1, h2, h3⟩
  rw [oR_cast] at h1 h2 h3
  rcases h with (h | h) | h
  · have : ((o (Ta k) (Tb k) x : ℤ) : ℝ) ≤ 0 := by exact_mod_cast h
    linarith
  · have : ((o (Tb k) (Tc k) x : ℤ) : ℝ) ≤ 0 := by exact_mod_cast h
    linarith
  · have : ((o (Tc k) (Ta k) x : ℤ) : ℝ) ≤ 0 := by exact_mod_cast h
    linarith

theorem seg_in {k : ℕ} {e : ℕ × ℕ} (h : clTZ k (pxy e.1) = true ∧ inTZ k (pxy e.2) = true)
    {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) : inK k (seg (P e.1) (P e.2) t) := by
  obtain ⟨ha, hb⟩ := h
  simp only [clTZ, inTZ, Bool.and_eq_true, decide_eq_true_eq] at ha hb
  obtain ⟨⟨a1, a2⟩, a3⟩ := ha
  obtain ⟨⟨b1, b2⟩, b3⟩ := hb
  refine ⟨?_, ?_, ?_⟩ <;> rw [oR_seg] <;> simp only [P] <;> rw [oR_cast, oR_cast]
  · exact comb_pos ht (by exact_mod_cast a1) (by exact_mod_cast b1.le) (Or.inr (by exact_mod_cast b1))
  · exact comb_pos ht (by exact_mod_cast a2) (by exact_mod_cast b2.le) (Or.inr (by exact_mod_cast b2))
  · exact comb_pos ht (by exact_mod_cast a3) (by exact_mod_cast b3.le) (Or.inr (by exact_mod_cast b3))

theorem segOff_sound {k : ℕ} {e : ℕ × ℕ} (h : segOffZ k (pxy e.1, pxy e.2) = true) {t : ℝ}
    (ht : t ∈ Set.Ioo (0 : ℝ) 1) : ¬ inK k (seg (P e.1) (P e.2) t) := by
  rintro ⟨h1, h2, h3⟩
  rw [oR_seg] at h1 h2 h3
  simp only [P] at h1 h2 h3
  rw [oR_cast, oR_cast] at h1 h2 h3
  simp only [segOffZ, sideOff, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ((⟨a, b⟩ | ⟨a, b⟩) | ⟨a, b⟩) | h
  · have := comb_nonpos ht (a := ((o (Ta k) (Tb k) (pxy e.1) : ℤ) : ℝ))
      (b := ((o (Ta k) (Tb k) (pxy e.2) : ℤ) : ℝ)) (by exact_mod_cast a) (by exact_mod_cast b)
    linarith
  · have := comb_nonpos ht (a := ((o (Tb k) (Tc k) (pxy e.1) : ℤ) : ℝ))
      (b := ((o (Tb k) (Tc k) (pxy e.2) : ℤ) : ℝ)) (by exact_mod_cast a) (by exact_mod_cast b)
    linarith
  · have := comb_nonpos ht (a := ((o (Tc k) (Ta k) (pxy e.1) : ℤ) : ℝ))
      (b := ((o (Tc k) (Ta k) (pxy e.2) : ℤ) : ℝ)) (by exact_mod_cast a) (by exact_mod_cast b)
    linarith
  · -- the segment's own line has the whole triangle on one side
    have hin : inK k (seg (P e.1) (P e.2) t) := by
      refine ⟨?_, ?_, ?_⟩ <;> rw [oR_seg] <;> simp only [P] <;> rw [oR_cast, oR_cast] <;> assumption
    have h0 := oR_seg_self (P e.1) (P e.2) t
    simp only [lineSep, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with ⟨⟨⟨a, b⟩, c⟩, d⟩ | ⟨⟨⟨a, b⟩, c⟩, d⟩
    · have := inT_pos hin (p := P e.1) (q := P e.2)
        (by simp only [P]; rw [oR_cast]; exact_mod_cast a)
        (by simp only [P]; rw [oR_cast]; exact_mod_cast b)
        (by simp only [P]; rw [oR_cast]; exact_mod_cast c)
        (by
          simp only [P]
          rw [oR_cast, oR_cast, oR_cast]
          rcases d with (d | d) | d
          · left; exact_mod_cast d
          · right; left; exact_mod_cast d
          · right; right; exact_mod_cast d)
      linarith
    · have := inT_neg hin (p := P e.1) (q := P e.2)
        (by simp only [P]; rw [oR_cast]; exact_mod_cast a)
        (by simp only [P]; rw [oR_cast]; exact_mod_cast b)
        (by simp only [P]; rw [oR_cast]; exact_mod_cast c)
        (by
          simp only [P]
          rw [oR_cast, oR_cast, oR_cast]
          rcases d with (d | d) | d
          · left; exact_mod_cast d
          · right; left; exact_mod_cast d
          · right; right; exact_mod_cast d)
      linarith

theorem sideAll_sound {u v a b c : ℤ × ℤ} (h : sideAll u v a b c = true) {x : ℝ × ℝ}
    (hx : inT (castP a) (castP b) (castP c) x) : oR (castP u) (castP v) x ≤ 0 := by
  simp only [sideAll, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  exact inT_nonpos hx (by rw [oR_cast]; exact_mod_cast h1) (by rw [oR_cast]; exact_mod_cast h2)
    (by rw [oR_cast]; exact_mod_cast h3)

theorem triSep_sound {k l : ℕ} (h : triSepZ k l = true) (x : ℝ × ℝ) : ¬ (inK k x ∧ inK l x) := by
  rintro ⟨⟨k1, k2, k3⟩, ⟨l1, l2, l3⟩⟩
  simp only [triSepZ, Bool.or_eq_true] at h
  rcases h with ((((h | h) | h) | h) | h) | h
  · have := sideAll_sound h ⟨l1, l2, l3⟩; linarith
  · have := sideAll_sound h ⟨l1, l2, l3⟩; linarith
  · have := sideAll_sound h ⟨l1, l2, l3⟩; linarith
  · have := sideAll_sound h ⟨k1, k2, k3⟩; linarith
  · have := sideAll_sound h ⟨k1, k2, k3⟩; linarith
  · have := sideAll_sound h ⟨k1, k2, k3⟩; linarith

theorem region_facts {k : ℕ} (hk : k < 16) :
    (∀ x ∈ VL (k + 1), inTZ k x.2 = true) ∧
    (∀ y ∈ EL (k + 1), clTZ k y.2.1 = true ∧ inTZ k y.2.2 = true) ∧
    (∀ x ∈ VL 0, outTZ k x.2 = true) ∧
    (∀ y ∈ EL 0, segOffZ k y.2 = true) ∧
    (∀ l < 16, k ≠ l → triSepZ k l = true) := by
  have h := allBelow_spec regionAll hk
  simp only [regionOK, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
  refine ⟨h1, h2, h3, h4, fun l hl hkl => ?_⟩
  have := h5 l (List.mem_range.2 hl)
  simp only [Bool.or_eq_true, decide_eq_true_eq] at this
  exact this.resolve_left hkl

/-- Where a point may lie, for an object of group `g`. -/
def Reg (g : ℕ) (x : ℝ × ℝ) : Prop := (g = 0 → ∀ k < 16, ¬ inK k x) ∧ (∀ k, g = k + 1 → inK k x)

theorem reg_sep {g h : ℕ} {x y : ℝ × ℝ} (hg : g < 17) (hh : h < 17) (hgh : g ≠ h) (hx : Reg g x)
    (hy : Reg h y) : x ≠ y := by
  intro hxy
  subst hxy
  rcases Nat.eq_zero_or_pos g with rfl | hg0
  · obtain ⟨l, rfl⟩ : ∃ l, h = l + 1 := ⟨h - 1, by omega⟩
    exact hx.1 rfl l (by omega) (hy.2 l rfl)
  · obtain ⟨k, rfl⟩ : ∃ k, g = k + 1 := ⟨g - 1, by omega⟩
    rcases Nat.eq_zero_or_pos h with rfl | hh0
    · exact hy.1 rfl k (by omega) (hx.2 k rfl)
    · obtain ⟨l, rfl⟩ : ∃ l, h = l + 1 := ⟨h - 1, by omega⟩
      have := (region_facts (k := k) (by omega)).2.2.2.2 l (by omega) (by omega)
      exact triSep_sound this x ⟨hx.2 k rfl, hy.2 l rfl⟩

theorem reg_pt {v : ℕ} (hv : v < 394) : Reg (grp v) (P v) := by
  constructor
  · intro h0 k hk
    have : v ∈ Vg 0 := h0 ▸ mem_Vg hv
    have hm : (v, pxy v) ∈ VL 0 := mem_VL (g := 0) (by norm_num) this
    have h1 : outTZ k (pxy v) = true := (region_facts hk).2.2.1 (v, pxy v) hm
    exact outTZ_sound (k := k) (x := pxy v) h1
  · intro k hk
    have hk16 : k < 16 := by
      have := grp_lt hv
      omega
    have : v ∈ Vg (k + 1) := hk ▸ mem_Vg hv
    have hm : (v, pxy v) ∈ VL (k + 1) := mem_VL (g := k + 1) (by omega) this
    have h1 : inTZ k (pxy v) = true := (region_facts hk16).1 (v, pxy v) hm
    exact inTZ_sound (k := k) (x := pxy v) h1

theorem reg_seg {g : ℕ} {e : ℕ × ℕ} (hg : g < 17) (he : e ∈ EG g) {t : ℝ}
    (ht : t ∈ Set.Ioo (0 : ℝ) 1) : Reg g (seg (P e.1) (P e.2) t) := by
  constructor
  · intro h0 k hk
    subst h0
    have hm : (e, (pxy e.1, pxy e.2)) ∈ EL 0 := mem_EL (g := 0) (by norm_num) he
    have h1 : segOffZ k (pxy e.1, pxy e.2) = true := (region_facts hk).2.2.2.1 (e, (pxy e.1, pxy e.2)) hm
    exact segOff_sound (k := k) (e := e) h1 ht
  · intro k hk
    subst hk
    have hm : (e, (pxy e.1, pxy e.2)) ∈ EL (k + 1) := mem_EL (g := k + 1) hg he
    have h1 : clTZ k (pxy e.1) = true ∧ inTZ k (pxy e.2) = true :=
      (region_facts (k := k) (by omega)).2.1 (e, (pxy e.1, pxy e.2)) hm
    exact seg_in (k := k) (e := e) h1 ht

theorem group0_all :
    (pw (fun x y => segZ x.2 y.2) (EL 0) = true ∧ pw (fun x y => decide (x.2 ≠ y.2)) (VL 0) = true) ∧
      (VL 0).all (fun x => (EL 0).all (fun y =>
        decide (x.1 = y.1.1) || decide (x.1 = y.1.2) || decide (o y.2.1 y.2.2 x.2 ≠ 0))) = true := by
  have h := group0
  simp only [groupOK, Bool.and_eq_true] at h
  exact h

theorem group_cases {g : ℕ} (hg : g < 17) : g = 0 ∨ ∃ k, k < 16 ∧ g = k + 1 := by
  rcases Nat.eq_zero_or_pos g with h | h
  · exact Or.inl h
  · exact Or.inr ⟨g - 1, by omega, by omega⟩

theorem group_pairs {g : ℕ} (hg : g < 17) {e f : ℕ × ℕ} (he : e ∈ EG g) (hf : f ∈ EG g)
    (hne : e ≠ f) : segP (pxy e.1) (pxy e.2) (pxy f.1) (pxy f.2) := by
  rcases group_cases hg with rfl | ⟨k, hk, rfl⟩
  · have hp := pw_sound group0_all.1.1
    rw [← (lit_facts (g := 0) (by norm_num)).1, List.pairwise_map] at hp
    rcases pw_mem hp he hf hne with h | h
    · exact segZ_sound h
    · exact segP_symm (segZ_sound h)
  · obtain ⟨⟨hmap, hend⟩, hdet⟩ := copy_facts hk
    have hp := pw_sound base_facts.1.1
    rw [← hmap, List.pairwise_map] at hp
    have key : ∀ x ∈ EG (k + 1), ∀ y ∈ EG (k + 1), segZ (qE (lcp k x)) (qE (lcp k y)) = true →
        segP (pxy x.1) (pxy x.2) (pxy y.1) (pxy y.2) := by
      intro x hx y hy h
      have := segP_aff hdet (segZ_sound h)
      rw [pxy_lc hk (hend x hx).1, pxy_lc hk (hend x hx).2, pxy_lc hk (hend y hy).1,
        pxy_lc hk (hend y hy).2]
      exact this
    rcases pw_mem hp he hf hne with h | h
    · exact key e he f hf h
    · exact segP_symm (key f hf e he h)

theorem group_pts {g : ℕ} (hg : g < 17) {v w : ℕ} (hv : v ∈ Vg g) (hw : w ∈ Vg g)
    (hne : v ≠ w) : pxy v ≠ pxy w := by
  rcases group_cases hg with rfl | ⟨k, hk, rfl⟩
  · have hp := pw_sound group0_all.1.2
    rw [← (lit_facts (g := 0) (by norm_num)).2, List.pairwise_map] at hp
    rcases pw_mem hp hv hw hne with h | h
    · simpa using h
    · have h' : pxy w ≠ pxy v := by simpa using h
      exact Ne.symm h'
  · have hdet := (copy_facts hk).2
    have ev := endOK_of_Vg hv
    have ew := endOK_of_Vg hw
    rw [pxy_lc hk ev, pxy_lc hk ew]
    intro h
    have h2 := aff_inj hdet.ne' h
    have hl : lc k v ≠ lc k w := fun h' => hne (lc_inj ev ew h')
    have hp := pw_sound base_facts.1.2
    rcases pw_mem hp (List.mem_range.2 (lc_lt (mem_Vg_succ hv).1))
        (List.mem_range.2 (lc_lt (mem_Vg_succ hw).1)) hl with h3 | h3
    · have h4 : qb (lc k v) ≠ qb (lc k w) := of_decide_eq_true h3
      exact h4 h2
    · have h4 : qb (lc k w) ≠ qb (lc k v) := of_decide_eq_true h3
      exact h4 h2.symm

theorem group_vtx {g : ℕ} (hg : g < 17) {v : ℕ} {e : ℕ × ℕ} (hv : v ∈ Vg g) (he : e ∈ EG g) :
    v = e.1 ∨ v = e.2 ∨ o (pxy e.1) (pxy e.2) (pxy v) ≠ 0 := by
  rcases group_cases hg with rfl | ⟨k, hk, rfl⟩
  · have h := group0_all.2
    simp only [List.all_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
    have := h _ (mem_VL (g := 0) (by norm_num) hv) _ (mem_EL (g := 0) (by norm_num) he)
    rcases this with (h1 | h1) | h1
    · exact Or.inl h1
    · exact Or.inr (Or.inl h1)
    · exact Or.inr (Or.inr h1)
  · obtain ⟨⟨hmap, hend⟩, hdet⟩ := copy_facts hk
    have ev := endOK_of_Vg hv
    have hb := base_facts.2
    simp only [List.all_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hb
    have hm : lcp k e ∈ Eb := by
      rw [← hmap]
      exact List.mem_map_of_mem he
    rcases hb (lc k v) (List.mem_range.2 (lc_lt (mem_Vg_succ hv).1)) (lcp k e) hm with
      (h | h) | h
    · exact Or.inl (lc_inj ev (hend e he).1 h)
    · exact Or.inr (Or.inl (lc_inj ev (hend e he).2 h))
    · right
      right
      rw [pxy_lc hk (hend e he).1, pxy_lc hk (hend e he).2, pxy_lc hk ev, o_aff]
      exact mul_ne_zero hdet.ne' h

theorem P_inj {u v : ℕ} (hu : u < 394) (hv : v < 394) (huv : u ≠ v) : P u ≠ P v := by
  by_cases hg : grp u = grp v
  · intro h
    have hw := mem_Vg hv
    rw [← hg] at hw
    exact group_pts (grp_lt hu) (mem_Vg hu) hw huv (castP_inj h)
  · exact reg_sep (grp_lt hu) (grp_lt hv) hg (reg_pt hu) (reg_pt hv)

theorem planarG : Planar G := by
  refine ⟨fun v => P v.val, ?_, fun e t => seg (P e.val.1.val) (P e.val.2.val) t, ?_, ?_, ?_⟩
  · intro u v h
    by_contra hne
    exact P_inj u.isLt v.isLt (fun h' => hne (Fin.ext h')) h
  · rintro ⟨⟨a, b⟩, hab, -⟩
    have hpq : P a.val ≠ P b.val := P_inj a.isLt b.isLt (Nat.ne_of_lt hab)
    exact ⟨(seg_cont _ _).continuousOn, (seg_inj hpq).injOn, seg_zero _ _, seg_one _ _⟩
  · rintro ⟨⟨a, b⟩, hab, hadj⟩ v ⟨t, ht, heq⟩
    simp only at heq
    have hmem := edge_mem b.isLt hab (nbr_facts a.isLt hadj).2.1
    have hpq : P a.val ≠ P b.val := P_inj a.isLt b.isLt (Nat.ne_of_lt hab)
    by_cases hg : grp v.val = grp b.val
    · have hvg := mem_Vg v.isLt
      rw [hg] at hvg
      rcases group_vtx (grp_lt b.isLt) hvg hmem with h | h | h
      · rw [h] at heq
        have := seg_inj hpq (heq.trans (seg_zero _ _).symm)
        exact absurd this (ne_of_gt ht.1)
      · rw [h] at heq
        have := seg_inj hpq (heq.trans (seg_one _ _).symm)
        exact absurd this (ne_of_lt ht.2)
      · have h0 := oR_seg_self (P a.val) (P b.val) t
        rw [heq] at h0
        simp only [P] at h0
        rw [oR_cast] at h0
        exact h (by exact_mod_cast h0)
    · exact reg_sep (grp_lt b.isLt) (grp_lt v.isLt) (Ne.symm hg) (reg_seg (grp_lt b.isLt) hmem ht)
        (reg_pt v.isLt) heq
  · rintro ⟨⟨a, b⟩, hab, hadj⟩ ⟨⟨c, d⟩, hcd, hadj'⟩ hef
    rw [Set.disjoint_left]
    rintro x ⟨t, ht, rfl⟩ ⟨t', ht', heq⟩
    simp only at heq
    have hm1 := edge_mem b.isLt hab (nbr_facts a.isLt hadj).2.1
    have hm2 := edge_mem d.isLt hcd (nbr_facts c.isLt hadj').2.1
    by_cases hg : grp b.val = grp d.val
    · rw [hg] at hm1
      have hne : (a.val, b.val) ≠ (c.val, d.val) := by
        intro h
        apply hef
        simp only [Prod.mk.injEq] at h
        exact Subtype.ext (Prod.ext (Fin.ext h.1) (Fin.ext h.2))
      exact segOK_sound (group_pairs (grp_lt d.isLt) hm1 hm2 hne) ht ht' heq.symm
    · exact reg_sep (grp_lt b.isLt) (grp_lt d.isLt) hg (reg_seg (grp_lt b.isLt) hm1 ht)
        (reg_seg (grp_lt d.isLt) hm2 ht') heq.symm

theorem disproof_main : ¬ (type_of% @OMA.S_unique_maximum_open_neighbourhood_colouring_planar.main) := by
  intro h
  obtain ⟨c, hc⟩ := h.1 394 G planarG noIso
  exact no_colouring hc

end OMA.D_umo_planar

theorem OMA.disproof : ¬ (type_of% @OMA.S_unique_maximum_open_neighbourhood_colouring_planar.main) :=
  OMA.D_umo_planar.disproof_main
