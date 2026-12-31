/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import HadwigerNelson.Basic
public import HadwigerNelson.ExtremalBarriers

public import Mathlib.Tactic.LinearCombination

/-!
# Arbitrary Finite-Depth Combinatorial Spindle-Tree Collapse and Universal Torus Quotient Law

Pure-kernel Lean 4 (`0 sorry`, `0 native_decide`, standard axioms only) formalization of:

1. **Arbitrary finite-depth combinatorial spindle-tree upper-bound preservation (`χ_f ≤ 7 / 2`):**
   Starting from any finite core `H ⊆ T = ℤ[1, ω₁]`, recursively attaching finitely many
   disjoint 3-vertex spindle caps `{e, f, g}` onto pairs `(a, d)` sharing one color preserves a
   proper `(7 : 2)`-coloring with tip-intersection invariant `|Γ(a) ∩ Γ(d)| = 1` at every finite
   generation `k ≥ 0`, yielding a finite `FractionalColoring` of weight `7 / 2` at arbitrary finite
   depth `k : ℕ` (exact equality `7 / 2` holds when a lower-bound Moser spindle is present, as in
   `ExtremalBarriers.lean`).
2. **Universal torus quotient `6 ∣ m` collapse (`χ_f(𝒮_comb(T / mT)) ≤ 7 / 2`):**
   Whenever `6 ∣ m` (`m > 0`), the `(T / (1 + ω₁)T) ⊔ (T / 2T)` `(7 : 2)`-coloring descends cleanly
   to `T / mT` and all attached `√3`-diamond spindle caps.
3. **Odd-multiple-of-3 torus grid independence & rational ceiling (`m = 3(2t + 1) ≥ 9`):**
   For every odd `m ≥ 3`, the even subgrid `G_m = {(2i, 2j) : 0 ≤ i, j < (m - 1) / 2}` in
   `T / mT` avoids both unit and `√3`-diamond steps, and the resulting rational formula
   `(7m² + 18m - 9) / (2m² + 4m - 2)` satisfies `7/2 < · < 15/4` for all `m ≥ 9`
   (attaining `180 / 49` at `m = 9`).

Generated and checked by AI systems.
-/

@[expose] public section

namespace HadwigerNelson

open Finset

/-! ## 1. Arbitrary Finite-Depth Combinatorial Spindle-Tree Upper-Bound Preservation (`≤ 7 / 2`) -/

section SpindleTreeCollapse

/-- One generation of pure combinatorial spindle-cap attachment onto `G`. -/
def SpindleExtend {V : Type*} (G : SimpleGraph V) {k : ℕ} (caps : Fin k → V × V) :
    SimpleGraph (V ⊕ (Fin k × Fin 3)) :=
  SimpleGraph.fromRel (spindleExtendAdj G caps)

/-- Proper `(7 : 2)`-coloring predicate on `G`. -/
def HasSevenTwoColoring {V : Type*} (G : SimpleGraph V) (col : V → Finset (Fin 7)) : Prop :=
  (∀ v : V, (col v).card = 2) ∧ (∀ ⦃u v : V⦄, G.Adj u v → Disjoint (col u) (col v))

/-- Pure-algebraic construction of a 3-vertex spindle-cap `(7 : 2)`-palette given `Γ(a) = {x, y}`
and `Γ(d) = {x, z}` with `x, y, z : Fin 7` pairwise distinct. Enumerate the remaining colors as
`u₁, u₂, u₃, u₄`. The pairs `Γ(e) = {z, u₁}`, `Γ(f) = {u₂, u₃}` and `Γ(g) = {y, u₄}` partition the
six colors other than `x`, respect the cap edges and give `|Γ(a) ∩ Γ(g)| = 1`. -/
theorem exists_capColors3 (x y z : Fin 7) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    ∃ f : Fin 3 → Finset (Fin 7),
      (∀ t : Fin 3, (f t).card = 2) ∧
      (∀ t₁ t₂ : Fin 3, t₁ ≠ t₂ → Disjoint (f t₁) (f t₂)) ∧
      Disjoint ({x, y} : Finset (Fin 7)) (f 0) ∧
      Disjoint ({x, y} : Finset (Fin 7)) (f 1) ∧
      Disjoint ({x, z} : Finset (Fin 7)) (f 2) ∧
      (({x, y} : Finset (Fin 7)) ∩ f 2).card = 1 := by
  let S : Finset (Fin 7) := Finset.univ \ ({x, y, z} : Finset (Fin 7))
  have h3 : ({x, y, z} : Finset (Fin 7)).card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_pair hyz]
    simp [hxy, hxz]
  have hS : S.card = 4 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin, h3]
  obtain ⟨u1, hu1⟩ := Finset.card_pos.mp (show 0 < S.card by omega)
  have hS1 : (S.erase u1).card = 3 := by rw [Finset.card_erase_of_mem hu1, hS]
  obtain ⟨u2, hu2⟩ := Finset.card_pos.mp (show 0 < (S.erase u1).card by omega)
  have hS2 : ((S.erase u1).erase u2).card = 2 := by rw [Finset.card_erase_of_mem hu2, hS1]
  obtain ⟨u3, hu3⟩ := Finset.card_pos.mp (show 0 < ((S.erase u1).erase u2).card by omega)
  have hS3 : (((S.erase u1).erase u2).erase u3).card = 1 := by rw [Finset.card_erase_of_mem hu3, hS2]
  obtain ⟨u4, hu4⟩ := Finset.card_pos.mp (show 0 < (((S.erase u1).erase u2).erase u3).card by omega)
  have hu2_ne1 : u2 ≠ u1 := (Finset.mem_erase.mp hu2).1
  have hu2_S : u2 ∈ S := (Finset.mem_erase.mp hu2).2
  have hu3_ne2 : u3 ≠ u2 := (Finset.mem_erase.mp hu3).1
  have hu3_ne1 : u3 ≠ u1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hu3).2).1
  have hu3_S : u3 ∈ S := (Finset.mem_erase.mp (Finset.mem_erase.mp hu3).2).2
  have hu4_ne3 : u4 ≠ u3 := (Finset.mem_erase.mp hu4).1
  have hu4_ne2 : u4 ≠ u2 := (Finset.mem_erase.mp (Finset.mem_erase.mp hu4).2).1
  have hu4_ne1 : u4 ≠ u1 := (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hu4).2).2).1
  have hu4_S : u4 ∈ S := (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hu4).2).2).2
  have hnot : ∀ u ∈ S, u ≠ x ∧ u ≠ y ∧ u ≠ z := fun u hu => by
    have hn := (Finset.mem_sdiff.mp hu).2
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
    exact hn
  obtain ⟨hu1x, hu1y, hu1z⟩ := hnot u1 hu1
  obtain ⟨hu2x, hu2y, hu2z⟩ := hnot u2 hu2_S
  obtain ⟨hu3x, hu3y, hu3z⟩ := hnot u3 hu3_S
  obtain ⟨hu4x, hu4y, hu4z⟩ := hnot u4 hu4_S
  let f : Fin 3 → Finset (Fin 7) := fun t =>
    match t.val with
    | 0 => {z, u1}
    | 1 => {u2, u3}
    | _ => {y, u4}
  have h01 : Disjoint ({z, u1} : Finset (Fin 7)) {u2, u3} := by
    rw [Finset.disjoint_left]; intro c h1 h2
    simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
    rcases h1 with rfl | rfl <;> rcases h2 with h | h
    · exact hu2z h.symm
    · exact hu3z h.symm
    · exact hu2_ne1 h.symm
    · exact hu3_ne1 h.symm
  have h02 : Disjoint ({z, u1} : Finset (Fin 7)) {y, u4} := by
    rw [Finset.disjoint_left]; intro c h1 h2
    simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
    rcases h1 with rfl | rfl <;> rcases h2 with h | h
    · exact hyz h.symm
    · exact hu4z h.symm
    · exact hu1y h
    · exact hu4_ne1 h.symm
  have h12 : Disjoint ({u2, u3} : Finset (Fin 7)) {y, u4} := by
    rw [Finset.disjoint_left]; intro c h1 h2
    simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
    rcases h1 with rfl | rfl <;> rcases h2 with h | h
    · exact hu2y h
    · exact hu4_ne2 h.symm
    · exact hu3y h
    · exact hu4_ne3 h.symm
  refine ⟨f, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t
    fin_cases t
    · exact Finset.card_pair hu1z.symm
    · exact Finset.card_pair hu3_ne2.symm
    · exact Finset.card_pair hu4y.symm
  · intro t₁ t₂ hne
    fin_cases t₁ <;> fin_cases t₂
    · exact absurd rfl hne
    · exact h01
    · exact h02
    · exact h01.symm
    · exact absurd rfl hne
    · exact h12
    · exact h02.symm
    · exact h12.symm
    · exact absurd rfl hne
  · change Disjoint ({x, y} : Finset (Fin 7)) {z, u1}
    rw [Finset.disjoint_left]; intro c h1 h2
    simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
    rcases h1 with rfl | rfl <;> rcases h2 with h | h
    · exact hxz h
    · exact hu1x h.symm
    · exact hyz h
    · exact hu1y h.symm
  · change Disjoint ({x, y} : Finset (Fin 7)) {u2, u3}
    rw [Finset.disjoint_left]; intro c h1 h2
    simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
    rcases h1 with rfl | rfl <;> rcases h2 with h | h
    · exact hu2x h.symm
    · exact hu3x h.symm
    · exact hu2y h.symm
    · exact hu3y h.symm
  · change Disjoint ({x, z} : Finset (Fin 7)) {y, u4}
    rw [Finset.disjoint_left]; intro c h1 h2
    simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
    rcases h1 with rfl | rfl <;> rcases h2 with h | h
    · exact hxy h
    · exact hu4x h.symm
    · exact hyz h.symm
    · exact hu4z h.symm
  · change (({x, y} : Finset (Fin 7)) ∩ {y, u4}).card = 1
    have hinter : ({x, y} : Finset (Fin 7)) ∩ {y, u4} = {y} := by
      ext c
      simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | rfl, h | h⟩
        · exact absurd h hxy
        · exact absurd h.symm hu4x
        · rfl
        · rfl
      · rintro rfl; exact ⟨Or.inr rfl, Or.inl rfl⟩
    rw [hinter, Finset.card_singleton]

theorem finset_fin7_two_inter_one {ca cd : Finset (Fin 7)}
    (hca : ca.card = 2) (hcd : cd.card = 2) (hi : (ca ∩ cd).card = 1) :
    ∃ x y z : Fin 7, x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ ca = {x, y} ∧ cd = {x, z} := by
  obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hi
  have hx_mem : x ∈ ca ∩ cd := by rw [hx]; exact Finset.mem_singleton_self x
  have hx_ca : x ∈ ca := (Finset.mem_inter.mp hx_mem).1
  have hx_cd : x ∈ cd := (Finset.mem_inter.mp hx_mem).2
  have hca_er : (ca.erase x).card = 1 := by
    rw [Finset.card_erase_of_mem hx_ca, hca]
  have hcd_er : (cd.erase x).card = 1 := by
    rw [Finset.card_erase_of_mem hx_cd, hcd]
  obtain ⟨y, hy⟩ := Finset.card_eq_one.mp hca_er
  obtain ⟨z, hz⟩ := Finset.card_eq_one.mp hcd_er
  have hy_mem : y ∈ ca.erase x := by rw [hy]; exact Finset.mem_singleton_self y
  have hz_mem : z ∈ cd.erase x := by rw [hz]; exact Finset.mem_singleton_self z
  have hxy : x ≠ y := (Finset.mem_erase.mp hy_mem).1.symm
  have hxz : x ≠ z := (Finset.mem_erase.mp hz_mem).1.symm
  have hca_eq : ca = {x, y} := by
    ext c
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro hc
      by_cases hcx : c = x
      · exact Or.inl hcx
      · right
        have hmem : c ∈ ca.erase x := Finset.mem_erase.mpr ⟨hcx, hc⟩
        rw [hy, Finset.mem_singleton] at hmem
        exact hmem
    · rintro (rfl | rfl)
      · exact hx_ca
      · exact (Finset.mem_erase.mp hy_mem).2
  have hcd_eq : cd = {x, z} := by
    ext c
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro hc
      by_cases hcx : c = x
      · exact Or.inl hcx
      · right
        have hmem : c ∈ cd.erase x := Finset.mem_erase.mpr ⟨hcx, hc⟩
        rw [hz, Finset.mem_singleton] at hmem
        exact hmem
    · rintro (rfl | rfl)
      · exact hx_cd
      · exact (Finset.mem_erase.mp hz_mem).2
  have hyz : y ≠ z := by
    intro heq
    subst heq
    have hy_in : y ∈ ca ∩ cd := Finset.mem_inter.mpr
      ⟨(Finset.mem_erase.mp hy_mem).2, (Finset.mem_erase.mp hz_mem).2⟩
    rw [hx, Finset.mem_singleton] at hy_in
    exact hxy hy_in.symm
  exact ⟨x, y, z, hxy, hxz, hyz, hca_eq, hcd_eq⟩

theorem spindleExtendAdj_symm {V : Type*} {G : SimpleGraph V} {k : ℕ} {caps : Fin k → V × V}
    {u v : V ⊕ (Fin k × Fin 3)} (h : spindleExtendAdj G caps u v) :
    spindleExtendAdj G caps v u := by
  cases u with
  | inl a =>
    cases v with
    | inl b =>
      have hab : G.Adj a b := h
      exact hab.symm
    | inr jt => exact h
  | inr jt =>
    cases v with
    | inl b => exact h
    | inr jt' => exact ⟨h.1.symm, h.2.symm⟩

/-- **Inductive Spindle-Tree Extension Invariant (`|Γ(a) ∩ Γ(d)| = 1`):**
Given any finite graph `G` with a proper `(7 : 2)`-coloring `col` and any finite family of
diamond tip pairs `caps : Fin k → V × V` satisfying `(col (caps j).1 ∩ col (caps j).2).card = 1`,
attaching disjoint 3-vertex spindle caps extends `col` to a proper `(7 : 2)`-coloring `col'` of
`SpindleExtend G caps` that preserves `(col' (.inl (caps j).1) ∩ col' (.inr (j, 2))).card = 1`
on every newly created diamond `{a_j, e_j, f_j, g_j}` and certifies `χ_f ≤ 7 / 2`. -/
theorem spindle_cap_extension_invariant {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (col : V → Finset (Fin 7))
    (hcol : HasSevenTwoColoring G col)
    {k : ℕ} (caps : Fin k → V × V)
    (hinter : ∀ j : Fin k, (col (caps j).1 ∩ col (caps j).2).card = 1) :
    ∃ col' : (V ⊕ (Fin k × Fin 3)) → Finset (Fin 7),
      HasSevenTwoColoring (SpindleExtend G caps) col' ∧
      (∀ v : V, col' (.inl v) = col v) ∧
      (∀ j : Fin k, (col' (.inl (caps j).1) ∩ col' (.inr (j, 2))).card = 1) ∧
      (∃ fc : FractionalColoring (SpindleExtend G caps), fc.totalWeight = 7 / 2) := by
  have hcap : ∀ j : Fin k, ∃ f : Fin 3 → Finset (Fin 7),
      (∀ t : Fin 3, (f t).card = 2) ∧
      (∀ t₁ t₂ : Fin 3, t₁ ≠ t₂ → Disjoint (f t₁) (f t₂)) ∧
      Disjoint (col (caps j).1) (f 0) ∧
      Disjoint (col (caps j).1) (f 1) ∧
      Disjoint (col (caps j).2) (f 2) ∧
      (col (caps j).1 ∩ f 2).card = 1 := by
    intro j
    obtain ⟨x, y, z, hxy, hxz, hyz, hca, hcd⟩ :=
      finset_fin7_two_inter_one (hcol.1 (caps j).1) (hcol.1 (caps j).2) (hinter j)
    rw [hca, hcd]
    exact exists_capColors3 x y z hxy hxz hyz
  choose f hf using hcap
  let col' : (V ⊕ (Fin k × Fin 3)) → Finset (Fin 7) := fun
    | .inl v => col v
    | .inr (j, t) => f j t
  have hcard' : ∀ w, (col' w).card = 2 := by
    intro w
    cases w with
    | inl v => exact hcol.1 v
    | inr jt => exact (hf jt.1).1 jt.2
  have hdisj' : ∀ ⦃u v⦄, (SpindleExtend G caps).Adj u v → Disjoint (col' u) (col' v) := by
    intro u v hadj
    have hrel : spindleExtendAdj G caps u v := by
      rcases hadj.2 with h | h
      · exact h
      · exact spindleExtendAdj_symm h
    cases u with
    | inl a =>
      cases v with
      | inl b => exact hcol.2 hrel
      | inr jt =>
        rcases jt with ⟨j, t⟩
        dsimp only [col']
        dsimp only [spindleExtendAdj] at hrel
        rcases hrel with ⟨ha, ht | ht⟩ | ⟨ha, ht⟩
        · rw [ha, ht]; exact (hf j).2.2.1
        · rw [ha, ht]; exact (hf j).2.2.2.1
        · rw [ha, ht]; exact (hf j).2.2.2.2.1
    | inr jt =>
      rcases jt with ⟨j, t⟩
      cases v with
      | inl b =>
        dsimp only [col']
        dsimp only [spindleExtendAdj] at hrel
        rcases hrel with ⟨hb, ht | ht⟩ | ⟨hb, ht⟩
        · rw [hb, ht]; exact (hf j).2.2.1.symm
        · rw [hb, ht]; exact (hf j).2.2.2.1.symm
        · rw [hb, ht]; exact (hf j).2.2.2.2.1.symm
      | inr jt' =>
        rcases jt' with ⟨j', t'⟩
        dsimp only [spindleExtendAdj] at hrel
        rcases hrel with ⟨hj, hne⟩
        subst hj
        exact (hf j).2.1 t t' hne
  refine ⟨col', ⟨hcard', hdisj'⟩, fun _ => rfl, fun j => (hf j).2.2.2.2.2, ?_⟩
  exact ⟨FractionalColoring.ofBfoldColoring (k := 7) (b := 2) (by decide) col'
    (fun w => le_of_eq (hcard' w).symm) hdisj',
    by rw [FractionalColoring.ofBfoldColoring_totalWeight]; norm_num⟩

/-- Base graph on a finite subset `core : Fin n → ℤ × ℤ` of the triangular lattice `T = ℤ[1, ω₁]`. -/
def TriLatticeCoreGraph {n : ℕ} (core : Fin n → ℤ × ℤ) : SimpleGraph (Fin n) :=
  SimpleGraph.fromRel (fun u v => isTriUnitStep (core u - core v))

theorem scombCoreColorSet_card_eq (r : Fin 3) (s : Fin 7) (hs : 3 ≤ s.val) :
    ({⟨r.val, by omega⟩, s} : Finset (Fin 7)).card = 2 := by
  have hne : (⟨r.val, by omega⟩ : Fin 7) ≠ s := by
    intro h; have := congrArg Fin.val h; dsimp at this; omega
  exact Finset.card_pair hne

theorem scombCoreColorSet_inter_eq_one (r₁ r₂ : Fin 3) (s₁ s₂ : Fin 7)
    (hr : r₁ = r₂) (hne : s₁ ≠ s₂) :
    (({⟨r₁.val, by omega⟩, s₁} : Finset (Fin 7)) ∩ {⟨r₂.val, by omega⟩, s₂}).card = 1 := by
  subst hr
  have hinter : (({⟨r₁.val, by omega⟩, s₁} : Finset (Fin 7)) ∩ {⟨r₁.val, by omega⟩, s₂}) =
      {⟨r₁.val, by omega⟩} := by
    ext c
    simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨rfl | rfl, h | h⟩
      · rfl
      · rfl
      · exact h
      · exact absurd h hne
    · rintro rfl; exact ⟨Or.inl rfl, Or.inl rfl⟩
  rw [hinter, Finset.card_singleton]

/-- Base generation (`k = 0`) of the spindle-tree invariant for arbitrary finite depth on any finite subset
`core : Fin n → ℤ × ℤ` of the triangular lattice `T = ℤ[1, ω₁]`: `(T / (1 + ω₁)T) ⊔ (T / 2T)` yields a
proper `(7 : 2)`-coloring with `|Γ(a) ∩ Γ(d)| = 1` on every `√3`-diamond `{a, d}`. -/
theorem triLattice_base_sevenTwo_invariant {n : ℕ} (core : Fin n → ℤ × ℤ) :
    ∃ col : Fin n → Finset (Fin 7),
      HasSevenTwoColoring (TriLatticeCoreGraph core) col ∧
      ∀ a d : Fin n, isTriDiamondStep (core d - core a) → (col a ∩ col d).card = 1 := by
  let col : Fin n → Finset (Fin 7) := fun u =>
    {⟨(triC1 (core u)).val, by omega⟩, triQ (core u)}
  have hunit_symm : ∀ a b : ℤ × ℤ, isTriUnitStep (b - a) → isTriUnitStep (a - b) := fun a b h => by
    simp only [isTriUnitStep, Prod.fst_sub, Prod.snd_sub] at h ⊢
    linear_combination h
  refine ⟨col, ⟨fun u => scombCoreColorSet_card_eq _ _ (triQ_ge_three _), ?_⟩, ?_⟩
  · intro u v hadj
    have hstep : isTriUnitStep (core u - core v) := by
      rcases hadj.2 with h | h
      · exact h
      · exact hunit_symm _ _ h
    exact scombCoreColorSet_disj _ _ _ _ (triQ_ge_three _) (triQ_ge_three _)
      (triUnitStep_c1_ne hstep) (triUnitStep_q_ne hstep)
  · intro a d hdiam
    have hc1 : triC1 (core d) = triC1 (core a) := triDiamondStep_c1_eq hdiam
    have hq : triQ (core a) ≠ triQ (core d) := (triDiamondStep_q_ne hdiam).symm
    exact scombCoreColorSet_inter_eq_one _ _ _ _ hc1.symm hq

end SpindleTreeCollapse

/-! ## 2. Universal Torus Quotient Law (`6 ∣ m` Collapse & Odd Multiples of 3) -/

section UniversalTorusLaw

/-- Unit step relation on the periodic triangular torus `T / mT = Fin m × Fin m` (zero `Nat` subtraction). -/
def isTorusUnitStep (m : ℕ) (p q : Fin m × Fin m) : Prop :=
  ((p.1.val + 1) % m = q.1.val ∧ p.2.val = q.2.val) ∨
  ((q.1.val + 1) % m = p.1.val ∧ p.2.val = q.2.val) ∨
  (p.1.val = q.1.val ∧ (p.2.val + 1) % m = q.2.val) ∨
  (p.1.val = q.1.val ∧ (q.2.val + 1) % m = p.2.val) ∨
  ((p.1.val + 1) % m = q.1.val ∧ (q.2.val + 1) % m = p.2.val) ∨
  ((q.1.val + 1) % m = p.1.val ∧ (p.2.val + 1) % m = q.2.val)

/-- `√3`-diamond tip step relation on the periodic triangular torus `T / mT = Fin m × Fin m`. -/
def isTorusDiamondStep (m : ℕ) (p q : Fin m × Fin m) : Prop :=
  ((p.1.val + 1) % m = q.1.val ∧ (p.2.val + 1) % m = q.2.val) ∨
  ((q.1.val + 1) % m = p.1.val ∧ (q.2.val + 1) % m = p.2.val) ∨
  ((q.1.val + 1) % m = p.1.val ∧ (p.2.val + 2) % m = q.2.val) ∨
  ((p.1.val + 1) % m = q.1.val ∧ (q.2.val + 2) % m = p.2.val) ∨
  ((p.1.val + 2) % m = q.1.val ∧ (q.2.val + 1) % m = p.2.val) ∨
  ((q.1.val + 2) % m = p.1.val ∧ (p.2.val + 1) % m = q.2.val)

/-- Combinatorial spindle inflation `𝒮_comb(T / mT)` on `m × m` torus core plus `k` caps attached to arbitrary ordered pairs. -/
def SCombTorusGraph (m k : ℕ) (caps : Fin k → (Fin m × Fin m) × (Fin m × Fin m)) :
    SimpleGraph ((Fin m × Fin m) ⊕ (Fin k × Fin 3)) :=
  SpindleExtend (SimpleGraph.fromRel (isTorusUnitStep m)) caps

def torusC1 {m : ℕ} (p : Fin m × Fin m) : Fin 3 :=
  ⟨(p.1.val + 2 * p.2.val) % 3, by omega⟩

def torusQ {m : ℕ} (p : Fin m × Fin m) : Fin 7 :=
  ⟨3 + p.1.val % 2 + 2 * (p.2.val % 2), by omega⟩

theorem mod_three_of_dvd6 {m a b : ℕ} (h6 : 6 ∣ m) (h : a % m = b) : a % 3 = b % 3 := by
  obtain ⟨q, rfl⟩ := h6
  have hd : 6 * (q * (a / (6 * q))) + b = a := by
    rw [← mul_assoc, ← h]
    exact Nat.div_add_mod a (6 * q)
  omega

theorem mod_two_of_dvd6 {m a b : ℕ} (h6 : 6 ∣ m) (h : a % m = b) : a % 2 = b % 2 := by
  obtain ⟨q, rfl⟩ := h6
  have hd : 6 * (q * (a / (6 * q))) + b = a := by
    rw [← mul_assoc, ← h]
    exact Nat.div_add_mod a (6 * q)
  omega

theorem torusUnitStep_c1_ne {m : ℕ} (h6 : 6 ∣ m) {p q : Fin m × Fin m}
    (h : isTorusUnitStep m p q) : torusC1 p ≠ torusC1 q := by
  intro heq
  have hv := congrArg Fin.val heq
  simp only [torusC1] at hv
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have := mod_three_of_dvd6 h6 h1; omega
  · have := mod_three_of_dvd6 h6 h1; omega
  · have := mod_three_of_dvd6 h6 h2; omega
  · have := mod_three_of_dvd6 h6 h2; omega
  · have ha := mod_three_of_dvd6 h6 h1; have hb := mod_three_of_dvd6 h6 h2; omega
  · have ha := mod_three_of_dvd6 h6 h1; have hb := mod_three_of_dvd6 h6 h2; omega

theorem torusUnitStep_q_ne {m : ℕ} (h6 : 6 ∣ m) {p q : Fin m × Fin m}
    (h : isTorusUnitStep m p q) : torusQ p ≠ torusQ q := by
  intro heq
  have hv := congrArg Fin.val heq
  simp only [torusQ] at hv
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have := mod_two_of_dvd6 h6 h1; omega
  · have := mod_two_of_dvd6 h6 h1; omega
  · have := mod_two_of_dvd6 h6 h2; omega
  · have := mod_two_of_dvd6 h6 h2; omega
  · have ha := mod_two_of_dvd6 h6 h1; have hb := mod_two_of_dvd6 h6 h2; omega
  · have ha := mod_two_of_dvd6 h6 h1; have hb := mod_two_of_dvd6 h6 h2; omega

theorem torusDiamondStep_c1_eq {m : ℕ} (h6 : 6 ∣ m) {p q : Fin m × Fin m}
    (h : isTorusDiamondStep m p q) : torusC1 p = torusC1 q := by
  apply Fin.ext
  simp only [torusC1]
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have ha := mod_three_of_dvd6 h6 h1; have hb := mod_three_of_dvd6 h6 h2; omega
  · have ha := mod_three_of_dvd6 h6 h1; have hb := mod_three_of_dvd6 h6 h2; omega
  · have ha := mod_three_of_dvd6 h6 h1; have hb := mod_three_of_dvd6 h6 h2; omega
  · have ha := mod_three_of_dvd6 h6 h1; have hb := mod_three_of_dvd6 h6 h2; omega
  · have ha := mod_three_of_dvd6 h6 h1; have hb := mod_three_of_dvd6 h6 h2; omega
  · have ha := mod_three_of_dvd6 h6 h1; have hb := mod_three_of_dvd6 h6 h2; omega

theorem torusDiamondStep_q_ne {m : ℕ} (h6 : 6 ∣ m) {p q : Fin m × Fin m}
    (h : isTorusDiamondStep m p q) : torusQ p ≠ torusQ q := by
  intro heq
  have hv := congrArg Fin.val heq
  simp only [torusQ] at hv
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have ha := mod_two_of_dvd6 h6 h1; have hb := mod_two_of_dvd6 h6 h2; omega
  · have ha := mod_two_of_dvd6 h6 h1; have hb := mod_two_of_dvd6 h6 h2; omega
  · have ha := mod_two_of_dvd6 h6 h1; have hb := mod_two_of_dvd6 h6 h2; omega
  · have ha := mod_two_of_dvd6 h6 h1; have hb := mod_two_of_dvd6 h6 h2; omega
  · have ha := mod_two_of_dvd6 h6 h1; have hb := mod_two_of_dvd6 h6 h2; omega
  · have ha := mod_two_of_dvd6 h6 h1; have hb := mod_two_of_dvd6 h6 h2; omega

theorem torusQ_ge_three {m : ℕ} (p : Fin m × Fin m) : 3 ≤ (torusQ p).val := by
  simp only [torusQ]; omega

/-- **Universal Torus `6 ∣ m` Collapse:** Whenever `6 ∣ m`, `𝒮_comb(T / mT)` with finitely many
diamond caps admits a fractional coloring of total weight `7 / 2` via a `(7 : 2)`-coloring. -/
theorem scomb_torus_div6_le_seven_halves {m k : ℕ} (h6 : 6 ∣ m)
    (caps : Fin k → (Fin m × Fin m) × (Fin m × Fin m))
    (hcaps : ∀ j : Fin k, isTorusDiamondStep m (caps j).1 (caps j).2) :
    ∃ fc : FractionalColoring (SCombTorusGraph m k caps), fc.totalWeight = 7 / 2 := by
  let col : (Fin m × Fin m) → Finset (Fin 7) := fun p =>
    {⟨(torusC1 p).val, by omega⟩, torusQ p}
  have hbase : HasSevenTwoColoring (SimpleGraph.fromRel (isTorusUnitStep m)) col := by
    refine ⟨fun p => scombCoreColorSet_card_eq _ _ (torusQ_ge_three p), ?_⟩
    intro p q hadj
    rcases hadj.2 with h | h
    · exact scombCoreColorSet_disj _ _ _ _ (torusQ_ge_three p) (torusQ_ge_three q)
        (torusUnitStep_c1_ne h6 h) (torusUnitStep_q_ne h6 h)
    · exact (scombCoreColorSet_disj _ _ _ _ (torusQ_ge_three q) (torusQ_ge_three p)
        (torusUnitStep_c1_ne h6 h) (torusUnitStep_q_ne h6 h)).symm
  have hinter : ∀ j : Fin k, (col (caps j).1 ∩ col (caps j).2).card = 1 := by
    intro j
    have hc1 := torusDiamondStep_c1_eq h6 (hcaps j)
    have hq := torusDiamondStep_q_ne h6 (hcaps j)
    exact scombCoreColorSet_inter_eq_one _ _ _ _ hc1 hq
  obtain ⟨_, _, _, _, hfc⟩ := spindle_cap_extension_invariant
    (SimpleGraph.fromRel (isTorusUnitStep m)) col hbase caps hinter
  exact hfc

/-- On the periodic triangular torus `T / mT`, any two vertices `p, q : Fin m × Fin m` in the
interior even subgrid (`p.1, p.2, q.1, q.2` even and strictly less than `m - 1`, i.e., `+ 1 < m`)
avoid both unit steps and `√3`-diamond steps. For odd `m ≥ 3` this gives an independent set of
`((m - 1) / 2)²` pairwise non-diamond-adjacent vertices in `T / mT`. -/
theorem torus_odd_grid_avoids_unit_and_diamond {m : ℕ}
    {p q : Fin m × Fin m}
    (hp1 : p.1.val % 2 = 0) (hp1_lt : p.1.val + 1 < m)
    (hp2 : p.2.val % 2 = 0) (hp2_lt : p.2.val + 1 < m)
    (hq1 : q.1.val % 2 = 0) (hq1_lt : q.1.val + 1 < m)
    (hq2 : q.2.val % 2 = 0) (hq2_lt : q.2.val + 1 < m) :
    ¬ isTorusUnitStep m p q ∧ ¬ isTorusDiamondStep m p q := by
  constructor
  · rintro (⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨h1, _⟩ | ⟨h1, _⟩)
    · rw [Nat.mod_eq_of_lt hp1_lt] at h1; omega
    · rw [Nat.mod_eq_of_lt hq1_lt] at h1; omega
    · rw [Nat.mod_eq_of_lt hp2_lt] at h2; omega
    · rw [Nat.mod_eq_of_lt hq2_lt] at h2; omega
    · rw [Nat.mod_eq_of_lt hp1_lt] at h1; omega
    · rw [Nat.mod_eq_of_lt hq1_lt] at h1; omega
  · rintro (⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, h2⟩ | ⟨_, h2⟩)
    · rw [Nat.mod_eq_of_lt hp1_lt] at h1; omega
    · rw [Nat.mod_eq_of_lt hq1_lt] at h1; omega
    · rw [Nat.mod_eq_of_lt hq1_lt] at h1; omega
    · rw [Nat.mod_eq_of_lt hp1_lt] at h1; omega
    · rw [Nat.mod_eq_of_lt hq2_lt] at h2; omega
    · rw [Nat.mod_eq_of_lt hp2_lt] at h2; omega

/-- Exact rational inequality for the odd-multiple-of-3 torus upper bound:
for every `m ≥ 9`, `7 / 2 < (7m² + 18m - 9) / (2m² + 4m - 2) < 15 / 4`, with value `180 / 49` at `m = 9`. -/
theorem torus_odd_mult3_ub_bounds (m : ℕ) (hm : 9 ≤ m) :
    (7 : ℚ) / 2 < (7 * (m : ℚ) ^ 2 + 18 * (m : ℚ) - 9) / (2 * (m : ℚ) ^ 2 + 4 * (m : ℚ) - 2) ∧
    (7 * (m : ℚ) ^ 2 + 18 * (m : ℚ) - 9) / (2 * (m : ℚ) ^ 2 + 4 * (m : ℚ) - 2) < 15 / 4 := by
  have hm_q : (9 : ℚ) ≤ (m : ℚ) := by exact_mod_cast hm
  have hden : (0 : ℚ) < 2 * (m : ℚ) ^ 2 + 4 * (m : ℚ) - 2 := by nlinarith
  constructor
  · rw [lt_div_iff₀ hden]; nlinarith
  · rw [div_lt_iff₀ hden]; nlinarith

theorem torus_m9_ub_eq :
    ((7 * (9 : ℚ) ^ 2 + 18 * (9 : ℚ) - 9) / (2 * (9 : ℚ) ^ 2 + 4 * (9 : ℚ) - 2)) = 180 / 49 := by
  norm_num

end UniversalTorusLaw

end HadwigerNelson
