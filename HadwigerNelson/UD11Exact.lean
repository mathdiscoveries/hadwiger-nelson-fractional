/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import HadwigerNelson.Basic
public import HadwigerNelson.FiniteFieldPrimes
public import HadwigerNelson.PalomarDefs
public import HadwigerNelson.PalomarBridge
public import HadwigerNelson.UD11Cert

public import Mathlib.Tactic.FinCases

/-!
# Exact Independence Number and Fractional Chromatic Number of `UD(𝔽₁₁²)`

Pure-kernel Lean 4 (`0 sorry`, `0 native_decide`, standard axioms only) proof of:

* **`ud11_alpha_le_28`:** Every independent set of `UD(𝔽₁₁²)` (`121` vertices, `12`-regular)
  has cardinality at most `28`.
  The proof translates any nonempty independent set to contain `(0, 0)`, splits across all `9`
  nonzero non-unit `SO₂(𝔽₁₁)` norm shells (`r ∈ {5, 9, 6, 10, 4, 2, 3, 7, 8}`), rotates an
  occupied shell element to the canonical representative `normShellRep11 r`, and applies the
  zero-Mathlib `148`-leaf Moser+triangle branch-and-bound certificate verified by kernel `rfl` in
  `HadwigerNelson.UD11Cert` (with `x ↦ -x` reflection symmetry breaking on shells `5` and `9`).
* **`ud11_chi_f_exact` & `ud11_alpha_28_and_chi_f_exact` (`C71`):** Combining `α(UD(𝔽₁₁²)) ≤ 28`,
  the explicit `28`-vertex independent set witness `ud11Witness28`, and its `121`-translate
  uniform fractional coloring of weight `121 / 28` proves exact `α(UD(𝔽₁₁²)) = 28` and exact
  `χ_f(UD(𝔽₁₁²)) = 121 / 28 > 4`.

Generated and checked by AI systems.
-/

@[expose] public section

namespace HadwigerNelson

open Finset
open HadwigerNelson.UD11Cert

section UD11Exact

local instance instFactPrime11_UD11Exact : Fact (Nat.Prime 11) := ⟨by decide⟩

/-! ## 1. Coordinate Bridge `Fin 121 ≃ ZMod 11 × ZMod 11` and Reflection Automorphism -/

/-- Indexing equivalence `Fin 121 ≃ ZMod 11 × ZMod 11` via `u = 11 * x + y`. -/
def fin121EquivV11 : Fin 121 ≃ ZMod 11 × ZMod 11 where
  toFun k := (((k.val / 11 : ℕ) : ZMod 11), ((k.val % 11 : ℕ) : ZMod 11))
  invFun p := ⟨11 * p.1.val + p.2.val, by have := p.1.val_lt; have := p.2.val_lt; omega⟩
  left_inv k := by
    apply Fin.ext
    have hk : k.val < 121 := k.isLt
    have h1 : k.val / 11 < 11 := by omega
    have h2 : k.val % 11 < 11 := Nat.mod_lt _ (by decide)
    change 11 * (((k.val / 11 : ℕ) : ZMod 11).val) + (((k.val % 11 : ℕ) : ZMod 11).val) = k.val
    rw [ZMod.val_natCast_of_lt h1, ZMod.val_natCast_of_lt h2]
    omega
  right_inv p := by
    rcases p with ⟨x, y⟩
    have hx : x.val < 11 := x.val_lt
    have hy : y.val < 11 := y.val_lt
    ext
    · change (((11 * x.val + y.val) / 11 : ℕ) : ZMod 11) = x
      have hdiv : (11 * x.val + y.val) / 11 = x.val := by omega
      rw [hdiv, ZMod.natCast_zmod_val]
    · change (((11 * x.val + y.val) % 11 : ℕ) : ZMod 11) = y
      have hmod : (11 * x.val + y.val) % 11 = y.val := by omega
      rw [hmod, ZMod.natCast_zmod_val]

theorem ud11AdjNat_iff (u v : Fin 121) :
    ud11AdjNat u.val v.val = true ↔ UD11.Adj (fin121EquivV11 u) (fin121EquivV11 v) := by
  have hu : u.val < 121 := u.isLt
  have hv : v.val < 121 := v.isLt
  have hu1 : u.val / 11 < 11 := by omega
  have hv1 : v.val / 11 < 11 := by omega
  have hu2 : u.val % 11 < 11 := Nat.mod_lt _ (by decide)
  have hv2 : v.val % 11 < 11 := Nat.mod_lt _ (by decide)
  simp only [ud11AdjNat, Nat.beq_eq, UD11, norm11, fin121EquivV11, Equiv.coe_fn_mk,
    Prod.fst_sub, Prod.snd_sub]
  have hdx : (((u.val / 11 + 11 - v.val / 11) % 11 : ℕ) : ZMod 11) =
      ((u.val / 11 : ℕ) : ZMod 11) - ((v.val / 11 : ℕ) : ZMod 11) := by
    rw [ZMod.natCast_mod]
    have hle : v.val / 11 ≤ u.val / 11 + 11 := by omega
    rw [Nat.cast_sub hle, Nat.cast_add]
    have h11 : ((11 : ℕ) : ZMod 11) = 0 := by decide
    rw [h11]; ring
  have hdy : (((u.val % 11 + 11 - v.val % 11) % 11 : ℕ) : ZMod 11) =
      ((u.val % 11 : ℕ) : ZMod 11) - ((v.val % 11 : ℕ) : ZMod 11) := by
    rw [ZMod.natCast_mod]
    have hle : v.val % 11 ≤ u.val % 11 + 11 := by omega
    rw [Nat.cast_sub hle, Nat.cast_add]
    have h11 : ((11 : ℕ) : ZMod 11) = 0 := by decide
    rw [h11]; ring
  set dx := (u.val / 11 + 11 - v.val / 11) % 11
  set dy := (u.val % 11 + 11 - v.val % 11) % 11
  rw [← hdx, ← hdy]
  constructor
  · intro h
    have hcast : (((dx * dx + dy * dy) % 11 : ℕ) : ZMod 11) = ((1 : ℕ) : ZMod 11) := by rw [h]
    rw [ZMod.natCast_mod, Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_one] at hcast
    simpa [sq] using hcast
  · intro h
    have hcast : (((dx * dx + dy * dy : ℕ) : ZMod 11)) = ((1 : ℕ) : ZMod 11) := by
      simpa [sq, Nat.cast_add, Nat.cast_mul] using h
    have hmod := (ZMod.natCast_eq_natCast_iff' (dx * dx + dy * dy) 1 11).mp hcast
    simpa using hmod

/-- `UD(𝔽₁₁²)` transported to `Fin 121` via `fin121EquivV11`. -/
def G121 : SimpleGraph (Fin 121) :=
  SimpleGraph.comap fin121EquivV11 UD11

theorem ud11AdjNat_G121_iff (u v : Fin 121) :
    ud11AdjNat u.val v.val = true ↔ G121.Adj u v := by
  simpa [G121] using ud11AdjNat_iff u v

theorem ud11ReflNat_lt (u : Fin 121) : ud11ReflNat u.val < 121 := by
  have h1 : (11 - u.val / 11) % 11 < 11 := Nat.mod_lt _ (by decide)
  have h2 : u.val % 11 < 11 := Nat.mod_lt _ (by decide)
  unfold ud11ReflNat
  omega

/-- Reflection automorphism `(x, y) ↦ (-x, y)` on `Fin 121`. -/
def ud11ReflFin (u : Fin 121) : Fin 121 :=
  ⟨ud11ReflNat u.val, ud11ReflNat_lt u⟩

theorem fin121EquivV11_refl (u : Fin 121) :
    fin121EquivV11 (ud11ReflFin u) = (-(fin121EquivV11 u).1, (fin121EquivV11 u).2) := by
  have hu : u.val < 121 := u.isLt
  have h1 : (11 - u.val / 11) % 11 < 11 := Nat.mod_lt _ (by decide)
  have h2 : u.val % 11 < 11 := Nat.mod_lt _ (by decide)
  have hdiv : (ud11ReflNat u.val) / 11 = (11 - u.val / 11) % 11 := by
    unfold ud11ReflNat; omega
  have hmod : (ud11ReflNat u.val) % 11 = u.val % 11 := by
    unfold ud11ReflNat; omega
  ext
  · change (((ud11ReflNat u.val) / 11 : ℕ) : ZMod 11) = -((u.val / 11 : ℕ) : ZMod 11)
    rw [hdiv, ZMod.natCast_mod]
    have hle : u.val / 11 ≤ 11 := by omega
    rw [Nat.cast_sub hle]
    have h11 : ((11 : ℕ) : ZMod 11) = 0 := by decide
    rw [h11, zero_sub]
  · change (((ud11ReflNat u.val) % 11 : ℕ) : ZMod 11) = ((u.val % 11 : ℕ) : ZMod 11)
    rw [hmod]

theorem ud11ReflFin_invol (u : Fin 121) : ud11ReflFin (ud11ReflFin u) = u := by
  apply fin121EquivV11.injective
  rw [fin121EquivV11_refl, fin121EquivV11_refl]
  ext <;> simp

theorem ud11ReflFin_inj : Function.Injective ud11ReflFin := fun u v h => by
  have := congrArg ud11ReflFin h
  rwa [ud11ReflFin_invol, ud11ReflFin_invol] at this

theorem ud11ReflFin_adj {u v : Fin 121} (h : G121.Adj u v) :
    G121.Adj (ud11ReflFin u) (ud11ReflFin v) := by
  change norm11 (fin121EquivV11 (ud11ReflFin u) - fin121EquivV11 (ud11ReflFin v)) = 1
  change norm11 (fin121EquivV11 u - fin121EquivV11 v) = 1 at h
  rw [fin121EquivV11_refl, fin121EquivV11_refl]
  simp only [norm11, Prod.fst_sub, Prod.snd_sub] at h ⊢
  linear_combination h

theorem ud11ReflFin_indep {I : Finset (Fin 121)} (hI : IsIndepSet G121 I) :
    IsIndepSet G121 (I.image ud11ReflFin) := by
  intro x hx y hy hadj
  rw [mem_image] at hx hy
  obtain ⟨a, ha, rfl⟩ := hx
  obtain ⟨b, hb, rfl⟩ := hy
  have hadj' : G121.Adj a b := by
    have h := ud11ReflFin_adj hadj
    rwa [ud11ReflFin_invol, ud11ReflFin_invol] at h
  exact hI ha hb hadj'

/-! ## 2. Soundness of `UD11CoverItem` and `checkUD11Bound` -/

theorem card_eq_filter_add_filter_not {α : Type*} [DecidableEq α]
    (S : Finset α) (P : α → Prop) [DecidablePred P] :
    S.card = (S.filter P).card + (S.filter fun x => ¬ P x).card := by
  have hdisj : Disjoint (S.filter P) (S.filter fun x => ¬ P x) := by
    rw [Finset.disjoint_left]
    intro x h1 h2
    exact (mem_filter.mp h2).2 (mem_filter.mp h1).2
  have hunion : S.filter P ∪ S.filter (fun x => ¬ P x) = S := by
    ext x
    simp only [mem_union, mem_filter]
    by_cases h : P x <;> simp [h]
  rw [← Finset.card_union_of_disjoint hdisj, hunion]

theorem indep_not_both_adj {I : Finset (Fin 121)} (hI : IsIndepSet G121 I)
    {a b : Nat} (hab : ud11AdjNat a b = true)
    {x y : Fin 121} (hxI : x ∈ I) (hyI : y ∈ I) (hx : x.val = a) (hy : y.val = b) : False := by
  rw [← hx, ← hy] at hab
  exact hI hxI hyI ((ud11AdjNat_G121_iff x y).mp hab)

theorem card_le_one_of_val_eq {S : Finset (Fin 121)} {a : Nat}
    (hmem : ∀ x ∈ S, x.val = a) : S.card ≤ 1 :=
  Finset.card_le_one.mpr fun x hx y hy => Fin.ext ((hmem x hx).trans (hmem y hy).symm)

theorem card_le_one_of_edge {I S : Finset (Fin 121)} (hI : IsIndepSet G121 I) (hS : S ⊆ I)
    {a b : Nat} (hab : ud11AdjNat a b = true)
    (hmem : ∀ x ∈ S, x.val = a ∨ x.val = b) : S.card ≤ 1 := by
  refine Finset.card_le_one.mpr fun x hx y hy => ?_
  rcases hmem x hx with hxa | hxb <;> rcases hmem y hy with hya | hyb
  · exact Fin.ext (hxa.trans hya.symm)
  · exact False.elim (indep_not_both_adj hI hab (hS hx) (hS hy) hxa hyb)
  · exact False.elim (indep_not_both_adj hI hab (hS hy) (hS hx) hya hxb)
  · exact Fin.ext (hxb.trans hyb.symm)

theorem card_le_one_of_tri {I S : Finset (Fin 121)} (hI : IsIndepSet G121 I) (hS : S ⊆ I)
    {a b c : Nat} (hab : ud11AdjNat a b = true) (hac : ud11AdjNat a c = true)
    (hbc : ud11AdjNat b c = true)
    (hmem : ∀ x ∈ S, x.val = a ∨ x.val = b ∨ x.val = c) : S.card ≤ 1 := by
  refine Finset.card_le_one.mpr fun x hx y hy => ?_
  rcases hmem x hx with hxa | hxb | hxc <;> rcases hmem y hy with hya | hyb | hyc
  · exact Fin.ext (hxa.trans hya.symm)
  · exact False.elim (indep_not_both_adj hI hab (hS hx) (hS hy) hxa hyb)
  · exact False.elim (indep_not_both_adj hI hac (hS hx) (hS hy) hxa hyc)
  · exact False.elim (indep_not_both_adj hI hab (hS hy) (hS hx) hya hxb)
  · exact Fin.ext (hxb.trans hyb.symm)
  · exact False.elim (indep_not_both_adj hI hbc (hS hx) (hS hy) hxb hyc)
  · exact False.elim (indep_not_both_adj hI hac (hS hy) (hS hx) hya hxc)
  · exact False.elim (indep_not_both_adj hI hbc (hS hy) (hS hx) hyb hxc)
  · exact Fin.ext (hxc.trans hyc.symm)

theorem ud11CoverItem_card_le_bound (it : UD11CoverItem) (hvalid : it.valid = true)
    (I : Finset (Fin 121)) (hI : IsIndepSet G121 I) :
    (I.filter fun x : Fin 121 => it.has x.val = true).card ≤ it.bound := by
  cases it with
  | s1 a =>
    refine card_le_one_of_val_eq (a := a) fun x hx => ?_
    have h := (mem_filter.mp hx).2
    simp only [UD11CoverItem.has, Nat.beq_eq] at h
    exact h
  | edge a b =>
    simp only [UD11CoverItem.valid] at hvalid
    refine card_le_one_of_edge hI (fun _ hx => (mem_filter.mp hx).1) hvalid fun x hx => ?_
    have h := (mem_filter.mp hx).2
    simp only [UD11CoverItem.has, Bool.or_eq_true, Nat.beq_eq] at h
    exact h
  | tri a b c =>
    simp only [UD11CoverItem.valid, Bool.and_eq_true] at hvalid
    rcases hvalid with ⟨⟨hab, hac⟩, hbc⟩
    refine card_le_one_of_tri hI (fun _ hx => (mem_filter.mp hx).1) hab hac hbc fun x hx => ?_
    have h := (mem_filter.mp hx).2
    simp only [UD11CoverItem.has, Bool.or_eq_true, Nat.beq_eq] at h
    rcases h with (hxa | hxb) | hxc
    · exact Or.inl hxa
    · exact Or.inr (Or.inl hxb)
    · exact Or.inr (Or.inr hxc)
  | moser a u v b1 c1 b2 c2 =>
    simp only [UD11CoverItem.valid, Bool.and_eq_true] at hvalid
    rcases hvalid with
      ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hab1, hac1⟩, hab2⟩, hac2⟩, hub1⟩, huc1⟩, hb1c1⟩, hvb2⟩, hvc2⟩, hb2c2⟩, huv⟩
    set S := I.filter fun x : Fin 121 =>
      (UD11CoverItem.moser a u v b1 c1 b2 c2).has x.val = true
    have hS : S ⊆ I := fun _ hx => (mem_filter.mp hx).1
    change S.card ≤ 2
    by_cases ha : ∃ x₀ ∈ S, x₀.val = a
    · obtain ⟨x₀, hx₀S, hx₀a⟩ := ha
      rw [card_eq_filter_add_filter_not S (fun x : Fin 121 => x.val = a)]
      have h1 : (S.filter fun x : Fin 121 => x.val = a).card ≤ 1 :=
        card_le_one_of_val_eq fun x hx => (mem_filter.mp hx).2
      have h2 : (S.filter fun x : Fin 121 => ¬ x.val = a).card ≤ 1 := by
        refine card_le_one_of_edge hI (fun _ hx => hS (mem_filter.mp hx).1) huv fun x hx => ?_
        have hxS : x ∈ S := (mem_filter.mp hx).1
        have hxne : x.val ≠ a := (mem_filter.mp hx).2
        have hhas := (mem_filter.mp hxS).2
        simp only [UD11CoverItem.has, Bool.or_eq_true, Nat.beq_eq] at hhas
        rcases hhas with (((((hxa | hxu) | hxv) | hxb1) | hxc1) | hxb2) | hxc2
        · exact absurd hxa hxne
        · exact Or.inl hxu
        · exact Or.inr hxv
        · exact False.elim (indep_not_both_adj hI hab1 (hS hx₀S) (hS hxS) hx₀a hxb1)
        · exact False.elim (indep_not_both_adj hI hac1 (hS hx₀S) (hS hxS) hx₀a hxc1)
        · exact False.elim (indep_not_both_adj hI hab2 (hS hx₀S) (hS hxS) hx₀a hxb2)
        · exact False.elim (indep_not_both_adj hI hac2 (hS hx₀S) (hS hxS) hx₀a hxc2)
      omega
    · rw [card_eq_filter_add_filter_not S (fun x : Fin 121 =>
          x.val = u ∨ x.val = b1 ∨ x.val = c1)]
      have h1 : (S.filter fun x : Fin 121 => x.val = u ∨ x.val = b1 ∨ x.val = c1).card ≤ 1 :=
        card_le_one_of_tri hI (fun _ hx => hS (mem_filter.mp hx).1) hub1 huc1 hb1c1
          fun x hx => (mem_filter.mp hx).2
      have h2 : (S.filter fun x : Fin 121 => ¬ (x.val = u ∨ x.val = b1 ∨ x.val = c1)).card ≤ 1 := by
        refine card_le_one_of_tri hI (fun _ hx => hS (mem_filter.mp hx).1) hvb2 hvc2 hb2c2
          fun x hx => ?_
        have hxS : x ∈ S := (mem_filter.mp hx).1
        have hxnot : ¬ (x.val = u ∨ x.val = b1 ∨ x.val = c1) := (mem_filter.mp hx).2
        have hhas := (mem_filter.mp hxS).2
        simp only [UD11CoverItem.has, Bool.or_eq_true, Nat.beq_eq] at hhas
        rcases hhas with (((((hxa | hxu) | hxv) | hxb1) | hxc1) | hxb2) | hxc2
        · exact absurd ⟨x, hxS, hxa⟩ ha
        · exact absurd (Or.inl hxu) hxnot
        · exact Or.inl hxv
        · exact absurd (Or.inr (Or.inl hxb1)) hxnot
        · exact absurd (Or.inr (Or.inr hxc1)) hxnot
        · exact Or.inr (Or.inl hxb2)
        · exact Or.inr (Or.inr hxc2)
      omega

theorem card_le_sumBounds_of_covered : ∀ (items : List UD11CoverItem),
    allItemsValid items = true →
    ∀ (I : Finset (Fin 121)), IsIndepSet G121 I →
    (∀ x ∈ I, anyItemHas x.val items = true) →
    I.card ≤ sumBounds items
  | [], _, I, _, hcov => by
    rcases I.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
    · simp [sumBounds]
    · have h := hcov x hx
      simp [anyItemHas] at h
  | it :: rest, hvalid, I, hI, hcov => by
    simp only [allItemsValid, Bool.and_eq_true] at hvalid
    rw [card_eq_filter_add_filter_not I (fun x : Fin 121 => it.has x.val = true)]
    have hS : (I.filter fun x : Fin 121 => it.has x.val = true).card ≤ it.bound :=
      ud11CoverItem_card_le_bound it hvalid.1 I hI
    have hR : (I.filter fun x : Fin 121 => ¬ it.has x.val = true).card ≤ sumBounds rest := by
      refine card_le_sumBounds_of_covered rest hvalid.2 _
        (hI.subset fun _ hx => (mem_filter.mp hx).1) ?_
      intro x hx
      have hxI : x ∈ I := (mem_filter.mp hx).1
      have hfalse : it.has x.val = false := Bool.eq_false_iff.mpr (mem_filter.mp hx).2
      have h := hcov x hxI
      simp only [anyItemHas, hfalse, Bool.false_or] at h
      exact h
    simp only [sumBounds]
    omega

/-- Unconditional soundness of the pure-kernel `UD11BoundTree` verifier (including
`x ↦ -x` reflection symmetry breaking at `reflBranch` nodes). -/
theorem checkUD11Bound_sound (tree : UD11BoundTree) :
    ∀ (cand : List Nat) (budget : Nat),
      checkUD11Bound tree cand budget = true →
      ∀ (I : Finset (Fin 121)), IsIndepSet G121 I → (∀ x ∈ I, x.val ∈ cand) →
      I.card ≤ budget := by
  induction tree with
  | cover items =>
    intro cand budget hcheck I hI hsub
    simp only [checkUD11Bound, Bool.and_eq_true, Nat.ble_eq] at hcheck
    rcases hcheck with ⟨⟨hle, hval⟩, hcov⟩
    have hcovI : ∀ x ∈ I, anyItemHas x.val items = true := fun x hx =>
      allCovered_mem hcov x.val (hsub x hx)
    have hcard := card_le_sumBounds_of_covered items hval I hI hcovI
    omega
  | branch v withV withoutV ihWith ihWithout =>
    intro cand budget hcheck I hI hsub
    simp only [checkUD11Bound, Bool.and_eq_true, Nat.ble_eq] at hcheck
    rcases hcheck with ⟨⟨hb1, hWith⟩, hWithout⟩
    by_cases hv : ∃ x ∈ I, x.val = v
    · obtain ⟨x₀, hx₀I, hx₀v⟩ := hv
      have hsub' : ∀ x ∈ I.erase x₀, x.val ∈ filterWith v cand := by
        intro x hx
        rw [mem_erase] at hx
        refine mem_filterWith (hsub x hx.2) (fun h => hx.1 (Fin.ext (h.trans hx₀v.symm))) ?_
        cases hadj : ud11AdjNat v x.val with
        | false => rfl
        | true =>
          exfalso
          rw [← hx₀v] at hadj
          exact hI hx₀I hx.2 ((ud11AdjNat_G121_iff x₀ x).mp hadj)
      have hrec := ihWith (filterWith v cand) (budget - 1) hWith
        (I.erase x₀) (hI.subset (Finset.erase_subset x₀ I)) hsub'
      have her := Finset.card_erase_of_mem hx₀I
      have hpos : 1 ≤ I.card := Finset.card_pos.mpr ⟨x₀, hx₀I⟩
      omega
    · have hsub' : ∀ x ∈ I, x.val ∈ filterWithout v cand := fun x hx =>
        mem_filterWithout (hsub x hx) (fun h => hv ⟨x, hx, h⟩)
      exact ihWithout (filterWithout v cand) budget hWithout I hI hsub'
  | reflBranch v withV withoutV ihWith ihWithout =>
    intro cand budget hcheck I hI hsub
    simp only [checkUD11Bound, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at hcheck
    rcases hcheck with ⟨⟨⟨⟨hb1, hvlt⟩, hinv⟩, hWith⟩, hWithout⟩
    by_cases hv : ∃ x ∈ I, x.val = v
    · obtain ⟨x₀, hx₀I, hx₀v⟩ := hv
      have hsub' : ∀ x ∈ I.erase x₀, x.val ∈ filterWith v cand := by
        intro x hx
        rw [mem_erase] at hx
        refine mem_filterWith (hsub x hx.2) (fun h => hx.1 (Fin.ext (h.trans hx₀v.symm))) ?_
        cases hadj : ud11AdjNat v x.val with
        | false => rfl
        | true =>
          exfalso
          rw [← hx₀v] at hadj
          exact hI hx₀I hx.2 ((ud11AdjNat_G121_iff x₀ x).mp hadj)
      have hrec := ihWith (filterWith v cand) (budget - 1) hWith
        (I.erase x₀) (hI.subset (Finset.erase_subset x₀ I)) hsub'
      have her := Finset.card_erase_of_mem hx₀I
      have hpos : 1 ≤ I.card := Finset.card_pos.mpr ⟨x₀, hx₀I⟩
      omega
    · by_cases hrv : ∃ x ∈ I, x.val = ud11ReflNat v
      · obtain ⟨x₀, hx₀I, hx₀rv⟩ := hrv
        let I' : Finset (Fin 121) := I.image ud11ReflFin
        have hI'_card : I'.card = I.card := Finset.card_image_of_injective I ud11ReflFin_inj
        have hI'_indep : IsIndepSet G121 I' := ud11ReflFin_indep hI
        have hI'_sub : ∀ y ∈ I', y.val ∈ cand := by
          intro y hy
          rw [mem_image] at hy
          obtain ⟨x, hx, rfl⟩ := hy
          exact allReflClosed_mem hinv x.val (hsub x hx)
        let y₀ : Fin 121 := ud11ReflFin x₀
        have hy₀I' : y₀ ∈ I' := mem_image.mpr ⟨x₀, hx₀I, rfl⟩
        have hy₀v : y₀.val = v := by
          have hvfin : x₀ = ud11ReflFin ⟨v, hvlt⟩ := Fin.ext hx₀rv
          have heq : y₀ = ⟨v, hvlt⟩ := by
            dsimp only [y₀]
            rw [hvfin, ud11ReflFin_invol]
          exact congrArg Fin.val heq
        have hsub' : ∀ y ∈ I'.erase y₀, y.val ∈ filterWith v cand := by
          intro y hy
          rw [mem_erase] at hy
          refine mem_filterWith (hI'_sub y hy.2) (fun h => hy.1 (Fin.ext (h.trans hy₀v.symm))) ?_
          cases hadj : ud11AdjNat v y.val with
          | false => rfl
          | true =>
            exfalso
            rw [← hy₀v] at hadj
            exact hI'_indep hy₀I' hy.2 ((ud11AdjNat_G121_iff y₀ y).mp hadj)
        have hrec := ihWith (filterWith v cand) (budget - 1) hWith
          (I'.erase y₀) (hI'_indep.subset (Finset.erase_subset y₀ I')) hsub'
        have her := Finset.card_erase_of_mem hy₀I'
        have hpos : 1 ≤ I'.card := Finset.card_pos.mpr ⟨y₀, hy₀I'⟩
        omega
      · have hsub' : ∀ x ∈ I, x.val ∈ filterWithoutPair v (ud11ReflNat v) cand := fun x hx =>
          mem_filterWithoutPair (hsub x hx) (fun h => hv ⟨x, hx, h⟩) (fun h => hrv ⟨x, hx, h⟩)
        exact ihWithout (filterWithoutPair v (ud11ReflNat v) cand) budget hWithout I hI hsub'

/-! ## 3. `SO₂(𝔽₁₁)` Shell Rotation and `α(UD(𝔽₁₁²)) ≤ 28` -/

theorem cmul11_zero_right (u : ZMod 11 × ZMod 11) : cmul11 u 0 = 0 := by
  ext <;> simp [cmul11]

theorem cmul11_sub (u v w : ZMod 11 × ZMod 11) :
    cmul11 u (v - w) = cmul11 u v - cmul11 u w := by
  ext <;> simp only [cmul11, Prod.fst_sub, Prod.snd_sub] <;> ring

theorem cmul11_assoc (u v w : ZMod 11 × ZMod 11) :
    cmul11 (cmul11 u v) w = cmul11 u (cmul11 v w) := by
  ext <;> simp only [cmul11] <;> ring

theorem cmul11_cinv11_self (u : ZMod 11 × ZMod 11) (hu : norm11 u ≠ 0) :
    cmul11 (cinv11 u) u = (1, 0) := by
  have h := cmul11_cinv11_left u (1, 0) hu
  rwa [cmul11_one] at h

theorem ud11_shell_case_bound
    (r : ZMod 11) (hr0 : r ≠ 0) (forbid : List (ZMod 11))
    (cand : List Nat) (tree : UD11BoundTree)
    (htree : checkUD11Bound tree cand 26 = true)
    (hcand : ∀ (x y : ZMod 11),
      (x, y) ≠ 0 → (x, y) ≠ normShellRep11 r →
      norm11 (x, y) ≠ 1 →
      norm11 ((x, y) - normShellRep11 r) ≠ 1 →
      norm11 (x, y) ∉ forbid →
      memNat (11 * x.val + y.val) cand = true)
    (I : Finset (ZMod 11 × ZMod 11)) (hI : IsIndepSet UD11 I)
    (h0 : (0 : ZMod 11 × ZMod 11) ∈ I)
    (hforbid : ∀ p ∈ I, norm11 p ∉ forbid)
    (hhas : ∃ p₀ ∈ I, norm11 p₀ = r) :
    I.card ≤ 28 := by
  obtain ⟨p₀, hp₀I, hp₀⟩ := hhas
  let q : ZMod 11 × ZMod 11 := normShellRep11 r
  have hq : norm11 q = r := norm11_normShellRep11 r hr0
  have hp₀_norm : norm11 p₀ ≠ 0 := hp₀.symm ▸ hr0
  let w : ZMod 11 × ZMod 11 := cmul11 q (cinv11 p₀)
  have hw_norm : norm11 w = 1 := by
    dsimp only [w]
    rw [norm11_cmul, hq, norm11_cinv11 p₀ hp₀_norm, hp₀, mul_inv_cancel₀ hr0]
  have hw0 : norm11 w ≠ 0 := by rw [hw_norm]; decide
  have hR_inj : Function.Injective (cmul11 w) := by
    intro u v h
    have := congrArg (cmul11 (cinv11 w)) h
    rwa [cmul11_cinv11_left w u hw0, cmul11_cinv11_left w v hw0] at this
  have hR_norm : ∀ u : ZMod 11 × ZMod 11, norm11 (cmul11 w u) = norm11 u := fun u => by
    rw [norm11_cmul, hw_norm, one_mul]
  let I'' : Finset (ZMod 11 × ZMod 11) := I.image (cmul11 w)
  have hI''_card : I''.card = I.card := Finset.card_image_of_injective I hR_inj
  have hI''_indep : IsIndepSet UD11 I'' := by
    intro x hx y hy hadj
    rw [mem_image] at hx hy
    obtain ⟨a, ha, rfl⟩ := hx
    obtain ⟨b, hb, rfl⟩ := hy
    change norm11 (cmul11 w a - cmul11 w b) = 1 at hadj
    rw [← cmul11_sub, hR_norm] at hadj
    exact hI ha hb hadj
  have h0'' : (0 : ZMod 11 × ZMod 11) ∈ I'' := mem_image.mpr ⟨0, h0, cmul11_zero_right w⟩
  have hq'' : q ∈ I'' := mem_image.mpr ⟨p₀, hp₀I, by
    dsimp only [w]
    rw [cmul11_assoc, cmul11_cinv11_self p₀ hp₀_norm, cmul11_one]⟩
  have hq_ne_0 : q ≠ 0 := fun h => hr0 (by rw [← hq, h]; simp [norm11])
  have hforbid'' : ∀ p ∈ I'', norm11 p ∉ forbid := by
    intro p hp
    rw [mem_image] at hp
    obtain ⟨a, ha, rfl⟩ := hp
    rw [hR_norm]
    exact hforbid a ha
  have hq_er0 : q ∈ I''.erase 0 := mem_erase.mpr ⟨hq_ne_0, hq''⟩
  let J : Finset (Fin 121) := ((I''.erase 0).erase q).image fin121EquivV11.symm
  have h1 : (I''.erase 0).card = I''.card - 1 := Finset.card_erase_of_mem h0''
  have h2 : ((I''.erase 0).erase q).card = (I''.erase 0).card - 1 :=
    Finset.card_erase_of_mem hq_er0
  have hpos1 : 1 ≤ (I''.erase 0).card := Finset.card_pos.mpr ⟨q, hq_er0⟩
  have hJ_card : J.card = I.card - 2 := by
    rw [Finset.card_image_of_injective _ fin121EquivV11.symm.injective, h2, h1, hI''_card]
    omega
  have hJ_indep : IsIndepSet G121 J := by
    intro x hx y hy hadj
    rw [mem_image] at hx hy
    obtain ⟨a, ha, rfl⟩ := hx
    obtain ⟨b, hb, rfl⟩ := hy
    have hadj' : UD11.Adj a b := by simpa [G121] using hadj
    exact hI''_indep (mem_of_mem_erase (mem_of_mem_erase ha))
      (mem_of_mem_erase (mem_of_mem_erase hb)) hadj'
  have hJ_sub : ∀ x ∈ J, x.val ∈ cand := by
    intro x hx
    rw [mem_image] at hx
    obtain ⟨a, ha, rfl⟩ := hx
    have ha_neq : a ≠ q := (mem_erase.mp ha).1
    have ha_er0 : a ∈ I''.erase 0 := (mem_erase.mp ha).2
    have ha_ne0 : a ≠ 0 := (mem_erase.mp ha_er0).1
    have ha_I'' : a ∈ I'' := (mem_erase.mp ha_er0).2
    have hna1 : norm11 a ≠ 1 := fun h1' => by
      have hadj : UD11.Adj a 0 := by change norm11 (a - 0) = 1; simpa using h1'
      exact hI''_indep ha_I'' h0'' hadj
    have hnaq1 : norm11 (a - q) ≠ 1 := fun h1' => hI''_indep ha_I'' hq'' h1'
    rcases a with ⟨ax, ay⟩
    exact memNat_eq_true.mp (hcand ax ay ha_ne0 ha_neq hna1 hnaq1 (hforbid'' (ax, ay) ha_I''))
  have hbound := checkUD11Bound_sound tree cand 26 htree J hJ_indep hJ_sub
  omega

theorem ud11Cand_r5_cov : ∀ (x y : ZMod 11),
    (x, y) ≠ 0 → (x, y) ≠ normShellRep11 5 →
    norm11 (x, y) ≠ 1 →
    norm11 ((x, y) - normShellRep11 5) ≠ 1 →
    norm11 (x, y) ∉ ([] : List (ZMod 11)) →
    memNat (11 * x.val + y.val) ud11Cand_r5 = true := by decide

theorem ud11Cand_r9_cov : ∀ (x y : ZMod 11),
    (x, y) ≠ 0 → (x, y) ≠ normShellRep11 9 →
    norm11 (x, y) ≠ 1 →
    norm11 ((x, y) - normShellRep11 9) ≠ 1 →
    norm11 (x, y) ∉ ([5] : List (ZMod 11)) →
    memNat (11 * x.val + y.val) ud11Cand_r9 = true := by decide

theorem ud11Cand_r6_cov : ∀ (x y : ZMod 11),
    (x, y) ≠ 0 → (x, y) ≠ normShellRep11 6 →
    norm11 (x, y) ≠ 1 →
    norm11 ((x, y) - normShellRep11 6) ≠ 1 →
    norm11 (x, y) ∉ ([5, 9] : List (ZMod 11)) →
    memNat (11 * x.val + y.val) ud11Cand_r6 = true := by decide

theorem ud11Cand_r10_cov : ∀ (x y : ZMod 11),
    (x, y) ≠ 0 → (x, y) ≠ normShellRep11 10 →
    norm11 (x, y) ≠ 1 →
    norm11 ((x, y) - normShellRep11 10) ≠ 1 →
    norm11 (x, y) ∉ ([5, 9, 6] : List (ZMod 11)) →
    memNat (11 * x.val + y.val) ud11Cand_r10 = true := by decide

theorem ud11Cand_r4_cov : ∀ (x y : ZMod 11),
    (x, y) ≠ 0 → (x, y) ≠ normShellRep11 4 →
    norm11 (x, y) ≠ 1 →
    norm11 ((x, y) - normShellRep11 4) ≠ 1 →
    norm11 (x, y) ∉ ([5, 9, 6, 10] : List (ZMod 11)) →
    memNat (11 * x.val + y.val) ud11Cand_r4 = true := by decide

theorem ud11Cand_r2_cov : ∀ (x y : ZMod 11),
    (x, y) ≠ 0 → (x, y) ≠ normShellRep11 2 →
    norm11 (x, y) ≠ 1 →
    norm11 ((x, y) - normShellRep11 2) ≠ 1 →
    norm11 (x, y) ∉ ([5, 9, 6, 10, 4] : List (ZMod 11)) →
    memNat (11 * x.val + y.val) ud11Cand_r2 = true := by decide

theorem ud11Cand_r3_cov : ∀ (x y : ZMod 11),
    (x, y) ≠ 0 → (x, y) ≠ normShellRep11 3 →
    norm11 (x, y) ≠ 1 →
    norm11 ((x, y) - normShellRep11 3) ≠ 1 →
    norm11 (x, y) ∉ ([5, 9, 6, 10, 4, 2] : List (ZMod 11)) →
    memNat (11 * x.val + y.val) ud11Cand_r3 = true := by decide

theorem ud11Cand_r7_cov : ∀ (x y : ZMod 11),
    (x, y) ≠ 0 → (x, y) ≠ normShellRep11 7 →
    norm11 (x, y) ≠ 1 →
    norm11 ((x, y) - normShellRep11 7) ≠ 1 →
    norm11 (x, y) ∉ ([5, 9, 6, 10, 4, 2, 3] : List (ZMod 11)) →
    memNat (11 * x.val + y.val) ud11Cand_r7 = true := by decide

theorem ud11Cand_r8_cov : ∀ (x y : ZMod 11),
    (x, y) ≠ 0 → (x, y) ≠ normShellRep11 8 →
    norm11 (x, y) ≠ 1 →
    norm11 ((x, y) - normShellRep11 8) ≠ 1 →
    norm11 (x, y) ∉ ([5, 9, 6, 10, 4, 2, 3, 7] : List (ZMod 11)) →
    memNat (11 * x.val + y.val) ud11Cand_r8 = true := by decide

theorem zmod11_eq_zero_of_ne_nonzero (r : ZMod 11)
    (h1 : r ≠ 1) (h2 : r ≠ 2) (h3 : r ≠ 3) (h4 : r ≠ 4) (h5 : r ≠ 5)
    (h6 : r ≠ 6) (h7 : r ≠ 7) (h8 : r ≠ 8) (h9 : r ≠ 9) (h10 : r ≠ 10) : r = 0 := by
  fin_cases r <;> first | rfl | contradiction

/-- Every independent set of `UD(𝔽₁₁²)` has cardinality at most `28`. -/
theorem ud11_alpha_le_28 (I : Finset (ZMod 11 × ZMod 11)) (hI : IsIndepSet UD11 I) :
    I.card ≤ 28 := by
  rcases I.eq_empty_or_nonempty with rfl | ⟨u₀, hu₀⟩
  · simp
  · let I' : Finset (ZMod 11 × ZMod 11) := I.image fun p => p - u₀
    have hI'_card : I'.card = I.card := Finset.card_image_of_injective I sub_left_injective
    have h0_mem : (0 : ZMod 11 × ZMod 11) ∈ I' := mem_image.mpr ⟨u₀, hu₀, sub_self u₀⟩
    have hI'_indep : IsIndepSet UD11 I' := by
      intro x hx y hy hadj
      rw [mem_image] at hx hy
      obtain ⟨a, ha, rfl⟩ := hx
      obtain ⟨b, hb, rfl⟩ := hy
      have hsub : (a - u₀) - (b - u₀) = a - b := by abel
      change norm11 ((a - u₀) - (b - u₀)) = 1 at hadj
      rw [hsub] at hadj
      exact hI ha hb hadj
    rw [← hI'_card]
    by_cases h5 : ∃ p ∈ I', norm11 p = 5
    · exact ud11_shell_case_bound 5 (by decide) [] ud11Cand_r5 ud11Tree_r5
        check_ud11Tree_r5 ud11Cand_r5_cov I' hI'_indep h0_mem
        (fun _ _ hmem => absurd hmem List.not_mem_nil) h5
    · have hn5 : ∀ p ∈ I', norm11 p ≠ 5 := fun p hp h => h5 ⟨p, hp, h⟩
      by_cases h9 : ∃ p ∈ I', norm11 p = 9
      · exact ud11_shell_case_bound 9 (by decide) [5] ud11Cand_r9 ud11Tree_r9
          check_ud11Tree_r9 ud11Cand_r9_cov I' hI'_indep h0_mem
          (fun p hp hmem => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
            exact hn5 p hp hmem) h9
      · have hn9 : ∀ p ∈ I', norm11 p ≠ 9 := fun p hp h => h9 ⟨p, hp, h⟩
        by_cases h6 : ∃ p ∈ I', norm11 p = 6
        · exact ud11_shell_case_bound 6 (by decide) [5, 9] ud11Cand_r6 ud11Tree_r6
            check_ud11Tree_r6 ud11Cand_r6_cov I' hI'_indep h0_mem
            (fun p hp hmem => by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
              rcases hmem with h | h
              · exact hn5 p hp h
              · exact hn9 p hp h) h6
        · have hn6 : ∀ p ∈ I', norm11 p ≠ 6 := fun p hp h => h6 ⟨p, hp, h⟩
          by_cases h10 : ∃ p ∈ I', norm11 p = 10
          · exact ud11_shell_case_bound 10 (by decide) [5, 9, 6] ud11Cand_r10 ud11Tree_r10
              check_ud11Tree_r10 ud11Cand_r10_cov I' hI'_indep h0_mem
              (fun p hp hmem => by
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
                rcases hmem with h | h | h
                · exact hn5 p hp h
                · exact hn9 p hp h
                · exact hn6 p hp h) h10
          · have hn10 : ∀ p ∈ I', norm11 p ≠ 10 := fun p hp h => h10 ⟨p, hp, h⟩
            by_cases h4 : ∃ p ∈ I', norm11 p = 4
            · exact ud11_shell_case_bound 4 (by decide) [5, 9, 6, 10] ud11Cand_r4 ud11Tree_r4
                check_ud11Tree_r4 ud11Cand_r4_cov I' hI'_indep h0_mem
                (fun p hp hmem => by
                  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
                  rcases hmem with h | h | h | h
                  · exact hn5 p hp h
                  · exact hn9 p hp h
                  · exact hn6 p hp h
                  · exact hn10 p hp h) h4
            · have hn4 : ∀ p ∈ I', norm11 p ≠ 4 := fun p hp h => h4 ⟨p, hp, h⟩
              by_cases h2 : ∃ p ∈ I', norm11 p = 2
              · exact ud11_shell_case_bound 2 (by decide) [5, 9, 6, 10, 4] ud11Cand_r2 ud11Tree_r2
                  check_ud11Tree_r2 ud11Cand_r2_cov I' hI'_indep h0_mem
                  (fun p hp hmem => by
                    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
                    rcases hmem with h | h | h | h | h
                    · exact hn5 p hp h
                    · exact hn9 p hp h
                    · exact hn6 p hp h
                    · exact hn10 p hp h
                    · exact hn4 p hp h) h2
              · have hn2 : ∀ p ∈ I', norm11 p ≠ 2 := fun p hp h => h2 ⟨p, hp, h⟩
                by_cases h3 : ∃ p ∈ I', norm11 p = 3
                · exact ud11_shell_case_bound 3 (by decide) [5, 9, 6, 10, 4, 2]
                    ud11Cand_r3 ud11Tree_r3 check_ud11Tree_r3 ud11Cand_r3_cov I' hI'_indep h0_mem
                    (fun p hp hmem => by
                      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
                      rcases hmem with h | h | h | h | h | h
                      · exact hn5 p hp h
                      · exact hn9 p hp h
                      · exact hn6 p hp h
                      · exact hn10 p hp h
                      · exact hn4 p hp h
                      · exact hn2 p hp h) h3
                · have hn3 : ∀ p ∈ I', norm11 p ≠ 3 := fun p hp h => h3 ⟨p, hp, h⟩
                  by_cases h7 : ∃ p ∈ I', norm11 p = 7
                  · exact ud11_shell_case_bound 7 (by decide) [5, 9, 6, 10, 4, 2, 3]
                      ud11Cand_r7 ud11Tree_r7 check_ud11Tree_r7 ud11Cand_r7_cov I' hI'_indep h0_mem
                      (fun p hp hmem => by
                        simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
                        rcases hmem with h | h | h | h | h | h | h
                        · exact hn5 p hp h
                        · exact hn9 p hp h
                        · exact hn6 p hp h
                        · exact hn10 p hp h
                        · exact hn4 p hp h
                        · exact hn2 p hp h
                        · exact hn3 p hp h) h7
                  · have hn7 : ∀ p ∈ I', norm11 p ≠ 7 := fun p hp h => h7 ⟨p, hp, h⟩
                    by_cases h8 : ∃ p ∈ I', norm11 p = 8
                    · exact ud11_shell_case_bound 8 (by decide) [5, 9, 6, 10, 4, 2, 3, 7]
                        ud11Cand_r8 ud11Tree_r8 check_ud11Tree_r8 ud11Cand_r8_cov I' hI'_indep
                        h0_mem
                        (fun p hp hmem => by
                          simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
                          rcases hmem with h | h | h | h | h | h | h | h
                          · exact hn5 p hp h
                          · exact hn9 p hp h
                          · exact hn6 p hp h
                          · exact hn10 p hp h
                          · exact hn4 p hp h
                          · exact hn2 p hp h
                          · exact hn3 p hp h
                          · exact hn7 p hp h) h8
                    · have hn8 : ∀ p ∈ I', norm11 p ≠ 8 := fun p hp h => h8 ⟨p, hp, h⟩
                      have h0_only : ∀ p ∈ I', p = 0 := by
                        intro p hp
                        have hn1 : norm11 p ≠ 1 := fun h1 => by
                          have hadj : UD11.Adj p 0 := by
                            change norm11 (p - 0) = 1; simpa using h1
                          exact hI'_indep hp h0_mem hadj
                        exact (norm11_eq_zero_iff p).mp
                          (zmod11_eq_zero_of_ne_nonzero (norm11 p) hn1 (hn2 p hp) (hn3 p hp)
                            (hn4 p hp) (hn5 p hp) (hn6 p hp) (hn7 p hp) (hn8 p hp)
                            (hn9 p hp) (hn10 p hp))
                      have hle1 : I'.card ≤ 1 :=
                        Finset.card_le_one.mpr fun a ha b hb =>
                          (h0_only a ha).trans (h0_only b hb).symm
                      omega

/-! ## 4. Exact `121`-Translate Primal Fractional Coloring and Compared Theorem `C71` -/

/-- Translate of the `28`-vertex independent set `ud11Witness28` by `t ∈ 𝔽₁₁²`. -/
def ud11Shift (t : ZMod 11 × ZMod 11) : Finset (ZMod 11 × ZMod 11) :=
  ud11Witness28.image fun p => p + t

theorem ud11Shift_indep (t : ZMod 11 × ZMod 11) : IsIndepSet UD11 (ud11Shift t) := by
  intro x hx y hy hadj
  unfold ud11Shift at hx hy
  rw [mem_image] at hx hy
  obtain ⟨a, ha, rfl⟩ := hx
  obtain ⟨b, hb, rfl⟩ := hy
  change norm11 ((a + t) - (b + t)) = 1 at hadj
  have hsub : (a + t) - (b + t) = a - b := by abel
  rw [hsub] at hadj
  exact ud11_witness_28_indep.1 ha hb hadj

theorem mem_ud11Shift_iff (t v : ZMod 11 × ZMod 11) :
    v ∈ ud11Shift t ↔ v - t ∈ ud11Witness28 := by
  simp only [ud11Shift, mem_image]
  constructor
  · rintro ⟨p, hp, rfl⟩
    have : p + t - t = p := by abel
    rwa [this]
  · intro hv
    exact ⟨v - t, hv, by abel⟩

theorem ud11Shift_cover_card (v : ZMod 11 × ZMod 11) :
    (Finset.univ.filter fun t : ZMod 11 × ZMod 11 => v ∈ ud11Shift t).card = 28 := by
  have hbij :
      (Finset.univ.filter fun t : ZMod 11 × ZMod 11 => v ∈ ud11Shift t).card =
      ud11Witness28.card := by
    refine Finset.card_bij (fun t _ => v - t) ?_ ?_ ?_
    · intro t ht
      rw [mem_filter] at ht
      exact (mem_ud11Shift_iff t v).mp ht.2
    · intro t₁ _ t₂ _ heq
      have h := congrArg (fun x => v - x) heq
      simpa using h
    · intro p hp
      refine ⟨v - p, mem_filter.mpr ⟨mem_univ _, ?_⟩, by abel⟩
      rw [mem_ud11Shift_iff]
      have : v - (v - p) = p := by abel
      rwa [this]
  rw [hbij, ud11_witness_28_indep.2]

/-- Explicit `121`-translate primal fractional coloring of `UD(𝔽₁₁²)` of total weight `121 / 28`. -/
def ud11FractionalColoring : FractionalColoring UD11 where
  numSets := 121
  sets i := ud11Shift (fin121EquivV11 i)
  weight _ := (1 : ℚ) / 28
  nonneg _ := by norm_num
  indep i := ud11Shift_indep (fin121EquivV11 i)
  covers v := by
    have heq :
        (∑ i : Fin 121, if v ∈ ud11Shift (fin121EquivV11 i) then (1 : ℚ) / 28 else 0) =
        ∑ t : ZMod 11 × ZMod 11, if v ∈ ud11Shift t then (1 : ℚ) / 28 else 0 :=
      Fintype.sum_equiv fin121EquivV11 _ _ (fun _ => rfl)
    have hfilt :
        (∑ t : ZMod 11 × ZMod 11, if v ∈ ud11Shift t then (1 : ℚ) / 28 else 0) =
        ∑ t : ZMod 11 × ZMod 11,
          if t ∈ Finset.univ.filter (fun t : ZMod 11 × ZMod 11 => v ∈ ud11Shift t)
          then (1 : ℚ) / 28 else 0 := by
      refine Finset.sum_congr rfl fun t _ => ?_
      simp only [mem_filter, mem_univ, true_and]
    rw [heq, hfilt, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul,
      ud11Shift_cover_card v]
    norm_num

theorem ud11FractionalColoring_totalWeight :
    ud11FractionalColoring.totalWeight = 121 / 28 := by
  change (∑ _ : Fin 121, (1 : ℚ) / 28) = 121 / 28
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  norm_num

/-- Exact fractional chromatic number `χ_f(UD(𝔽₁₁²)) = 121 / 28`. -/
theorem ud11_chi_f_exact : HasFractionalChromaticNumber UD11 (121 / 28) := by
  refine hasFractionalChromaticNumber_of_primal_dual ud11FractionalColoring
    ud11FractionalColoring_totalWeight
    (FractionalClique.ofUniformAlpha 28 (by decide) ud11_alpha_le_28) ?_
  rw [FractionalClique.ofUniformAlpha_totalWeight]
  have h121 : Fintype.card (ZMod 11 × ZMod 11) = 121 := by
    simp [Fintype.card_prod, ZMod.card]
  rw [h121]
  norm_num

/-- **Exact Independence Number and Fractional Chromatic Number of `UD(𝔽₁₁²)`:**
Establishes exact `α(UD(𝔽₁₁²)) = 28` (via a pure-kernel `148`-leaf Moser+triangle branch-and-bound
certificate across all `9` nonzero non-unit `SO₂(𝔽₁₁)` norm shells together with the explicit
`28`-vertex witness), exact `χ_f(UD(𝔽₁₁²)) = 121 / 28` (matching `121`-translate primal coloring
and uniform dual bound), and `χ_f(UD(𝔽₁₁²)) = 121 / 28 > 4`. -/
theorem ud11_alpha_28_and_chi_f_exact :
    (∀ I : Finset (ZMod 11 × ZMod 11), IsIndepSet (UDPrimeGraph 11) I → I.card ≤ 28) ∧
    (∃ I : Finset (ZMod 11 × ZMod 11), IsIndepSet (UDPrimeGraph 11) I ∧ I.card = 28) ∧
    HasFractionalChromaticNumber (UDPrimeGraph 11) (121 / 28) ∧
    ((4 : ℚ) < 121 / 28) := by
  rw [UDPrimeGraph_11_eq]
  exact ⟨ud11_alpha_le_28, ⟨ud11Witness28, ud11_witness_28_indep⟩, ud11_chi_f_exact, by norm_num⟩

end UD11Exact

end HadwigerNelson
