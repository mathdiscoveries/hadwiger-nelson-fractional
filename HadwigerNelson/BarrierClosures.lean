/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import HadwigerNelson.Basic
public import HadwigerNelson.FiniteFieldUD19
public import HadwigerNelson.ExtremalBarriers
public import HadwigerNelson.SpindleTreeTorus
public import HadwigerNelson.PalomarDefs
public import HadwigerNelson.PalomarBridge

public import Mathlib.Tactic.Choose

/-!
# Torus Quotient Fractional Covers, `UD(𝔽₁₉²)` Witness, and Mod-49 Quotient Classification

Pure-kernel Lean 4 (`0 sorry`, `0 native_decide`, standard axioms only) proofs of:

1. **Universal odd-multiple-of-3 torus cover (`scomb_torus_odd_mult3_ub`):**
   For every odd multiple of `3` (`3 ∣ m`, `m % 2 = 1`) and every diamond-cap attachment `caps`,
   combining the `m²` translates of the interior even subgrid `G_m` (weight `1 / D`) with the
   three `torusC1` classes (weight `(D - a) / D`) yields an explicit `FractionalColoring` of
   `SCombTorusGraph m k caps` of total weight `(7m² + 18m - 9) / (2m² + 4m - 2)` (attaining
   `180 / 49` at `m = 9`).
2. **Universal Moser-spindle lower bound (`scomb_torus_ge_seven_halves_of_cap`):**
   For every `m ≥ 3` and any `SCombTorusGraph m k caps` carrying at least one diamond cap `j₀`,
   every fractional coloring has total weight at least `7 / 2` (yielding exact `χ_f = 7 / 2`
   whenever `6 ∣ m`, every cap joins a diamond-step pair via `scomb_torus_div6_le_seven_halves`,
   and at least one diamond cap is attached).
3. **`UD(𝔽₁₉²)` 76-point witness & `19 / 4` upper bound (`ud19_witness_76_and_chi_f_le_19_4`):**
   Explicit 76-vertex independent set `S₁₉ = {(x, y) | x + y ∈ {0, 3, 8, 11}}` in `UD(𝔽₁₉²)` and
   its `(19 : 4)`-fold fractional coloring certifying `χ_f(UD(𝔽₁₉²)) ≤ 19 / 4`.
4. **Complete mod-49 order-7 quotient classification (`mod49_quot_blowup_classification`,
   `mod49_quot_exceptional_iso_q10`, `mod49_quot_all_alpha_98_and_chi_f_exact`):**
   Across all `8` directions `d : Option (ZMod 7)` of `ℙ¹(𝔽₇)`, the `4` directions
   `d ∈ {some 2, some 3, some 4, some 5}` are exact `56`-regular `7`-blowups of `UD(𝔽₇²)` and
   the remaining `4` directions `d ∈ {none, some 0, some 1, some 6}` are `44`-regular and
   explicitly `SO₂(ℤ/49ℤ)`-isomorphic to `Q_{1,0}` (`d = none`); all `8` quotients have exact
   independence number `α(Q_d) = 98` and exact fractional chromatic number `χ_f(Q_d) = 7 / 2`.
5. **Exact mod-5 and mod-4 torus theorems (`torus_mod5_alpha_and_scomb_chi_f_exact`,
   `torus_mod4_alpha_and_even_four_colorable`):**
   Row-counting proofs of `α(T / 5T) = 7` (`χ_f(T / 5T) = 25 / 7`, and
   `χ_f(𝒮_comb(T / 5T)) = 25 / 7` whenever every cap joins a diamond-step pair) and
   `α(T / 4T) = 4` (`χ_f(𝒮_comb(T / 4T)) = 4` for arbitrary caps), together with an explicit
   proper `4`-coloring of `SCombTorusGraph m k caps` for every even `m` (`2 ∣ m`) and arbitrary
   caps.

Generated and checked by AI systems.
-/

@[expose] public section

namespace HadwigerNelson

open Finset

/-! ## 1. Torus Translation Helpers and Shared Finite-Sum Lemmas -/

section TorusShiftHelpers

theorem mod_add_k_shift {m a b c k : ℕ} (h : (a + k) % m = b) :
    ((a + c) % m + k) % m = (b + c) % m := by
  rw [Nat.mod_add_mod, show a + c + k = (a + k) + c by omega,
    ← Nat.mod_add_mod (a + k) m c, h]

theorem isTorusUnitStep_symm {m : ℕ} {p q : Fin m × Fin m}
    (h : isTorusUnitStep m p q) : isTorusUnitStep m q p := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inr (Or.inl ⟨h1, h2.symm⟩)
  · exact Or.inl ⟨h1, h2.symm⟩
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h1.symm, h2⟩)))
  · exact Or.inr (Or.inr (Or.inl ⟨h1.symm, h2⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h1, h2⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, h2⟩))))

theorem nat_succ_mod_ne_self {m x : ℕ} (hm : 2 ≤ m) (hx : x < m) : (x + 1) % m ≠ x := by
  intro h
  by_cases hlt : x + 1 < m
  · rw [Nat.mod_eq_of_lt hlt] at h; omega
  · have heq : x + 1 = m := by omega
    rw [heq, Nat.mod_self] at h
    omega

theorem ne_of_isTorusUnitStep {m : ℕ} (hm : 2 ≤ m) {p q : Fin m × Fin m}
    (h : isTorusUnitStep m p q) : p ≠ q := by
  rintro rfl
  rcases h with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨h1, _⟩ | ⟨h1, _⟩
  · exact nat_succ_mod_ne_self hm p.1.isLt h1
  · exact nat_succ_mod_ne_self hm p.1.isLt h1
  · exact nat_succ_mod_ne_self hm p.2.isLt h2
  · exact nat_succ_mod_ne_self hm p.2.isLt h2
  · exact nat_succ_mod_ne_self hm p.1.isLt h1
  · exact nat_succ_mod_ne_self hm p.1.isLt h1

/-- Periodic translation `p + t (mod m)` on `Fin m × Fin m`. -/
def torusShift {m : ℕ} (hm : 0 < m) (t p : Fin m × Fin m) : Fin m × Fin m :=
  (⟨(p.1.val + t.1.val) % m, Nat.mod_lt _ hm⟩,
   ⟨(p.2.val + t.2.val) % m, Nat.mod_lt _ hm⟩)

/-- Inverse periodic translation `p - t (mod m)` on `Fin m × Fin m`. -/
def torusUnshift {m : ℕ} (hm : 0 < m) (t p : Fin m × Fin m) : Fin m × Fin m :=
  (⟨(p.1.val + (m - t.1.val)) % m, Nat.mod_lt _ hm⟩,
   ⟨(p.2.val + (m - t.2.val)) % m, Nat.mod_lt _ hm⟩)

theorem torusUnshift_invol {m : ℕ} (hm : 0 < m) (t u : Fin m × Fin m) :
    torusUnshift hm (torusUnshift hm t u) u = t := by
  have h1 : ∀ x y : ℕ, x < m → y < m → (x + (m - (x + (m - y)) % m)) % m = y := by
    intro x y hx hy
    by_cases hle : y ≤ x
    · have hsub : (x + (m - y)) % m = x - y := by
        rw [show x + (m - y) = (x - y) + m by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega)]
      rw [hsub, show x + (m - (x - y)) = y + m by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt hy]
    · have hsub : (x + (m - y)) % m = x + (m - y) := Nat.mod_eq_of_lt (by omega)
      rw [hsub, show x + (m - (x + (m - y))) = y by omega, Nat.mod_eq_of_lt hy]
  exact Prod.ext
    (Fin.ext (h1 u.1.val t.1.val u.1.isLt t.1.isLt))
    (Fin.ext (h1 u.2.val t.2.val u.2.isLt t.2.isLt))

theorem torusUnshift_shift_comm {m : ℕ} (hm : 0 < m) (t δ u : Fin m × Fin m) :
    torusUnshift hm t (torusShift hm δ u) = torusShift hm δ (torusUnshift hm t u) := by
  apply Prod.ext <;> apply Fin.ext <;> simp only [torusUnshift, torusShift]
  · rw [Nat.mod_add_mod,
      show u.1.val + δ.1.val + (m - t.1.val) = u.1.val + (m - t.1.val) + δ.1.val by omega,
      ← Nat.mod_add_mod]
  · rw [Nat.mod_add_mod,
      show u.2.val + δ.2.val + (m - t.2.val) = u.2.val + (m - t.2.val) + δ.2.val by omega,
      ← Nat.mod_add_mod]

theorem isTorusUnitStep_unshift {m : ℕ} (hm : 0 < m) (t : Fin m × Fin m) {p q : Fin m × Fin m}
    (h : isTorusUnitStep m p q) :
    isTorusUnitStep m (torusUnshift hm t p) (torusUnshift hm t q) := by
  dsimp only [isTorusUnitStep, torusUnshift]
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inl ⟨mod_add_k_shift h1, by rw [h2]⟩
  · exact Or.inr (Or.inl ⟨mod_add_k_shift h1, by rw [h2]⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨by rw [h1], mod_add_k_shift h2⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by rw [h1], mod_add_k_shift h2⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨mod_add_k_shift h1, mod_add_k_shift h2⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨mod_add_k_shift h1, mod_add_k_shift h2⟩))))

theorem isTorusDiamondStep_unshift {m : ℕ} (hm : 0 < m) (t : Fin m × Fin m) {p q : Fin m × Fin m}
    (h : isTorusDiamondStep m p q) :
    isTorusDiamondStep m (torusUnshift hm t p) (torusUnshift hm t q) := by
  simp only [torusUnshift]
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inl ⟨mod_add_k_shift h1, mod_add_k_shift h2⟩
  · exact Or.inr (Or.inl ⟨mod_add_k_shift h1, mod_add_k_shift h2⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨mod_add_k_shift h1, mod_add_k_shift h2⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨mod_add_k_shift h1, mod_add_k_shift h2⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨mod_add_k_shift h1, mod_add_k_shift h2⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨mod_add_k_shift h1, mod_add_k_shift h2⟩))))

theorem div_mod_unique {m q₁ r₁ q₂ r₂ : ℕ} (hr₁ : r₁ < m) (hr₂ : r₂ < m)
    (heq : q₁ * m + r₁ = q₂ * m + r₂) : q₁ = q₂ ∧ r₁ = r₂ := by
  have hq : q₁ = q₂ := by
    rcases lt_trichotomy q₁ q₂ with hlt | rfl | hgt
    · have hmul : (q₁ + 1) * m ≤ q₂ * m := Nat.mul_le_mul_right m hlt
      rw [Nat.add_mul, Nat.one_mul] at hmul; omega
    · rfl
    · have hmul : (q₂ + 1) * m ≤ q₁ * m := Nat.mul_le_mul_right m hgt
      rw [Nat.add_mul, Nat.one_mul] at hmul; omega
  exact ⟨hq, by subst hq; omega⟩

theorem prod_idx_lt_sq {m : ℕ} (t : Fin m × Fin m) : t.1.val * m + t.2.val < m * m := by
  have h1 : (t.1.val + 1) * m ≤ m * m := Nat.mul_le_mul_right m t.1.isLt
  rw [Nat.add_mul, Nat.one_mul] at h1
  have h2 := t.2.isLt
  omega

theorem sum_fin_mm_add3 {α : Type*} [AddCommMonoid α] {m : ℕ} (hm : 0 < m)
    (f : Fin (m * m + 3) → α)
    (g : Fin m × Fin m → α) (c : Fin 3 → α)
    (hg : ∀ t : Fin m × Fin m,
      f ⟨t.1.val * m + t.2.val, Nat.lt_trans (prod_idx_lt_sq t) (by omega)⟩ = g t)
    (hc : ∀ j : Fin 3, f ⟨m * m + j.val, by have := j.isLt; omega⟩ = c j) :
    ∑ i : Fin (m * m + 3), f i = (∑ t : Fin m × Fin m, g t) + (∑ j : Fin 3, c j) := by
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun i : Fin (m * m + 3) => i.val < m * m)]
  congr 1
  · symm
    refine Finset.sum_bij
      (fun (t : Fin m × Fin m) _ =>
        ⟨t.1.val * m + t.2.val, Nat.lt_trans (prod_idx_lt_sq t) (by omega)⟩)
      ?_ ?_ ?_ ?_
    · intro t _
      exact mem_filter.mpr ⟨mem_univ _, prod_idx_lt_sq t⟩
    · intro t₁ _ t₂ _ heq
      have hv : t₁.1.val * m + t₁.2.val = t₂.1.val * m + t₂.2.val := congrArg Fin.val heq
      obtain ⟨h1, h2⟩ := div_mod_unique t₁.2.isLt t₂.2.isLt hv
      exact Prod.ext (Fin.ext h1) (Fin.ext h2)
    · intro i hi
      have hlt : i.val < m * m := (mem_filter.mp hi).2
      have hdm : m * (i.val / m) + i.val % m = i.val := Nat.div_add_mod i.val m
      have hq : i.val / m < m := by
        by_contra hge
        push Not at hge
        have hmul : m * m ≤ m * (i.val / m) := Nat.mul_le_mul_left m hge
        omega
      have hr : i.val % m < m := Nat.mod_lt _ hm
      refine ⟨(⟨i.val / m, hq⟩, ⟨i.val % m, hr⟩), mem_univ _, Fin.ext ?_⟩
      dsimp only
      rw [mul_comm]
      exact hdm
    · intro t _
      exact (hg t).symm
  · symm
    refine Finset.sum_bij
      (fun (j : Fin 3) _ => ⟨m * m + j.val, by have := j.isLt; omega⟩)
      ?_ ?_ ?_ ?_
    · intro j _
      exact mem_filter.mpr ⟨mem_univ _, by dsimp only; omega⟩
    · intro j₁ _ j₂ _ heq
      have hv : m * m + j₁.val = m * m + j₂.val := congrArg Fin.val heq
      exact Fin.ext (by omega)
    · intro i hi
      have hge : ¬ i.val < m * m := (mem_filter.mp hi).2
      have hilt := i.isLt
      refine ⟨⟨i.val - m * m, by omega⟩, mem_univ _, Fin.ext ?_⟩
      dsimp only; omega
    · intro j _
      exact (hc j).symm

private theorem fin3_eq_cases (c : Fin 3) : c = 0 ∨ c = 1 ∨ c = 2 := by
  revert c; decide

theorem sum_fin3_eq_ite (c₀ : Fin 3) (w : ℚ) :
    (∑ col : Fin 3, if col = c₀ then w else 0) = w := by
  rw [Fin.sum_univ_three]
  fin_cases c₀ <;> simp

private def inlWeight {α β : Type*} (c : ℚ) : α ⊕ β → ℚ
  | .inl _ => c
  | .inr _ => 0

private theorem sum_inl_const {α β : Type*} [Fintype α] [DecidableEq α] [DecidableEq β]
    (S : Finset (α ⊕ β)) (c : ℚ) :
    (∑ v ∈ S, inlWeight c v) =
      ((Finset.univ.filter fun a : α => Sum.inl a ∈ S).card : ℚ) * c := by
  rw [← Finset.sum_filter_add_sum_filter_not S
    (fun v : α ⊕ β => (match v with | .inl _ => true | .inr _ => false) = true)]
  have hzero :
      (∑ v ∈ S.filter (fun v : α ⊕ β =>
        ¬ (match v with | .inl _ => true | .inr _ => false) = true),
        inlWeight c v) = 0 := by
    refine Finset.sum_eq_zero fun v hv => ?_
    have hnot := (mem_filter.mp hv).2
    cases v with
    | inl _ => exact absurd rfl hnot
    | inr _ => rfl
  rw [hzero, add_zero]
  have hbij :
      (∑ v ∈ S.filter (fun v : α ⊕ β =>
        (match v with | .inl _ => true | .inr _ => false) = true),
        inlWeight c v) =
      ∑ _a ∈ Finset.univ.filter (fun a : α => Sum.inl a ∈ S), c := by
    symm
    refine Finset.sum_bij (fun a _ => Sum.inl a) ?_ ?_ ?_ ?_
    · intro a ha
      exact mem_filter.mpr ⟨(mem_filter.mp ha).2, rfl⟩
    · intro a₁ _ a₂ _ h
      exact Sum.inl.inj h
    · intro v hv
      rcases mem_filter.mp hv with ⟨hvS, hleft⟩
      cases v with
      | inl a => exact ⟨a, mem_filter.mpr ⟨mem_univ _, hvS⟩, rfl⟩
      | inr _ => exact absurd hleft Bool.false_ne_true
    · intro _ _
      rfl
  rw [hbij, Finset.sum_const, nsmul_eq_mul]

end TorusShiftHelpers

/-! ## 2. Infinite Odd-Multiple-of-3 Torus Cover and Universal `7 / 2` Lower Bound -/

section OddMult3TorusCover

theorem mod_three_of_dvd3 {m a b : ℕ} (h3 : 3 ∣ m) (h : a % m = b) : a % 3 = b % 3 := by
  obtain ⟨q, rfl⟩ := h3
  have hd : 3 * (q * (a / (3 * q))) + b = a := by
    rw [← mul_assoc, ← h]
    exact Nat.div_add_mod a (3 * q)
  omega

theorem torusUnitStep_c1_ne_of_dvd3 {m : ℕ} (h3 : 3 ∣ m) {p q : Fin m × Fin m}
    (h : isTorusUnitStep m p q) : torusC1 p ≠ torusC1 q := by
  intro heq
  have hv := congrArg Fin.val heq
  simp only [torusC1] at hv
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have := mod_three_of_dvd3 h3 h1; omega
  · have := mod_three_of_dvd3 h3 h1; omega
  · have := mod_three_of_dvd3 h3 h2; omega
  · have := mod_three_of_dvd3 h3 h2; omega
  · have ha := mod_three_of_dvd3 h3 h1; have hb := mod_three_of_dvd3 h3 h2; omega
  · have ha := mod_three_of_dvd3 h3 h1; have hb := mod_three_of_dvd3 h3 h2; omega

theorem torusDiamondStep_c1_eq_of_dvd3 {m : ℕ} (h3 : 3 ∣ m) {p q : Fin m × Fin m}
    (h : isTorusDiamondStep m p q) : torusC1 p = torusC1 q := by
  apply Fin.ext
  simp only [torusC1]
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have ha := mod_three_of_dvd3 h3 h1; have hb := mod_three_of_dvd3 h3 h2; omega
  · have ha := mod_three_of_dvd3 h3 h1; have hb := mod_three_of_dvd3 h3 h2; omega
  · have ha := mod_three_of_dvd3 h3 h1; have hb := mod_three_of_dvd3 h3 h2; omega
  · have ha := mod_three_of_dvd3 h3 h1; have hb := mod_three_of_dvd3 h3 h2; omega
  · have ha := mod_three_of_dvd3 h3 h1; have hb := mod_three_of_dvd3 h3 h2; omega
  · have ha := mod_three_of_dvd3 h3 h1; have hb := mod_three_of_dvd3 h3 h2; omega

/-- Interior even subgrid `G_m = {(2i, 2j) : 0 ≤ i, j < (m - 1) / 2}` in `T / mT`. -/
def torusEvenGrid (m : ℕ) : Finset (Fin m × Fin m) :=
  Finset.univ.filter fun p : Fin m × Fin m =>
    p.1.val % 2 = 0 ∧ p.1.val + 1 < m ∧ p.2.val % 2 = 0 ∧ p.2.val + 1 < m

theorem torusEvenGrid_card {m r : ℕ} (hm : m = 2 * r + 1) :
    (torusEvenGrid m).card = r * r := by
  have hbij : (Finset.univ : Finset (Fin r × Fin r)).card = (torusEvenGrid m).card := by
    refine Finset.card_bij
      (fun (ij : Fin r × Fin r) _ =>
        (⟨2 * ij.1.val, by have := ij.1.isLt; omega⟩,
         ⟨2 * ij.2.val, by have := ij.2.isLt; omega⟩))
      ?_ ?_ ?_
    · intro ij _
      have h1 := ij.1.isLt; have h2 := ij.2.isLt
      exact mem_filter.mpr ⟨mem_univ _, by dsimp only; omega, by dsimp only; omega,
        by dsimp only; omega, by dsimp only; omega⟩
    · intro ij₁ _ ij₂ _ heq
      have h1 : 2 * ij₁.1.val = 2 * ij₂.1.val := congrArg (fun p => p.1.val) heq
      have h2 : 2 * ij₁.2.val = 2 * ij₂.2.val := congrArg (fun p => p.2.val) heq
      exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
    · intro p hp
      rcases (mem_filter.mp hp).2 with ⟨h1e, h1lt, h2e, h2lt⟩
      refine ⟨(⟨p.1.val / 2, by omega⟩, ⟨p.2.val / 2, by omega⟩), mem_univ _, ?_⟩
      exact Prod.ext (Fin.ext (by dsimp only; omega)) (Fin.ext (by dsimp only; omega))
  rw [← hbij, Finset.card_univ, Fintype.card_prod, Fintype.card_fin]

/-- Translate `S_t = G_m + t` of the interior even subgrid on `T / mT`. -/
def torusEvenShift {m : ℕ} (hm : 0 < m) (t : Fin m × Fin m) : Finset (Fin m × Fin m) :=
  Finset.univ.filter fun p : Fin m × Fin m => torusUnshift hm t p ∈ torusEvenGrid m

theorem torusEvenShift_avoids_unit_and_diamond {m : ℕ} (hm : 0 < m) (t : Fin m × Fin m)
    {p q : Fin m × Fin m} (hp : p ∈ torusEvenShift hm t) (hq : q ∈ torusEvenShift hm t) :
    ¬ isTorusUnitStep m p q ∧ ¬ isTorusDiamondStep m p q := by
  have hp' := (mem_filter.mp (mem_filter.mp hp).2).2
  have hq' := (mem_filter.mp (mem_filter.mp hq).2).2
  have havoid := torus_odd_grid_avoids_unit_and_diamond
    hp'.1 hp'.2.1 hp'.2.2.1 hp'.2.2.2 hq'.1 hq'.2.1 hq'.2.2.1 hq'.2.2.2
  exact ⟨fun hu => havoid.1 (isTorusUnitStep_unshift hm t hu),
    fun hd => havoid.2 (isTorusDiamondStep_unshift hm t hd)⟩

theorem torusEvenShift_cover_card {m : ℕ} (hm : 0 < m) (u : Fin m × Fin m) :
    (Finset.univ.filter fun t : Fin m × Fin m => u ∈ torusEvenShift hm t).card =
      (torusEvenGrid m).card := by
  refine Finset.card_bij (fun t _ => torusUnshift hm t u) ?_ ?_ ?_
  · intro t ht
    exact (mem_filter.mp (mem_filter.mp ht).2).2
  · intro t₁ _ t₂ _ heq
    have := congrArg (fun x => torusUnshift hm x u) heq
    rwa [torusUnshift_invol, torusUnshift_invol] at this
  · intro q hq
    refine ⟨torusUnshift hm q u, ?_, torusUnshift_invol hm q u⟩
    refine mem_filter.mpr ⟨mem_univ _, mem_filter.mpr ⟨mem_univ _, ?_⟩⟩
    rwa [torusUnshift_invol]

/-- **Universal Odd-Multiple-of-3 Torus Cover:**
For every odd multiple of `3` (`3 ∣ m`, `m % 2 = 1`) and every diamond-cap attachment `caps`,
`SCombTorusGraph m k caps` admits an explicit fractional coloring of total weight
`(7m² + 18m - 9) / (2m² + 4m - 2)` (strictly `< 15 / 4` for `m ≥ 9`, attaining `180 / 49`
at `m = 9`). -/
theorem scomb_torus_odd_mult3_ub {m k : ℕ} (h3 : 3 ∣ m) (hodd : m % 2 = 1)
    (caps : Fin k → (Fin m × Fin m) × (Fin m × Fin m))
    (hcaps : ∀ j : Fin k, isTorusDiamondStep m (caps j).1 (caps j).2) :
    ∃ fc : FractionalColoring (SCombTorusGraph m k caps),
      fc.totalWeight =
        (7 * (m : ℚ) ^ 2 + 18 * (m : ℚ) - 9) / (2 * (m : ℚ) ^ 2 + 4 * (m : ℚ) - 2) := by
  have hm_ge3 : 3 ≤ m := by
    obtain ⟨q, rfl⟩ := h3
    omega
  have hm_pos : 0 < m := by omega
  let r : ℕ := (m - 1) / 2
  have hmr : m = 2 * r + 1 := by omega
  let a : ℕ := r * r
  have ha_grid : (torusEvenGrid m).card = a := torusEvenGrid_card hmr
  have hmm : m * m = 4 * a + 4 * r + 1 := by
    rw [hmr]; dsimp only [a]; ring
  let D : ℕ := m * m - 2 * a
  let h : ℕ := D - a
  have hD_eq : D = 2 * a + 4 * r + 1 := by dsimp only [D]; omega
  have hh_eq : h = a + 4 * r + 1 := by dsimp only [h]; omega
  have hD_pos : 0 < D := by omega
  have hha : h + a = D := by omega
  have ha_le_D : a ≤ D := by omega
  -- Per-cap shift partition `onlyU`, `onlyD`, `neither = Nf ⊔ Ng`
  let onlyU : Fin k → Finset (Fin m × Fin m) := fun j =>
    Finset.univ.filter fun t => (caps j).1 ∈ torusEvenShift hm_pos t
  let onlyD : Fin k → Finset (Fin m × Fin m) := fun j =>
    Finset.univ.filter fun t => (caps j).2 ∈ torusEvenShift hm_pos t
  let neither : Fin k → Finset (Fin m × Fin m) := fun j =>
    Finset.univ \ (onlyU j ∪ onlyD j)
  have hdisj_UD : ∀ j : Fin k, Disjoint (onlyU j) (onlyD j) := by
    intro j
    rw [Finset.disjoint_left]
    intro t htU htD
    exact (torusEvenShift_avoids_unit_and_diamond hm_pos t
      (mem_filter.mp htU).2 (mem_filter.mp htD).2).2 (hcaps j)
  have hcard_U : ∀ j : Fin k, (onlyU j).card = a := fun j => by
    rw [torusEvenShift_cover_card, ha_grid]
  have hcard_D : ∀ j : Fin k, (onlyD j).card = a := fun j => by
    rw [torusEvenShift_cover_card, ha_grid]
  have hcard_N : ∀ j : Fin k, (neither j).card = D := by
    intro j
    dsimp only [neither]
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
      Fintype.card_prod, Fintype.card_fin, Finset.card_union_of_disjoint (hdisj_UD j),
      hcard_U j, hcard_D j]
    dsimp only [D]; omega
  have hex_Nf : ∀ j : Fin k, ∃ s : Finset (Fin m × Fin m), s ⊆ neither j ∧ s.card = a := by
    intro j
    exact Finset.exists_subset_card_eq (by rw [hcard_N j]; exact ha_le_D)
  choose Nf hNf_sub hNf_card using hex_Nf
  let Ng : Fin k → Finset (Fin m × Fin m) := fun j => neither j \ Nf j
  have hNg_sub : ∀ j : Fin k, Ng j ⊆ neither j := fun j => by
    intro t ht; exact (Finset.mem_sdiff.mp ht).1
  have hNg_card : ∀ j : Fin k, (Ng j).card = h := by
    intro j
    dsimp only [Ng]
    rw [Finset.card_sdiff_of_subset (hNf_sub j), hcard_N j, hNf_card j]
  -- Two non-`torusC1` base classes for each cap
  let c1 : Fin k → Fin 3 := fun j => ⟨((torusC1 (caps j).1).val + 1) % 3, by omega⟩
  let c2 : Fin k → Fin 3 := fun j => ⟨((torusC1 (caps j).1).val + 2) % 3, by omega⟩
  have hc1_ne : ∀ j : Fin k, c1 j ≠ torusC1 (caps j).1 := by
    intro j heq
    have hv := congrArg Fin.val heq
    have hlt := (torusC1 (caps j).1).isLt
    dsimp only [c1] at hv; omega
  have hc2_ne : ∀ j : Fin k, c2 j ≠ torusC1 (caps j).1 := by
    intro j heq
    have hv := congrArg Fin.val heq
    have hlt := (torusC1 (caps j).1).isLt
    dsimp only [c2] at hv; omega
  have hc1_ne_c2 : ∀ j : Fin k, c1 j ≠ c2 j := by
    intro j heq
    have hv := congrArg Fin.val heq
    have hlt := (torusC1 (caps j).1).isLt
    dsimp only [c1, c2] at hv; omega
  -- Explicit family of `m * m + 3` independent sets
  let shiftSet : (Fin m × Fin m) → Finset ((Fin m × Fin m) ⊕ (Fin k × Fin 3)) := fun t =>
    @Finset.filter _ (fun v =>
      match v with
      | .inl p => p ∈ torusEvenShift hm_pos t
      | .inr (j, c) =>
          match c.val with
          | 0 => t ∈ onlyD j
          | 1 => t ∈ Nf j
          | _ => t ∈ onlyU j ∨ t ∈ Ng j) (Classical.decPred _) Finset.univ
  let colSet : Fin 3 → Finset ((Fin m × Fin m) ⊕ (Fin k × Fin 3)) := fun col =>
    @Finset.filter _ (fun v =>
      match v with
      | .inl p => torusC1 p = col
      | .inr (j, c) =>
          match c.val with
          | 0 => col = c1 j
          | 1 => col = c2 j
          | _ => False) (Classical.decPred _) Finset.univ
  have hshift_indep : ∀ t : Fin m × Fin m, IsIndepSet (SCombTorusGraph m k caps) (shiftSet t) := by
    intro t u hu v hv hadj
    have hrel : spindleExtendAdj (SimpleGraph.fromRel (isTorusUnitStep m)) caps u v := by
      rcases hadj.2 with h1 | h1
      · exact h1
      · exact spindleExtendAdj_symm h1
    have hu' := hu; simp only [shiftSet, mem_filter, mem_univ, true_and] at hu'
    have hv' := hv; simp only [shiftSet, mem_filter, mem_univ, true_and] at hv'
    have hnotN_U : ∀ j, t ∈ onlyU j → t ∉ neither j := fun j htU htN =>
      (Finset.mem_sdiff.mp htN).2 (Finset.mem_union_left _ htU)
    have hnotN_D : ∀ j, t ∈ onlyD j → t ∉ neither j := fun j htD htN =>
      (Finset.mem_sdiff.mp htN).2 (Finset.mem_union_right _ htD)
    cases u with
    | inl p =>
      cases v with
      | inl q =>
        have hstep : isTorusUnitStep m p q := by
          rcases hrel.2 with h1 | h1
          · exact h1
          · exact isTorusUnitStep_symm h1
        exact (torusEvenShift_avoids_unit_and_diamond hm_pos t hu' hv').1 hstep
      | inr jc =>
        rcases jc with ⟨j, c⟩
        dsimp only [spindleExtendAdj] at hrel
        rcases hrel with ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl⟩
        · change (caps j).1 ∈ torusEvenShift hm_pos t at hu'
          change t ∈ onlyD j at hv'
          have htU : t ∈ onlyU j := mem_filter.mpr ⟨mem_univ _, hu'⟩
          exact Finset.disjoint_left.mp (hdisj_UD j) htU hv'
        · change (caps j).1 ∈ torusEvenShift hm_pos t at hu'
          change t ∈ Nf j at hv'
          have htU : t ∈ onlyU j := mem_filter.mpr ⟨mem_univ _, hu'⟩
          exact hnotN_U j htU (hNf_sub j hv')
        · change (caps j).2 ∈ torusEvenShift hm_pos t at hu'
          change t ∈ onlyU j ∨ t ∈ Ng j at hv'
          have htD : t ∈ onlyD j := mem_filter.mpr ⟨mem_univ _, hu'⟩
          rcases hv' with htU | htNg
          · exact Finset.disjoint_left.mp (hdisj_UD j) htU htD
          · exact hnotN_D j htD (hNg_sub j htNg)
    | inr jc =>
      rcases jc with ⟨j, c⟩
      cases v with
      | inl p =>
        dsimp only [spindleExtendAdj] at hrel
        rcases hrel with ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl⟩
        · change t ∈ onlyD j at hu'
          change (caps j).1 ∈ torusEvenShift hm_pos t at hv'
          have htU : t ∈ onlyU j := mem_filter.mpr ⟨mem_univ _, hv'⟩
          exact Finset.disjoint_left.mp (hdisj_UD j) htU hu'
        · change t ∈ Nf j at hu'
          change (caps j).1 ∈ torusEvenShift hm_pos t at hv'
          have htU : t ∈ onlyU j := mem_filter.mpr ⟨mem_univ _, hv'⟩
          exact hnotN_U j htU (hNf_sub j hu')
        · change t ∈ onlyU j ∨ t ∈ Ng j at hu'
          change (caps j).2 ∈ torusEvenShift hm_pos t at hv'
          have htD : t ∈ onlyD j := mem_filter.mpr ⟨mem_univ _, hv'⟩
          rcases hu' with htU | htNg
          · exact Finset.disjoint_left.mp (hdisj_UD j) htU htD
          · exact hnotN_D j htD (hNg_sub j htNg)
      | inr jc' =>
        rcases jc' with ⟨j', c'⟩
        dsimp only [spindleExtendAdj] at hrel
        rcases hrel with ⟨rfl, hne⟩
        rcases fin3_eq_cases c with rfl | rfl | rfl <;>
          rcases fin3_eq_cases c' with rfl | rfl | rfl
        · exact absurd rfl hne
        · change t ∈ onlyD j at hu'; change t ∈ Nf j at hv'
          exact hnotN_D j hu' (hNf_sub j hv')
        · change t ∈ onlyD j at hu'; change t ∈ onlyU j ∨ t ∈ Ng j at hv'
          rcases hv' with htU | htNg
          · exact Finset.disjoint_left.mp (hdisj_UD j) htU hu'
          · exact hnotN_D j hu' (hNg_sub j htNg)
        · change t ∈ Nf j at hu'; change t ∈ onlyD j at hv'
          exact hnotN_D j hv' (hNf_sub j hu')
        · exact absurd rfl hne
        · change t ∈ Nf j at hu'; change t ∈ onlyU j ∨ t ∈ Ng j at hv'
          rcases hv' with htU | htNg
          · exact hnotN_U j htU (hNf_sub j hu')
          · exact (Finset.mem_sdiff.mp htNg).2 hu'
        · change t ∈ onlyU j ∨ t ∈ Ng j at hu'; change t ∈ onlyD j at hv'
          rcases hu' with htU | htNg
          · exact Finset.disjoint_left.mp (hdisj_UD j) htU hv'
          · exact hnotN_D j hv' (hNg_sub j htNg)
        · change t ∈ onlyU j ∨ t ∈ Ng j at hu'; change t ∈ Nf j at hv'
          rcases hu' with htU | htNg
          · exact hnotN_U j htU (hNf_sub j hv')
          · exact (Finset.mem_sdiff.mp htNg).2 hv'
        · exact absurd rfl hne
  have hcol_indep : ∀ col : Fin 3, IsIndepSet (SCombTorusGraph m k caps) (colSet col) := by
    intro col u hu v hv hadj
    have hrel : spindleExtendAdj (SimpleGraph.fromRel (isTorusUnitStep m)) caps u v := by
      rcases hadj.2 with h1 | h1
      · exact h1
      · exact spindleExtendAdj_symm h1
    have hu' := hu; simp only [colSet, mem_filter, mem_univ, true_and] at hu'
    have hv' := hv; simp only [colSet, mem_filter, mem_univ, true_and] at hv'
    cases u with
    | inl p =>
      cases v with
      | inl q =>
        have hstep : isTorusUnitStep m p q := by
          rcases hrel.2 with h1 | h1
          · exact h1
          · exact isTorusUnitStep_symm h1
        change torusC1 p = col at hu'; change torusC1 q = col at hv'
        exact torusUnitStep_c1_ne_of_dvd3 h3 hstep (hu'.trans hv'.symm)
      | inr jc =>
        rcases jc with ⟨j, c⟩
        dsimp only [spindleExtendAdj] at hrel
        rcases hrel with ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl⟩
        · change torusC1 (caps j).1 = col at hu'; change col = c1 j at hv'
          exact hc1_ne j (hv'.symm.trans hu'.symm)
        · change torusC1 (caps j).1 = col at hu'; change col = c2 j at hv'
          exact hc2_ne j (hv'.symm.trans hu'.symm)
        · exact hv'
    | inr jc =>
      rcases jc with ⟨j, c⟩
      cases v with
      | inl p =>
        dsimp only [spindleExtendAdj] at hrel
        rcases hrel with ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl⟩
        · change col = c1 j at hu'; change torusC1 (caps j).1 = col at hv'
          exact hc1_ne j (hu'.symm.trans hv'.symm)
        · change col = c2 j at hu'; change torusC1 (caps j).1 = col at hv'
          exact hc2_ne j (hu'.symm.trans hv'.symm)
        · exact hu'
      | inr jc' =>
        rcases jc' with ⟨j', c'⟩
        dsimp only [spindleExtendAdj] at hrel
        rcases hrel with ⟨rfl, hne⟩
        rcases fin3_eq_cases c with rfl | rfl | rfl <;>
          rcases fin3_eq_cases c' with rfl | rfl | rfl
        · exact absurd rfl hne
        · change col = c1 j at hu'; change col = c2 j at hv'
          exact hc1_ne_c2 j (hu'.symm.trans hv')
        · exact hv'
        · change col = c2 j at hu'; change col = c1 j at hv'
          exact hc1_ne_c2 j (hv'.symm.trans hu')
        · exact absurd rfl hne
        · exact hv'
        · exact hu'
        · exact hu'
        · exact absurd rfl hne
  let decodeShift (i : Fin (m * m + 3)) (hi : i.val < m * m) : Fin m × Fin m :=
    (⟨i.val / m, by
        have hdm := Nat.div_add_mod i.val m
        by_contra hge; push Not at hge
        have hmul := Nat.mul_le_mul_left m hge
        omega⟩,
     ⟨i.val % m, Nat.mod_lt _ hm_pos⟩)
  have hdecode_eq : ∀ t : Fin m × Fin m,
      decodeShift
        ⟨t.1.val * m + t.2.val, Nat.lt_trans (prod_idx_lt_sq t) (by omega)⟩
        (prod_idx_lt_sq t) = t := by
    intro t
    dsimp only [decodeShift]
    have hdm : m * ((t.1.val * m + t.2.val) / m) + (t.1.val * m + t.2.val) % m =
        t.1.val * m + t.2.val := Nat.div_add_mod _ m
    have heq : ((t.1.val * m + t.2.val) / m) * m + (t.1.val * m + t.2.val) % m =
        t.1.val * m + t.2.val := by rw [mul_comm]; exact hdm
    obtain ⟨h1, h2⟩ := div_mod_unique (Nat.mod_lt _ hm_pos) t.2.isLt heq
    exact Prod.ext (Fin.ext h1) (Fin.ext h2)
  have hD_q_pos : (0 : ℚ) < (D : ℚ) := by exact_mod_cast hD_pos
  have hha_q : (a : ℚ) + (h : ℚ) = (D : ℚ) := by exact_mod_cast (show a + h = D by omega)
  let fc : FractionalColoring (SCombTorusGraph m k caps) := {
    numSets := m * m + 3
    sets := fun i =>
      if hi : i.val < m * m then
        shiftSet (decodeShift i hi)
      else
        colSet ⟨i.val - m * m, by have := i.isLt; omega⟩
    weight := fun i =>
      if i.val < m * m then (1 : ℚ) / (D : ℚ) else (h : ℚ) / (D : ℚ)
    nonneg := fun i => by split_ifs <;> positivity
    indep := fun i => by
      split_ifs with hi
      · exact hshift_indep _
      · exact hcol_indep _
    covers := fun v => by
      have hsplit := sum_fin_mm_add3 hm_pos
        (fun i : Fin (m * m + 3) =>
          if v ∈ (if hi : i.val < m * m then shiftSet (decodeShift i hi)
            else colSet ⟨i.val - m * m, by have := i.isLt; omega⟩) then
            (if i.val < m * m then (1 : ℚ) / (D : ℚ) else (h : ℚ) / (D : ℚ))
          else 0)
        (fun t : Fin m × Fin m => if v ∈ shiftSet t then (1 : ℚ) / (D : ℚ) else 0)
        (fun col : Fin 3 => if v ∈ colSet col then (h : ℚ) / (D : ℚ) else 0)
        (fun t => by
          have hlt : t.1.val * m + t.2.val < m * m := prod_idx_lt_sq t
          simp only [hlt, dite_true, ite_true, hdecode_eq])
        (fun col => by
          have hnot : ¬ m * m + col.val < m * m := by omega
          have hsub : (⟨m * m + col.val - m * m, by have := col.isLt; omega⟩ : Fin 3) = col :=
            Fin.ext (by dsimp only; omega)
          simp only [hnot, dite_false, ite_false, hsub])
      rw [hsplit]
      cases v with
      | inl p =>
        have h1 : (∑ t : Fin m × Fin m,
            if Sum.inl p ∈ shiftSet t then (1 : ℚ) / (D : ℚ) else 0) = (a : ℚ) / (D : ℚ) := by
          have hEq :
              (∑ t : Fin m × Fin m,
                if Sum.inl p ∈ shiftSet t then (1 : ℚ) / (D : ℚ) else 0) =
              ∑ t : Fin m × Fin m,
                if t ∈ Finset.univ.filter (fun t => p ∈ torusEvenShift hm_pos t)
                then (1 : ℚ) / (D : ℚ) else 0 := by
            refine Finset.sum_congr rfl fun t _ => ?_
            simp [shiftSet, mem_filter]
          rw [hEq, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul,
            torusEvenShift_cover_card, ha_grid]
          ring
        have h2 : (∑ col : Fin 3,
            if Sum.inl p ∈ colSet col then (h : ℚ) / (D : ℚ) else 0) = (h : ℚ) / (D : ℚ) := by
          have hEq :
              (∑ col : Fin 3, if Sum.inl p ∈ colSet col then (h : ℚ) / (D : ℚ) else 0) =
              ∑ col : Fin 3, if col = torusC1 p then (h : ℚ) / (D : ℚ) else 0 := by
            refine Finset.sum_congr rfl fun col _ => ?_
            simp [colSet, eq_comm]
          rw [hEq, sum_fin3_eq_ite]
        rw [h1, h2]
        have hsum1 : (a : ℚ) / (D : ℚ) + (h : ℚ) / (D : ℚ) = 1 := by
          rw [← add_div, hha_q, div_self (ne_of_gt hD_q_pos)]
        linarith
      | inr jc =>
        rcases jc with ⟨j, c⟩
        rcases fin3_eq_cases c with rfl | rfl | rfl
        · have h1 : (∑ t : Fin m × Fin m,
              if Sum.inr (j, (0 : Fin 3)) ∈ shiftSet t then (1 : ℚ) / (D : ℚ) else 0) =
              (a : ℚ) / (D : ℚ) := by
            have hEq :
                (∑ t : Fin m × Fin m,
                  if Sum.inr (j, (0 : Fin 3)) ∈ shiftSet t then (1 : ℚ) / (D : ℚ) else 0) =
                ∑ t : Fin m × Fin m, if t ∈ onlyD j then (1 : ℚ) / (D : ℚ) else 0 := by
              refine Finset.sum_congr rfl fun t _ => ?_
              simp [shiftSet]
            rw [hEq, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul,
              hcard_D j]
            ring
          have h2 : (∑ col : Fin 3,
              if Sum.inr (j, (0 : Fin 3)) ∈ colSet col then (h : ℚ) / (D : ℚ) else 0) =
              (h : ℚ) / (D : ℚ) := by
            have hEq :
                (∑ col : Fin 3,
                  if Sum.inr (j, (0 : Fin 3)) ∈ colSet col then (h : ℚ) / (D : ℚ) else 0) =
                ∑ col : Fin 3, if col = c1 j then (h : ℚ) / (D : ℚ) else 0 := by
              refine Finset.sum_congr rfl fun col _ => ?_
              simp [colSet]
            rw [hEq, sum_fin3_eq_ite]
          rw [h1, h2]
          have hsum1 : (a : ℚ) / (D : ℚ) + (h : ℚ) / (D : ℚ) = 1 := by
            rw [← add_div, hha_q, div_self (ne_of_gt hD_q_pos)]
          linarith
        · have h1 : (∑ t : Fin m × Fin m,
              if Sum.inr (j, (1 : Fin 3)) ∈ shiftSet t then (1 : ℚ) / (D : ℚ) else 0) =
              (a : ℚ) / (D : ℚ) := by
            have hEq :
                (∑ t : Fin m × Fin m,
                  if Sum.inr (j, (1 : Fin 3)) ∈ shiftSet t then (1 : ℚ) / (D : ℚ) else 0) =
                ∑ t : Fin m × Fin m, if t ∈ Nf j then (1 : ℚ) / (D : ℚ) else 0 := by
              refine Finset.sum_congr rfl fun t _ => ?_
              simp [shiftSet]
            rw [hEq, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul,
              hNf_card j]
            ring
          have h2 : (∑ col : Fin 3,
              if Sum.inr (j, (1 : Fin 3)) ∈ colSet col then (h : ℚ) / (D : ℚ) else 0) =
              (h : ℚ) / (D : ℚ) := by
            have hEq :
                (∑ col : Fin 3,
                  if Sum.inr (j, (1 : Fin 3)) ∈ colSet col then (h : ℚ) / (D : ℚ) else 0) =
                ∑ col : Fin 3, if col = c2 j then (h : ℚ) / (D : ℚ) else 0 := by
              refine Finset.sum_congr rfl fun col _ => ?_
              simp [colSet]
            rw [hEq, sum_fin3_eq_ite]
          rw [h1, h2]
          have hsum1 : (a : ℚ) / (D : ℚ) + (h : ℚ) / (D : ℚ) = 1 := by
            rw [← add_div, hha_q, div_self (ne_of_gt hD_q_pos)]
          linarith
        · have hdisj_UNg : Disjoint (onlyU j) (Ng j) := by
            rw [Finset.disjoint_left]
            intro t htU htNg
            exact (Finset.mem_sdiff.mp (hNg_sub j htNg)).2 (Finset.mem_union_left _ htU)
          have h1 : (∑ t : Fin m × Fin m,
              if Sum.inr (j, (2 : Fin 3)) ∈ shiftSet t then (1 : ℚ) / (D : ℚ) else 0) = 1 := by
            have hEq :
                (∑ t : Fin m × Fin m,
                  if Sum.inr (j, (2 : Fin 3)) ∈ shiftSet t then (1 : ℚ) / (D : ℚ) else 0) =
                ∑ t : Fin m × Fin m,
                  if t ∈ onlyU j ∪ Ng j then (1 : ℚ) / (D : ℚ) else 0 := by
              refine Finset.sum_congr rfl fun t _ => ?_
              simp [shiftSet]
            rw [hEq, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul,
              Finset.card_union_of_disjoint hdisj_UNg, hcard_U j, hNg_card j]
            rw [show ((a + h : ℕ) : ℚ) = (D : ℚ) by exact_mod_cast (show a + h = D by omega)]
            calc (D : ℚ) * ((1 : ℚ) / (D : ℚ)) = (D : ℚ) / (D : ℚ) := by ring
              _ = 1 := div_self (ne_of_gt hD_q_pos)
          have h2 : (∑ col : Fin 3,
              if Sum.inr (j, (2 : Fin 3)) ∈ colSet col then (h : ℚ) / (D : ℚ) else 0) = 0 := by
            refine Finset.sum_eq_zero fun col _ => ?_
            simp [colSet]
          rw [h1, h2, add_zero]
  }
  refine ⟨fc, ?_⟩
  dsimp only [FractionalColoring.totalWeight, fc]
  rw [sum_fin_mm_add3 hm_pos
    (fun i : Fin (m * m + 3) => if i.val < m * m then (1 : ℚ) / (D : ℚ) else (h : ℚ) / (D : ℚ))
    (fun _ => (1 : ℚ) / (D : ℚ))
    (fun _ => (h : ℚ) / (D : ℚ))
    (fun t => by
      have hlt : t.1.val * m + t.2.val < m * m := prod_idx_lt_sq t
      simp [hlt])
    (fun col => by
      have hnot : ¬ m * m + col.val < m * m := by omega
      simp [hnot])]
  rw [Finset.sum_const, Finset.sum_const, Finset.card_univ, Finset.card_univ,
    Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul, nsmul_eq_mul]
  have hm_q : (m : ℚ) = 2 * (r : ℚ) + 1 := by exact_mod_cast hmr
  have ha_q : (a : ℚ) = (r : ℚ) ^ 2 := by dsimp only [a]; push_cast; ring
  have hD_q : (D : ℚ) = 2 * (r : ℚ) ^ 2 + 4 * (r : ℚ) + 1 := by
    have : (D : ℚ) = 2 * (a : ℚ) + 4 * (r : ℚ) + 1 := by exact_mod_cast hD_eq
    linarith [ha_q]
  have hh_q : (h : ℚ) = (r : ℚ) ^ 2 + 4 * (r : ℚ) + 1 := by
    have : (h : ℚ) = (a : ℚ) + 4 * (r : ℚ) + 1 := by exact_mod_cast hh_eq
    linarith [ha_q]
  have hLHS :
      ((m * m : ℕ) : ℚ) * ((1 : ℚ) / (D : ℚ)) + ((3 : ℕ) : ℚ) * ((h : ℚ) / (D : ℚ)) =
      ((m : ℚ) ^ 2 + 3 * (h : ℚ)) / (D : ℚ) := by
    push_cast; ring
  have hnum : 7 * (m : ℚ) ^ 2 + 18 * (m : ℚ) - 9 = 4 * ((m : ℚ) ^ 2 + 3 * (h : ℚ)) := by
    rw [hm_q, hh_q]; ring
  have hden : 2 * (m : ℚ) ^ 2 + 4 * (m : ℚ) - 2 = 4 * (D : ℚ) := by
    rw [hm_q, hD_q]; ring
  rw [hLHS, hnum, hden, mul_div_mul_left _ _ (by norm_num : (4 : ℚ) ≠ 0)]

theorem exists_torus_diamond_mid {m : ℕ} (hm : 3 ≤ m) {a d : Fin m × Fin m}
    (h : isTorusDiamondStep m a d) :
    ∃ b c : Fin m × Fin m,
      isTorusUnitStep m a b ∧ isTorusUnitStep m a c ∧
      isTorusUnitStep m b c ∧ isTorusUnitStep m b d ∧ isTorusUnitStep m c d := by
  have hm0 : 0 < m := by omega
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · refine ⟨(⟨(a.1.val + 1) % m, Nat.mod_lt _ hm0⟩, a.2),
      (a.1, ⟨(a.2.val + 1) % m, Nat.mod_lt _ hm0⟩), ?_, ?_, ?_, ?_, ?_⟩
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))))
    · exact Or.inr (Or.inr (Or.inl ⟨h1, h2⟩))
    · exact Or.inl ⟨h1, h2⟩
  · refine ⟨(⟨(d.1.val + 1) % m, Nat.mod_lt _ hm0⟩, d.2),
      (d.1, ⟨(d.2.val + 1) % m, Nat.mod_lt _ hm0⟩), ?_, ?_, ?_, ?_, ?_⟩
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h1.symm, h2⟩)))
    · exact Or.inr (Or.inl ⟨h1, h2.symm⟩)
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))))
    · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
  · have h2' : ((a.2.val + 1) % m + 1) % m = d.2.val := by
      rw [Nat.mod_add_mod]; exact h2
    refine ⟨(a.1, ⟨(a.2.val + 1) % m, Nat.mod_lt _ hm0⟩),
      (d.1, ⟨(a.2.val + 1) % m, Nat.mod_lt _ hm0⟩), ?_, ?_, ?_, ?_, ?_⟩
    · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h1, rfl⟩))))
    · exact Or.inr (Or.inl ⟨h1, rfl⟩)
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h1, h2'⟩))))
    · exact Or.inr (Or.inr (Or.inl ⟨rfl, h2'⟩))
  · have h2' : ((d.2.val + 1) % m + 1) % m = a.2.val := by
      rw [Nat.mod_add_mod]; exact h2
    refine ⟨(d.1, ⟨(d.2.val + 1) % m, Nat.mod_lt _ hm0⟩),
      (a.1, ⟨(d.2.val + 1) % m, Nat.mod_lt _ hm0⟩), ?_, ?_, ?_, ?_, ?_⟩
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, h2'⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, h2'⟩)))
    · exact Or.inr (Or.inl ⟨h1, rfl⟩)
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, rfl⟩))))
  · have h1' : ((a.1.val + 1) % m + 1) % m = d.1.val := by
      rw [Nat.mod_add_mod]; exact h1
    refine ⟨(⟨(a.1.val + 1) % m, Nat.mod_lt _ hm0⟩, a.2),
      (⟨(a.1.val + 1) % m, Nat.mod_lt _ hm0⟩, d.2), ?_, ?_, ?_, ?_, ?_⟩
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, h2⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, h2⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h1', h2⟩))))
    · exact Or.inl ⟨h1', rfl⟩
  · have h1' : ((d.1.val + 1) % m + 1) % m = a.1.val := by
      rw [Nat.mod_add_mod]; exact h1
    refine ⟨(⟨(d.1.val + 1) % m, Nat.mod_lt _ hm0⟩, d.2),
      (⟨(d.1.val + 1) % m, Nat.mod_lt _ hm0⟩, a.2), ?_, ?_, ?_, ?_, ?_⟩
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h1', h2⟩))))
    · exact Or.inr (Or.inl ⟨h1', rfl⟩)
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, h2⟩)))
    · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, h2⟩))))

/-- **Universal Moser-Spindle Lower Bound on Capped Tori:**
For every `m ≥ 3` and any `SCombTorusGraph m k caps` carrying at least one diamond cap `j₀`,
the Moser spindle embeds homomorphically into `SCombTorusGraph m k caps`, forcing
`7 / 2 ≤ fc.totalWeight` for every `FractionalColoring`. -/
theorem scomb_torus_ge_seven_halves_of_cap {m k : ℕ} (hm : 3 ≤ m)
    (caps : Fin k → (Fin m × Fin m) × (Fin m × Fin m))
    (j₀ : Fin k) (hj₀ : isTorusDiamondStep m (caps j₀).1 (caps j₀).2)
    (fc : FractionalColoring (SCombTorusGraph m k caps)) :
    (7 : ℚ) / 2 ≤ fc.totalWeight := by
  obtain ⟨b, c, hab, hac, hbc, hbd, hcd⟩ := exists_torus_diamond_mid hm hj₀
  have hm2 : 2 ≤ m := by omega
  have hcore_adj : ∀ {p q : Fin m × Fin m}, isTorusUnitStep m p q →
      (SCombTorusGraph m k caps).Adj (.inl p) (.inl q) := fun {p q} hstep =>
    ⟨fun h => ne_of_isTorusUnitStep hm2 hstep (Sum.inl.inj h),
      Or.inl ⟨ne_of_isTorusUnitStep hm2 hstep, Or.inl hstep⟩⟩
  have hcap_adj : ∀ {t₁ t₂ : Fin 3}, t₁ ≠ t₂ →
      (SCombTorusGraph m k caps).Adj (.inr (j₀, t₁)) (.inr (j₀, t₂)) := fun {t₁ t₂} hne =>
    ⟨fun h => hne (congrArg Prod.snd (Sum.inr.inj h)), Or.inl ⟨rfl, hne⟩⟩
  let f : MoserSpindle →g SCombTorusGraph m k caps := {
    toFun := fun
      | 0 => .inl (caps j₀).1
      | 1 => .inl b
      | 2 => .inl c
      | 3 => .inl (caps j₀).2
      | 4 => .inr (j₀, 0)
      | 5 => .inr (j₀, 1)
      | 6 => .inr (j₀, 2)
    map_rel' := by
      intro u v huv
      fin_cases u <;> fin_cases v <;>
        (try exact absurd huv (by decide))
      · exact hcore_adj hab
      · exact hcore_adj hac
      · exact ⟨by simp, Or.inl (Or.inl ⟨rfl, Or.inl rfl⟩)⟩
      · exact ⟨by simp, Or.inl (Or.inl ⟨rfl, Or.inr rfl⟩)⟩
      · exact hcore_adj (isTorusUnitStep_symm hab)
      · exact hcore_adj hbc
      · exact hcore_adj hbd
      · exact hcore_adj (isTorusUnitStep_symm hac)
      · exact hcore_adj (isTorusUnitStep_symm hbc)
      · exact hcore_adj hcd
      · exact hcore_adj (isTorusUnitStep_symm hbd)
      · exact hcore_adj (isTorusUnitStep_symm hcd)
      · exact ⟨by simp, Or.inl (Or.inr ⟨rfl, rfl⟩)⟩
      · exact ⟨by simp, Or.inl (Or.inl ⟨rfl, Or.inl rfl⟩)⟩
      · exact hcap_adj (by decide)
      · exact hcap_adj (by decide)
      · exact ⟨by simp, Or.inl (Or.inl ⟨rfl, Or.inr rfl⟩)⟩
      · exact hcap_adj (by decide)
      · exact hcap_adj (by decide)
      · exact ⟨by simp, Or.inl (Or.inr ⟨rfl, rfl⟩)⟩
      · exact hcap_adj (by decide)
      · exact hcap_adj (by decide)
  }
  have hlb := moser_chi_f_exact.2 (fc.ofGraphHom f)
  rwa [FractionalColoring.ofGraphHom_totalWeight] at hlb

end OddMult3TorusCover

/-! ## 3. `UD(𝔽₁₉²)` 76-Vertex Independent Set Witness & `χ_f(UD(𝔽₁₉²)) ≤ 19 / 4` -/

section UD19Witness

theorem zmod19_sq_ne_bad (a : ZMod 19) :
    a ^ 2 ≠ 2 ∧ a ^ 2 ≠ 12 ∧ a ^ 2 ≠ 14 ∧ a ^ 2 ≠ 15 := by
  revert a; decide

theorem ud19_step_sum_ne_diff (dx dy : ZMod 19) (h : dx ^ 2 + dy ^ 2 = 1)
    (a b : ZMod 19) (ha : a ∈ ({0, 3, 8, 11} : Finset (ZMod 19)))
    (hb : b ∈ ({0, 3, 8, 11} : Finset (ZMod 19))) :
    dx + dy ≠ a - b := by
  intro hsum
  have hid : (dx - dy) ^ 2 = 2 - (a - b) ^ 2 := by
    have h2 : (dx + dy) ^ 2 + (dx - dy) ^ 2 = 2 * (dx ^ 2 + dy ^ 2) := by ring
    rw [h, hsum] at h2
    linear_combination h2
  have hbad : 2 - (a - b) ^ 2 = 2 ∨ 2 - (a - b) ^ 2 = 12 ∨
      2 - (a - b) ^ 2 = 14 ∨ 2 - (a - b) ^ 2 = 15 := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha with rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl <;> decide
  have hns := zmod19_sq_ne_bad (dx - dy)
  rcases hbad with h1 | h1 | h1 | h1
  · exact hns.1 (hid.trans h1)
  · exact hns.2.1 (hid.trans h1)
  · exact hns.2.2.1 (hid.trans h1)
  · exact hns.2.2.2 (hid.trans h1)

/-- Explicit `76`-vertex independent set `S₁₉ = {(x, y) ∈ 𝔽₁₉² : x + y ∈ {0, 3, 8, 11}}`. -/
def ud19WitnessSet : Finset (ZMod 19 × ZMod 19) :=
  Finset.univ.filter fun p : ZMod 19 × ZMod 19 =>
    p.1 + p.2 ∈ ({0, 3, 8, 11} : Finset (ZMod 19))

def ud19Residue (j : Fin 4) : ZMod 19 :=
  match j.val with
  | 0 => 0
  | 1 => 3
  | 2 => 8
  | _ => 11

theorem ud19WitnessSet_card : ud19WitnessSet.card = 76 := by
  have hbij : (Finset.univ : Finset (Fin 19 × Fin 4)).card = ud19WitnessSet.card := by
    refine Finset.card_bij
      (fun (ij : Fin 19 × Fin 4) _ =>
        ((ij.1.val : ZMod 19), ud19Residue ij.2 - (ij.1.val : ZMod 19)))
      ?_ ?_ ?_
    · intro ij _
      refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      have hadd : (ij.1.val : ZMod 19) + (ud19Residue ij.2 - (ij.1.val : ZMod 19)) =
          ud19Residue ij.2 := by ring
      rw [hadd]
      have hres : ∀ j : Fin 4, ud19Residue j ∈ ({0, 3, 8, 11} : Finset (ZMod 19)) := by decide
      exact hres ij.2
    · intro ij₁ _ ij₂ _ heq
      have h1 : (ij₁.1.val : ZMod 19) = (ij₂.1.val : ZMod 19) := congrArg Prod.fst heq
      have h1v : ij₁.1.val = ij₂.1.val := by
        have := congrArg ZMod.val h1
        rwa [ZMod.val_natCast_of_lt ij₁.1.isLt, ZMod.val_natCast_of_lt ij₂.1.isLt] at this
      have hi : ij₁.1 = ij₂.1 := Fin.ext h1v
      have h2 : ud19Residue ij₁.2 - (ij₁.1.val : ZMod 19) =
          ud19Residue ij₂.2 - (ij₂.1.val : ZMod 19) := congrArg Prod.snd heq
      rw [hi] at h2
      have hr : ud19Residue ij₁.2 = ud19Residue ij₂.2 := by linear_combination h2
      have hres_inj : ∀ j₁ j₂ : Fin 4, ud19Residue j₁ = ud19Residue j₂ → j₁ = j₂ := by decide
      exact Prod.ext hi (hres_inj ij₁.2 ij₂.2 hr)
    · intro p hp
      have hmem := (mem_filter.mp hp).2
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      have hj : ∃ j : Fin 4, ud19Residue j = p.1 + p.2 := by
        rcases hmem with h0 | h3 | h8 | h11
        · exact ⟨0, h0.symm⟩
        · exact ⟨1, h3.symm⟩
        · exact ⟨2, h8.symm⟩
        · exact ⟨3, h11.symm⟩
      obtain ⟨j, hjeq⟩ := hj
      refine ⟨(⟨p.1.val, ZMod.val_lt _⟩, j), mem_univ _, Prod.ext ?_ ?_⟩
      · dsimp only; exact ZMod.natCast_zmod_val p.1
      · dsimp only; rw [ZMod.natCast_zmod_val, hjeq]; ring
  rw [← hbij, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]

theorem ud19WitnessSet_indep : IsIndepSet (UDPrimeGraph 19) ud19WitnessSet := by
  rw [UDPrimeGraph_19_eq]
  intro u hu v hv hadj
  have hu' := (mem_filter.mp hu).2
  have hv' := (mem_filter.mp hv).2
  have hstep : (u.1 - v.1) ^ 2 + (u.2 - v.2) ^ 2 = 1 := hadj
  have hsum : (u.1 - v.1) + (u.2 - v.2) = (u.1 + u.2) - (v.1 + v.2) := by ring
  exact ud19_step_sum_ne_diff (u.1 - v.1) (u.2 - v.2) hstep (u.1 + u.2) (v.1 + v.2) hu' hv' hsum

/-- `(19 : 4)`-fold coloring of `UD(𝔽₁₉²)` from the `19` linear translates of `S₁₉`. -/
def ud19ColorSet (p : ZMod 19 × ZMod 19) : Finset (Fin 19) :=
  {⟨(p.1 + p.2).val, ZMod.val_lt _⟩,
   ⟨(p.1 + p.2 - 3).val, ZMod.val_lt _⟩,
   ⟨(p.1 + p.2 - 8).val, ZMod.val_lt _⟩,
   ⟨(p.1 + p.2 - 11).val, ZMod.val_lt _⟩}

theorem ud19ColorSet_card (p : ZMod 19 × ZMod 19) : (ud19ColorSet p).card = 4 := by
  have hne : ∀ a b : ZMod 19, a ≠ b →
      (⟨(p.1 + p.2 - a).val, ZMod.val_lt _⟩ : Fin 19) ≠
      ⟨(p.1 + p.2 - b).val, ZMod.val_lt _⟩ := by
    intro a b hab heq
    have hz : p.1 + p.2 - a = p.1 + p.2 - b := ZMod.val_injective 19 (congrArg Fin.val heq)
    exact hab (by linear_combination -hz)
  have h03 : (⟨(p.1 + p.2).val, ZMod.val_lt _⟩ : Fin 19) ≠
      ⟨(p.1 + p.2 - 3).val, ZMod.val_lt _⟩ := by
    simpa using hne 0 3 (by decide)
  have h08 : (⟨(p.1 + p.2).val, ZMod.val_lt _⟩ : Fin 19) ≠
      ⟨(p.1 + p.2 - 8).val, ZMod.val_lt _⟩ := by
    simpa using hne 0 8 (by decide)
  have h011 : (⟨(p.1 + p.2).val, ZMod.val_lt _⟩ : Fin 19) ≠
      ⟨(p.1 + p.2 - 11).val, ZMod.val_lt _⟩ := by
    simpa using hne 0 11 (by decide)
  have h38 := hne 3 8 (by decide)
  have h311 := hne 3 11 (by decide)
  have h811 := hne 8 11 (by decide)
  unfold ud19ColorSet
  rw [Finset.card_insert_of_notMem (by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨h03, h08, h011⟩),
      Finset.card_insert_of_notMem (by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨h38, h311⟩),
      Finset.card_insert_of_notMem (by
        simp only [Finset.mem_singleton]
        exact h811),
      Finset.card_singleton]

theorem ud19ColorSet_disjoint {u v : ZMod 19 × ZMod 19} (huv : UD19.Adj u v) :
    Disjoint (ud19ColorSet u) (ud19ColorSet v) := by
  have hstep : (u.1 - v.1) ^ 2 + (u.2 - v.2) ^ 2 = 1 := huv
  have hmem_iff : ∀ (p : ZMod 19 × ZMod 19) (c : Fin 19), c ∈ ud19ColorSet p →
      ∃ a : ZMod 19, a ∈ ({0, 3, 8, 11} : Finset (ZMod 19)) ∧
        (c.val : ZMod 19) = p.1 + p.2 - a := by
    intro p c hc
    simp only [ud19ColorSet, Finset.mem_insert, Finset.mem_singleton] at hc
    rcases hc with rfl | rfl | rfl | rfl
    · exact ⟨0, by decide, by simp⟩
    · exact ⟨3, by decide, by simp⟩
    · exact ⟨8, by decide, by simp⟩
    · exact ⟨11, by decide, by simp⟩
  rw [Finset.disjoint_left]
  intro c hcu hcv
  obtain ⟨a, ha, hca⟩ := hmem_iff u c hcu
  obtain ⟨b, hb, hcb⟩ := hmem_iff v c hcv
  have hsum : (u.1 - v.1) + (u.2 - v.2) = a - b := by
    linear_combination hcb - hca
  exact ud19_step_sum_ne_diff (u.1 - v.1) (u.2 - v.2) hstep a b ha hb hsum

/-- **`UD(𝔽₁₉²)` 76-Point Independent Set Witness and `χ_f(UD(𝔽₁₉²)) ≤ 19 / 4`:**
Together with `ud19_alpha_le_99_spec` and `ud19_chi_f_ge_361_99_spec`, this pins
`76 ≤ α(UD(𝔽₁₉²)) ≤ 99` and `361 / 99 ≤ χ_f(UD(𝔽₁₉²)) ≤ 19 / 4`. -/
theorem ud19_witness_76_and_chi_f_le_19_4 :
    (∃ I : Finset (ZMod 19 × ZMod 19), IsIndepSet (UDPrimeGraph 19) I ∧ I.card = 76) ∧
    (∃ fc : FractionalColoring (UDPrimeGraph 19), fc.totalWeight = 19 / 4) := by
  refine ⟨⟨ud19WitnessSet, ud19WitnessSet_indep, ud19WitnessSet_card⟩, ?_⟩
  rw [UDPrimeGraph_19_eq]
  refine ⟨FractionalColoring.ofBfoldColoring (k := 19) (b := 4) (by decide) ud19ColorSet
    (fun p => le_of_eq (ud19ColorSet_card p).symm) (fun _ _ h => ud19ColorSet_disjoint h), ?_⟩
  rw [FractionalColoring.ofBfoldColoring_totalWeight]
  norm_num

end UD19Witness

/-! ## 4. Elementary Mod-49 Order-7 Hensel Quotient Classification (`8 = 4 + 4`) -/

section Mod49Quotients

theorem zmod49_seven_mul_eq_zero_of_cast7 (z : ZMod 49)
    (hz : ZMod.castHom (⟨7, rfl⟩ : 7 ∣ 49) (ZMod 7) z = 0) :
    (7 : ZMod 49) * z = 0 := by
  revert hz; revert z; decide

theorem zmod49_eq_seven_mul_of_cast7 (z : ZMod 49)
    (hz : ZMod.castHom (⟨7, rfl⟩ : 7 ∣ 49) (ZMod 7) z = 0) :
    ∃ r : ZMod 7, z = 7 * (r.val : ZMod 49) := by
  refine ⟨((z.val / 7 : ℕ) : ZMod 7), ?_⟩
  revert hz; revert z; decide

theorem zmod49_seven_mul_val_inj (t₁ t₂ : ZMod 7)
    (h : (7 : ZMod 49) * (t₁.val : ZMod 49) = 7 * (t₂.val : ZMod 49)) : t₁ = t₂ := by
  revert h; revert t₁ t₂; decide

theorem zmod7_exists_mul_eq (c r : ZMod 7) (hc : c ≠ 0) : ∃ t : ZMod 7, c * t = r := by
  revert hc; revert c r; decide

theorem zmod49_mul_cast7_eq (k : ZMod 49)
    (hk : ZMod.castHom (⟨7, rfl⟩ : 7 ∣ 49) (ZMod 7) k = 0) (x : ZMod 49) :
    k * ((ZMod.castHom (⟨7, rfl⟩ : 7 ∣ 49) (ZMod 7) x).val : ZMod 49) = k * x := by
  obtain ⟨r, rfl⟩ := zmod49_eq_seven_mul_of_cast7 k hk
  have hdiff : ZMod.castHom (⟨7, rfl⟩ : 7 ∣ 49) (ZMod 7)
      (((ZMod.castHom (⟨7, rfl⟩ : 7 ∣ 49) (ZMod 7) x).val : ZMod 49) - x) = 0 := by
    rw [map_sub, map_natCast, ZMod.natCast_zmod_val, sub_self]
  have h0 := zmod49_seven_mul_eq_zero_of_cast7 _ hdiff
  linear_combination (r.val : ZMod 49) * h0

theorem zmodSqNorm49_neg (w : ZMod 49 × ZMod 49) : zmodSqNorm 49 (-w) = zmodSqNorm 49 w := by
  simp [zmodSqNorm]

theorem mod49QuotProj_neg (d : Option (ZMod 7)) (w : ZMod 49 × ZMod 49) :
    mod49QuotProj d (-w) = -mod49QuotProj d w := by
  cases d with
  | none =>
    apply Prod.ext <;> simp [mod49QuotProj, map_neg]
  | some a =>
    apply Prod.ext
    · simp only [mod49QuotProj, Prod.fst_neg, Prod.snd_neg]; ring
    · simp [mod49QuotProj, map_neg]

theorem mod49QuotProj_sub (d : Option (ZMod 7)) (w₁ w₂ : ZMod 49 × ZMod 49) :
    mod49QuotProj d (w₁ - w₂) = mod49QuotProj d w₁ - mod49QuotProj d w₂ := by
  cases d with
  | none =>
    apply Prod.ext <;> simp [mod49QuotProj, map_sub]
  | some a =>
    apply Prod.ext
    · simp only [mod49QuotProj, Prod.fst_sub, Prod.snd_sub]; ring
    · simp [mod49QuotProj, map_sub]

theorem mod49QuotToMod7_sub (d : Option (ZMod 7)) (u v : ZMod 49 × ZMod 7) :
    mod49QuotToMod7 d (u - v) = mod49QuotToMod7 d u - mod49QuotToMod7 d v := by
  cases d with
  | none =>
    apply Prod.ext <;> simp [mod49QuotToMod7, map_sub]
  | some a =>
    apply Prod.ext
    · simp only [mod49QuotToMod7, Prod.fst_sub, Prod.snd_sub, map_sub]; ring
    · simp [mod49QuotToMod7]

theorem mod49QuotToMod7_comp_proj (d : Option (ZMod 7)) (w : ZMod 49 × ZMod 49) :
    mod49QuotToMod7 d (mod49QuotProj d w) =
      (ZMod.castHom (⟨7, rfl⟩ : 7 ∣ 49) (ZMod 7) w.1,
       ZMod.castHom (⟨7, rfl⟩ : 7 ∣ 49) (ZMod 7) w.2) := by
  cases d with
  | none => rfl
  | some a =>
    apply Prod.ext
    · simp only [mod49QuotToMod7, mod49QuotProj, map_sub, map_mul, map_natCast,
        ZMod.natCast_zmod_val]
      ring
    · rfl

theorem mod49QuotGraph_adj_iff (d : Option (ZMod 7)) (u v : ZMod 49 × ZMod 7) :
    (Mod49QuotGraph d).Adj u v ↔
      ∃ w : ZMod 49 × ZMod 49, zmodSqNorm 49 w = 1 ∧ mod49QuotProj d w = u - v := by
  change (u ≠ v ∧ ((∃ w, zmodSqNorm 49 w = 1 ∧ mod49QuotProj d w = u - v) ∨
    (∃ w, zmodSqNorm 49 w = 1 ∧ mod49QuotProj d w = v - u))) ↔ _
  constructor
  · rintro ⟨_, h | ⟨w, hw1, hwp⟩⟩
    · exact h
    · refine ⟨-w, by rw [zmodSqNorm49_neg]; exact hw1, ?_⟩
      rw [mod49QuotProj_neg, hwp]; abel
  · rintro ⟨w, hw1, hwp⟩
    refine ⟨?_, Or.inl ⟨w, hw1, hwp⟩⟩
    rintro rfl
    rw [sub_self] at hwp
    have h7 := congrArg (mod49QuotToMod7 d) hwp
    rw [mod49QuotToMod7_comp_proj] at h7
    have hz0 : mod49QuotToMod7 d 0 = (0, 0) := by cases d <;> simp [mod49QuotToMod7]
    rw [hz0] at h7
    have h1 : ZMod.castHom (⟨7, rfl⟩ : 7 ∣ 49) (ZMod 7) w.1 = 0 := congrArg Prod.fst h7
    have h2 : ZMod.castHom (⟨7, rfl⟩ : 7 ∣ 49) (ZMod 7) w.2 = 0 := congrArg Prod.snd h7
    have hn := congrArg (ZMod.castHom (⟨7, rfl⟩ : 7 ∣ 49) (ZMod 7)) hw1
    simp only [zmodSqNorm, map_add, map_pow, map_one, h1, h2] at hn
    exact absurd hn (by decide)

/-- Every order-`7` mod-`49` quotient maps homomorphically to `UD(𝔽₇²)`. -/
def mod49QuotToMod7Hom (d : Option (ZMod 7)) : Mod49QuotGraph d →g UDPrimeGraph 7 where
  toFun := mod49QuotToMod7 d
  map_rel' {u v} huv := by
    obtain ⟨w, hw1, hwp⟩ := (mod49QuotGraph_adj_iff d u v).mp huv
    rw [UDPrimeGraph_7_eq]
    change norm7 (mod49QuotToMod7 d u - mod49QuotToMod7 d v) = 1
    rw [← mod49QuotToMod7_sub, ← hwp, mod49QuotToMod7_comp_proj]
    have hn := congrArg (ZMod.castHom (⟨7, rfl⟩ : 7 ∣ 49) (ZMod 7)) hw1
    simpa [norm7, zmodSqNorm, map_add, map_pow, map_one] using hn

theorem mod49QuotGraph_le_seven_halves (d : Option (ZMod 7)) :
    ∃ fc : FractionalColoring (Mod49QuotGraph d), fc.totalWeight = 7 / 2 := by
  let hom7 : Mod49QuotGraph d →g UD7 :=
    UDPrimeGraph_7_eq ▸ mod49QuotToMod7Hom d
  exact ⟨ud7FractionalColoring.ofGraphHom hom7, by
    rw [FractionalColoring.ofGraphHom_totalWeight, ud7FractionalColoring_totalWeight]⟩

theorem mod49QuotToMod7_fiber_card (d : Option (ZMod 7)) (q : ZMod 7 × ZMod 7) :
    (Finset.univ.filter fun u : ZMod 49 × ZMod 7 => mod49QuotToMod7 d u = q).card = 7 := by
  cases d with
  | none =>
    have hbij : (Finset.univ : Finset (ZMod 7)).card =
        (Finset.univ.filter fun u : ZMod 49 × ZMod 7 => mod49QuotToMod7 none u = q).card := by
      refine Finset.card_bij
        (fun (t : ZMod 7) _ => ((q.2.val : ZMod 49) + 7 * (t.val : ZMod 49), q.1))
        ?_ ?_ ?_
      · intro t _
        refine mem_filter.mpr ⟨mem_univ _, Prod.ext rfl ?_⟩
        simp only [mod49QuotToMod7, map_add, map_mul, map_natCast, ZMod.natCast_zmod_val]
        have h70 : ZMod.castHom (⟨7, rfl⟩ : 7 ∣ 49) (ZMod 7) 7 = 0 := by decide
        rw [h70, zero_mul, add_zero]
      · intro t₁ _ t₂ _ heq
        have h1 : (q.2.val : ZMod 49) + 7 * (t₁.val : ZMod 49) =
            (q.2.val : ZMod 49) + 7 * (t₂.val : ZMod 49) := congrArg Prod.fst heq
        exact zmod49_seven_mul_val_inj t₁ t₂ (by linear_combination h1)
      · intro u hu
        have huq := (mem_filter.mp hu).2
        have h1 : u.2 = q.1 := congrArg Prod.fst huq
        have h2 : ZMod.castHom (⟨7, rfl⟩ : 7 ∣ 49) (ZMod 7) u.1 = q.2 := congrArg Prod.snd huq
        have hdiff : ZMod.castHom (⟨7, rfl⟩ : 7 ∣ 49) (ZMod 7) (u.1 - (q.2.val : ZMod 49)) = 0 := by
          rw [map_sub, h2, map_natCast, ZMod.natCast_zmod_val, sub_self]
        obtain ⟨t, ht⟩ := zmod49_eq_seven_mul_of_cast7 _ hdiff
        refine ⟨t, mem_univ _, Prod.ext ?_ h1.symm⟩
        linear_combination -ht
    rw [← hbij, Finset.card_univ, ZMod.card]
  | some a =>
    let s₀ : ZMod 7 := q.1 - a * q.2
    have hbij : (Finset.univ : Finset (ZMod 7)).card =
        (Finset.univ.filter fun u : ZMod 49 × ZMod 7 => mod49QuotToMod7 (some a) u = q).card := by
      refine Finset.card_bij
        (fun (t : ZMod 7) _ => ((s₀.val : ZMod 49) + 7 * (t.val : ZMod 49), q.2))
        ?_ ?_ ?_
      · intro t _
        refine mem_filter.mpr ⟨mem_univ _, Prod.ext ?_ rfl⟩
        simp only [mod49QuotToMod7, map_add, map_mul, map_natCast, ZMod.natCast_zmod_val]
        have h70 : ZMod.castHom (⟨7, rfl⟩ : 7 ∣ 49) (ZMod 7) 7 = 0 := by decide
        rw [h70, zero_mul, add_zero]
        dsimp only [s₀]; ring
      · intro t₁ _ t₂ _ heq
        have h1 : (s₀.val : ZMod 49) + 7 * (t₁.val : ZMod 49) =
            (s₀.val : ZMod 49) + 7 * (t₂.val : ZMod 49) := congrArg Prod.fst heq
        exact zmod49_seven_mul_val_inj t₁ t₂ (by linear_combination h1)
      · intro u hu
        have huq := (mem_filter.mp hu).2
        have h2 : u.2 = q.2 := congrArg Prod.snd huq
        have h1 : ZMod.castHom (⟨7, rfl⟩ : 7 ∣ 49) (ZMod 7) u.1 + a * u.2 = q.1 :=
          congrArg Prod.fst huq
        have hcast : ZMod.castHom (⟨7, rfl⟩ : 7 ∣ 49) (ZMod 7) u.1 = s₀ := by
          dsimp only [s₀]; rw [← h2]; linear_combination h1
        have hdiff : ZMod.castHom (⟨7, rfl⟩ : 7 ∣ 49) (ZMod 7) (u.1 - (s₀.val : ZMod 49)) = 0 := by
          rw [map_sub, hcast, map_natCast, ZMod.natCast_zmod_val, sub_self]
        obtain ⟨t, ht⟩ := zmod49_eq_seven_mul_of_cast7 _ hdiff
        refine ⟨t, mem_univ _, Prod.ext ?_ h2.symm⟩
        linear_combination -ht
    rw [← hbij, Finset.card_univ, ZMod.card]

theorem blowup_dir_hensel_nondeg (a : ZMod 7)
    (ha : a = 2 ∨ a = 3 ∨ a = 4 ∨ a = 5) (x₀ y₀ : ZMod 7) (hunit : x₀ ^ 2 + y₀ ^ 2 = 1) :
    (2 : ZMod 7) * (a * x₀ + y₀) ≠ 0 := by
  intro h0
  have hlin : a * x₀ + y₀ = 0 := by
    have : ∀ z : ZMod 7, (2 : ZMod 7) * z = 0 → z = 0 := by decide
    exact this _ h0
  have hy : y₀ = -(a * x₀) := by linear_combination hlin
  have hsq : (1 + a ^ 2) * x₀ ^ 2 = 1 := by
    rw [hy] at hunit
    linear_combination hunit
  have hno : ∀ z : ZMod 7, (5 : ZMod 7) * z ^ 2 ≠ 1 ∧ (3 : ZMod 7) * z ^ 2 ≠ 1 := by decide
  rcases ha with rfl | rfl | rfl | rfl
  · exact (hno x₀).1 (by rwa [show (1 + (2 : ZMod 7) ^ 2) = 5 by decide] at hsq)
  · exact (hno x₀).2 (by rwa [show (1 + (3 : ZMod 7) ^ 2) = 3 by decide] at hsq)
  · exact (hno x₀).2 (by rwa [show (1 + (4 : ZMod 7) ^ 2) = 3 by decide] at hsq)
  · exact (hno x₀).1 (by rwa [show (1 + (5 : ZMod 7) ^ 2) = 5 by decide] at hsq)

theorem mod49_blowup_adj_iff (a : ZMod 7)
    (ha : a = 2 ∨ a = 3 ∨ a = 4 ∨ a = 5) (u v : ZMod 49 × ZMod 7) :
    (Mod49QuotGraph (some a)).Adj u v ↔
      (UDPrimeGraph 7).Adj (mod49QuotToMod7 (some a) u) (mod49QuotToMod7 (some a) v) := by
  constructor
  · exact fun huv => (mod49QuotToMod7Hom (some a)).map_rel huv
  · intro huv
    rw [UDPrimeGraph_7_eq] at huv
    change norm7 (mod49QuotToMod7 (some a) u - mod49QuotToMod7 (some a) v) = 1 at huv
    rw [← mod49QuotToMod7_sub] at huv
    rw [mod49QuotGraph_adj_iff]
    let s : ZMod 49 := (u - v).1
    let y₀ : ZMod 7 := (u - v).2
    let x₀ : ZMod 7 := ZMod.castHom (⟨7, rfl⟩ : 7 ∣ 49) (ZMod 7) s + a * y₀
    have hunit : x₀ ^ 2 + y₀ ^ 2 = 1 := huv
    let yb : ZMod 49 := (y₀.val : ZMod 49)
    let xb : ZMod 49 := s + (a.val : ZMod 49) * yb
    have hcast_yb : ZMod.castHom (⟨7, rfl⟩ : 7 ∣ 49) (ZMod 7) yb = y₀ := by
      simp [yb]
    have hcast_xb : ZMod.castHom (⟨7, rfl⟩ : 7 ∣ 49) (ZMod 7) xb = x₀ := by
      simp [xb, x₀, map_add, map_mul, hcast_yb]
    have hres0 : ZMod.castHom (⟨7, rfl⟩ : 7 ∣ 49) (ZMod 7) (1 - xb ^ 2 - yb ^ 2) = 0 := by
      rw [map_sub, map_sub, map_one, map_pow, map_pow, hcast_xb, hcast_yb]
      linear_combination -hunit
    obtain ⟨r, hr⟩ := zmod49_eq_seven_mul_of_cast7 _ hres0
    have hc_ne : (2 : ZMod 7) * (a * x₀ + y₀) ≠ 0 := blowup_dir_hensel_nondeg a ha x₀ y₀ hunit
    obtain ⟨t, ht⟩ := zmod7_exists_mul_eq _ r hc_ne
    let T : ZMod 49 := (t.val : ZMod 49)
    let y : ZMod 49 := yb + 7 * T
    let x : ZMod 49 := xb + 7 * (a.val : ZMod 49) * T
    refine ⟨(x, y), ?_, ?_⟩
    · change x ^ 2 + y ^ 2 = 1
      have h49 : (49 : ZMod 49) = 0 := by decide
      have hlin0 : ZMod.castHom (⟨7, rfl⟩ : 7 ∣ 49) (ZMod 7)
          (2 * ((a.val : ZMod 49) * xb + yb) * T - (r.val : ZMod 49)) = 0 := by
        simp only [map_sub, map_mul, map_add, map_ofNat, map_natCast, ZMod.natCast_zmod_val,
          hcast_xb, hcast_yb, T]
        linear_combination ht
      have h7lin : (7 : ZMod 49) *
          (2 * ((a.val : ZMod 49) * xb + yb) * T - (r.val : ZMod 49)) = 0 :=
        zmod49_seven_mul_eq_zero_of_cast7 _ hlin0
      have hexp : x ^ 2 + y ^ 2 - (xb ^ 2 + yb ^ 2 + 7 * (r.val : ZMod 49)) =
          7 * (2 * ((a.val : ZMod 49) * xb + yb) * T - (r.val : ZMod 49)) +
          49 * (((a.val : ZMod 49) * T) ^ 2 + T ^ 2) := by
        dsimp only [x, y]; ring
      rw [h7lin, h49, zero_mul, add_zero] at hexp
      linear_combination hexp - hr
    · ext
      · simp only [mod49QuotProj, x, y, xb, s]; ring
      · simp only [mod49QuotProj, y, map_add, map_mul, hcast_yb]
        have h70 : ZMod.castHom (⟨7, rfl⟩ : 7 ∣ 49) (ZMod 7) 7 = 0 := by decide
        rw [h70, zero_mul, add_zero]

/-- **Mod-49 Order-7 Quotient Classification (Part 1 — The 4 Blowup Directions):**
For every `d ∈ {some 2, some 3, some 4, some 5}`, `Mod49QuotGraph d` is an exact `56`-regular
`7`-blowup of `UD(𝔽₇²)` with exact fractional chromatic number `7 / 2`. -/
theorem mod49_quot_blowup_classification (d : Option (ZMod 7))
    (hd : d = some 2 ∨ d = some 3 ∨ d = some 4 ∨ d = some 5) :
    (∀ u v : ZMod 49 × ZMod 7,
      (Mod49QuotGraph d).Adj u v ↔
        (UDPrimeGraph 7).Adj (mod49QuotToMod7 d u) (mod49QuotToMod7 d v)) ∧
    (∀ q : ZMod 7 × ZMod 7,
      (Finset.univ.filter fun u : ZMod 49 × ZMod 7 => mod49QuotToMod7 d u = q).card = 7) ∧
    (∀ u : ZMod 49 × ZMod 7,
      ∃ S : Finset (ZMod 49 × ZMod 7), S.card = 56 ∧ ∀ v, v ∈ S ↔ (Mod49QuotGraph d).Adj u v) ∧
    HasFractionalChromaticNumber (Mod49QuotGraph d) (7 / 2) := by
  have ha : ∃ a : ZMod 7, d = some a ∧ (a = 2 ∨ a = 3 ∨ a = 4 ∨ a = 5) := by
    rcases hd with rfl | rfl | rfl | rfl
    · exact ⟨2, rfl, Or.inl rfl⟩
    · exact ⟨3, rfl, Or.inr (Or.inl rfl)⟩
    · exact ⟨4, rfl, Or.inr (Or.inr (Or.inl rfl))⟩
    · exact ⟨5, rfl, Or.inr (Or.inr (Or.inr rfl))⟩
  obtain ⟨a, rfl, ha4⟩ := ha
  have hadj_iff := mod49_blowup_adj_iff a ha4
  have hfib := mod49QuotToMod7_fiber_card (some a)
  refine ⟨hadj_iff, hfib, ?_, ?_⟩
  · intro u
    let S : Finset (ZMod 49 × ZMod 7) :=
      Finset.univ.filter fun v => UD7.Adj (mod49QuotToMod7 (some a) u) (mod49QuotToMod7 (some a) v)
    refine ⟨S, ?_, fun v => by simp only [S, mem_filter, mem_univ, true_and, hadj_iff, UDPrimeGraph_7_eq]⟩
    have hpart := Finset.card_eq_sum_card_fiberwise
      (f := mod49QuotToMod7 (some a)) (s := S) (t := UD7.neighborFinset (mod49QuotToMod7 (some a) u))
      (fun v hv => by
        rw [Finset.mem_coe, SimpleGraph.mem_neighborFinset]
        exact (mem_filter.mp hv).2)
    have hfib_eq : ∀ q ∈ UD7.neighborFinset (mod49QuotToMod7 (some a) u),
        (S.filter fun v => mod49QuotToMod7 (some a) v = q).card = 7 := by
      intro q hq
      have hqadj : UD7.Adj (mod49QuotToMod7 (some a) u) q := by
        simpa [SimpleGraph.mem_neighborFinset] using hq
      have hfeq : (S.filter fun v => mod49QuotToMod7 (some a) v = q) =
          Finset.univ.filter (fun v => mod49QuotToMod7 (some a) v = q) := by
        ext v
        simp only [S, mem_filter, mem_univ, true_and]
        exact ⟨fun h => h.2, fun h => ⟨h ▸ hqadj, h⟩⟩
      rw [hfeq, hfib q]
    calc S.card
        = ∑ q ∈ UD7.neighborFinset (mod49QuotToMod7 (some a) u),
            (S.filter fun v => mod49QuotToMod7 (some a) v = q).card := hpart
      _ = ∑ _q ∈ UD7.neighborFinset (mod49QuotToMod7 (some a) u), 7 :=
            Finset.sum_congr rfl hfib_eq
      _ = (UD7.neighborFinset (mod49QuotToMod7 (some a) u)).card * 7 := by
            rw [Finset.sum_const, smul_eq_mul]
      _ = 56 := by rw [ud7_regular]
  · obtain ⟨fc, hfc⟩ := mod49QuotGraph_le_seven_halves (some a)
    have halpha : ∀ I : Finset (ZMod 49 × ZMod 7),
        IsIndepSet (Mod49QuotGraph (some a)) I → I.card ≤ 98 := by
      intro I hI
      let J : Finset (ZMod 7 × ZMod 7) := I.image (mod49QuotToMod7 (some a))
      have hJind : IsIndepSet (UDPrimeGraph 7) J := by
        intro q₁ hq₁ q₂ hq₂ hqadj
        obtain ⟨u₁, hu₁, rfl⟩ := Finset.mem_image.mp hq₁
        obtain ⟨u₂, hu₂, rfl⟩ := Finset.mem_image.mp hq₂
        exact hI hu₁ hu₂ ((hadj_iff u₁ u₂).mpr hqadj)
      have hJle : J.card ≤ 14 := ud7_alpha_le_14_spec J hJind
      have hpart := Finset.card_eq_sum_card_fiberwise
        (f := mod49QuotToMod7 (some a)) (s := I) (t := J)
        (fun u hu => Finset.mem_image_of_mem _ hu)
      rw [hpart]
      calc ∑ q ∈ J, (I.filter fun u => mod49QuotToMod7 (some a) u = q).card
          ≤ ∑ _q ∈ J, 7 := Finset.sum_le_sum fun q _ => by
            calc (I.filter fun u => mod49QuotToMod7 (some a) u = q).card
                ≤ (Finset.univ.filter fun u => mod49QuotToMod7 (some a) u = q).card :=
                  Finset.card_le_card (fun u hu =>
                    mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hu).2⟩)
              _ = 7 := hfib q
        _ = J.card * 7 := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ 14 * 7 := Nat.mul_le_mul_right 7 hJle
        _ = 98 := by decide
    refine hasFractionalChromaticNumber_of_primal_dual fc hfc
      (FractionalClique.ofUniformAlpha 98 (by decide) halpha) ?_
    rw [FractionalClique.ofUniformAlpha_totalWeight]
    have hcard : Fintype.card (ZMod 49 × ZMod 7) = 343 := by
      simp [Fintype.card_prod, ZMod.card]
    rw [hcard]; norm_num

/-- The map `(x, y) ↦ (cx − sy, sx + cy)` is in `SO₂(ℤ/49ℤ)` when `c² + s² = 1`. -/
def rot49 (c s : ZMod 49) (p : ZMod 49 × ZMod 49) : ZMod 49 × ZMod 49 :=
  (c * p.1 - s * p.2, s * p.1 + c * p.2)

theorem zmodSqNorm49_rot49 {c s : ZMod 49} (hcs : c ^ 2 + s ^ 2 = 1) (p : ZMod 49 × ZMod 49) :
    zmodSqNorm 49 (rot49 c s p) = zmodSqNorm 49 p := by
  simp only [zmodSqNorm, rot49]
  calc (c * p.1 - s * p.2) ^ 2 + (s * p.1 + c * p.2) ^ 2
      = (c ^ 2 + s ^ 2) * (p.1 ^ 2 + p.2 ^ 2) := by ring
    _ = 1 * (p.1 ^ 2 + p.2 ^ 2) := by rw [hcs]
    _ = p.1 ^ 2 + p.2 ^ 2 := one_mul _

theorem rot49_sub (c s : ZMod 49) (p q : ZMod 49 × ZMod 49) :
    rot49 c s (p - q) = rot49 c s p - rot49 c s q := by
  apply Prod.ext <;> simp only [rot49, Prod.fst_sub, Prod.snd_sub] <;> ring

theorem rot49_inv_left {c s : ZMod 49} (hcs : c ^ 2 + s ^ 2 = 1) (p : ZMod 49 × ZMod 49) :
    rot49 c (-s) (rot49 c s p) = p := by
  apply Prod.ext
  · simp only [rot49]
    calc c * (c * p.1 - s * p.2) - -s * (s * p.1 + c * p.2)
        = (c ^ 2 + s ^ 2) * p.1 := by ring
      _ = p.1 := by rw [hcs, one_mul]
  · simp only [rot49]
    calc -s * (c * p.1 - s * p.2) + c * (s * p.1 + c * p.2)
        = (c ^ 2 + s ^ 2) * p.2 := by ring
      _ = p.2 := by rw [hcs, one_mul]

theorem rot49_inv_right {c s : ZMod 49} (hcs : c ^ 2 + s ^ 2 = 1) (p : ZMod 49 × ZMod 49) :
    rot49 c s (rot49 c (-s) p) = p := by
  have hcs' : c ^ 2 + (-s) ^ 2 = 1 := by linear_combination hcs
  simpa using rot49_inv_left hcs' p

/-- Explicit `SO₂(ℤ/49ℤ)`-induced graph isomorphism `Mod49QuotGraph none ≃g Mod49QuotGraph (some a)`
whenever `c² + s² = 1` in `ℤ/49ℤ` and `c ≡ a·s (mod 7)`. -/
private def mod49QuotIsoOfRot (a : ZMod 7) (c s : ZMod 49)
    (hcs : c ^ 2 + s ^ 2 = 1)
    (hdiv : ZMod.castHom (⟨7, rfl⟩ : 7 ∣ 49) (ZMod 7) (c - (a.val : ZMod 49) * s) = 0) :
    Mod49QuotGraph none ≃g Mod49QuotGraph (some a) := by
  let cast7 := ZMod.castHom (⟨7, rfl⟩ : 7 ∣ 49) (ZMod 7)
  let k₁ : ZMod 49 := c - (a.val : ZMod 49) * s
  let phi : ZMod 49 × ZMod 7 → ZMod 49 × ZMod 7 := fun u =>
    (k₁ * (u.2.val : ZMod 49) - (s + (a.val : ZMod 49) * c) * u.1,
     cast7 s * u.2 + cast7 c * cast7 u.1)
  let psi : ZMod 49 × ZMod 7 → ZMod 49 × ZMod 7 := fun u =>
    (-s * u.1 + k₁ * (u.2.val : ZMod 49),
     cast7 c * cast7 u.1 + (cast7 c * a + cast7 s) * u.2)
  have hphi_proj : ∀ w : ZMod 49 × ZMod 49,
      phi (mod49QuotProj none w) = mod49QuotProj (some a) (rot49 c s w) := by
    intro w
    apply Prod.ext
    · simp only [phi, mod49QuotProj, rot49]
      rw [zmod49_mul_cast7_eq k₁ hdiv w.1]
      dsimp only [k₁]; ring
    · simp only [phi, mod49QuotProj, rot49, cast7, map_add, map_mul]
  have hpsi_proj : ∀ w : ZMod 49 × ZMod 49,
      psi (mod49QuotProj (some a) w) = mod49QuotProj none (rot49 c (-s) w) := by
    intro w
    apply Prod.ext
    · simp only [psi, mod49QuotProj, rot49]
      rw [zmod49_mul_cast7_eq k₁ hdiv w.2]
      dsimp only [k₁]; ring
    · simp only [psi, mod49QuotProj, rot49, cast7, map_sub, map_mul, map_neg, map_natCast,
        ZMod.natCast_zmod_val]
      ring
  have hlift_none : ∀ u : ZMod 49 × ZMod 7,
      ∃ w : ZMod 49 × ZMod 49, mod49QuotProj none w = u := fun u =>
    ⟨((u.2.val : ZMod 49), u.1), Prod.ext rfl (by simp [mod49QuotProj])⟩
  have hlift_some : ∀ u : ZMod 49 × ZMod 7,
      ∃ w : ZMod 49 × ZMod 49, mod49QuotProj (some a) w = u := fun u =>
    ⟨(u.1 + (a.val : ZMod 49) * (u.2.val : ZMod 49), (u.2.val : ZMod 49)),
      Prod.ext (by dsimp only [mod49QuotProj]; ring)
        (by simp [mod49QuotProj])⟩
  have hphi_sub : ∀ u v : ZMod 49 × ZMod 7, phi (u - v) = phi u - phi v := by
    intro u v
    obtain ⟨wu, rfl⟩ := hlift_none u
    obtain ⟨wv, rfl⟩ := hlift_none v
    rw [← mod49QuotProj_sub, hphi_proj, rot49_sub, mod49QuotProj_sub, hphi_proj, hphi_proj]
  have hpsi_sub : ∀ u v : ZMod 49 × ZMod 7, psi (u - v) = psi u - psi v := by
    intro u v
    obtain ⟨wu, rfl⟩ := hlift_some u
    obtain ⟨wv, rfl⟩ := hlift_some v
    rw [← mod49QuotProj_sub, hpsi_proj, rot49_sub, mod49QuotProj_sub, hpsi_proj, hpsi_proj]
  have hleft : ∀ u : ZMod 49 × ZMod 7, psi (phi u) = u := by
    intro u
    obtain ⟨w, rfl⟩ := hlift_none u
    rw [hphi_proj, hpsi_proj, rot49_inv_left hcs]
  have hright : ∀ u : ZMod 49 × ZMod 7, phi (psi u) = u := by
    intro u
    obtain ⟨w, rfl⟩ := hlift_some u
    rw [hpsi_proj, hphi_proj, rot49_inv_right hcs]
  exact {
    toFun := phi
    invFun := psi
    left_inv := hleft
    right_inv := hright
    map_rel_iff' := by
      intro u v
      change (Mod49QuotGraph (some a)).Adj (phi u) (phi v) ↔ (Mod49QuotGraph none).Adj u v
      rw [mod49QuotGraph_adj_iff, mod49QuotGraph_adj_iff]
      constructor
      · rintro ⟨w', hw', hwp⟩
        refine ⟨rot49 c (-s) w', ?_, ?_⟩
        · have hcs' : c ^ 2 + (-s) ^ 2 = 1 := by linear_combination hcs
          rw [zmodSqNorm49_rot49 hcs']; exact hw'
        · rw [← hpsi_proj, hwp, hpsi_sub, hleft, hleft]
      · rintro ⟨w, hw, hwp⟩
        refine ⟨rot49 c s w, by rw [zmodSqNorm49_rot49 hcs]; exact hw, ?_⟩
        rw [← hphi_proj, hwp, hphi_sub]
  }

/-- Closed-form neighbor predicate around `(0, 0)` in the `44`-regular quotient `Q_{1,0}`. -/
abbrev q10AdjZero (p : ZMod 49 × ZMod 7) : Prop :=
  (p.2 = 0 ∧ (p.1 = 1 ∨ p.1 = 48)) ∨
  ((p.2 = 1 ∨ p.2 = 6) ∧ ZMod.castHom (⟨7, rfl⟩ : 7 ∣ 49) (ZMod 7) p.1 = 0) ∨
  ((p.2 = 2 ∨ p.2 = 5) ∧
    (ZMod.castHom (⟨7, rfl⟩ : 7 ∣ 49) (ZMod 7) p.1 = 2 ∨
     ZMod.castHom (⟨7, rfl⟩ : 7 ∣ 49) (ZMod 7) p.1 = 5))

theorem q10AdjZero_iff (p : ZMod 49 × ZMod 7) :
    (∃ w : ZMod 49 × ZMod 49, zmodSqNorm 49 w = 1 ∧ mod49QuotProj none w = p) ↔
      q10AdjZero p := by
  have hsq0 : ∀ z : ZMod 49,
      ZMod.castHom (⟨7, rfl⟩ : 7 ∣ 49) (ZMod 7) z = 0 → z ^ 2 = 0 := by decide
  have hsq1 : ∀ y : ZMod 49, y ^ 2 = 1 → y = 1 ∨ y = 48 := by decide
  have hmod7 : ∀ a b : ZMod 7, a ^ 2 + b ^ 2 = 1 → a ≠ 0 →
      ((a = 1 ∨ a = 6) ∧ b = 0) ∨ ((a = 2 ∨ a = 5) ∧ (b = 2 ∨ b = 5)) := by decide
  constructor
  · rintro ⟨⟨x, y⟩, hnorm, hproj⟩
    have hy : y = p.1 := congrArg Prod.fst hproj
    have hx : ZMod.castHom (⟨7, rfl⟩ : 7 ∣ 49) (ZMod 7) x = p.2 := congrArg Prod.snd hproj
    rw [hy] at hnorm
    by_cases hp2 : p.2 = 0
    · left
      refine ⟨hp2, hsq1 p.1 ?_⟩
      have hx0 : x ^ 2 = 0 := hsq0 x (hx.trans hp2)
      change x ^ 2 + p.1 ^ 2 = 1 at hnorm
      linear_combination hnorm - hx0
    · right
      have hn7 := congrArg (ZMod.castHom (⟨7, rfl⟩ : 7 ∣ 49) (ZMod 7)) hnorm
      simp only [zmodSqNorm, map_add, map_pow, map_one, hx] at hn7
      exact hmod7 p.2 (ZMod.castHom (⟨7, rfl⟩ : 7 ∣ 49) (ZMod 7) p.1) hn7 hp2
  · rintro (⟨hp2, hp1 | hp1⟩ | ⟨hp2 | hp2, hp1⟩ | ⟨hp2, hp1⟩)
    · refine ⟨(0, p.1), ?_, Prod.ext rfl ?_⟩
      · change (0 : ZMod 49) ^ 2 + p.1 ^ 2 = 1
        rw [hp1]; decide
      · dsimp only [mod49QuotProj]; rw [hp2]; decide
    · refine ⟨(0, p.1), ?_, Prod.ext rfl ?_⟩
      · change (0 : ZMod 49) ^ 2 + p.1 ^ 2 = 1
        rw [hp1]; decide
      · dsimp only [mod49QuotProj]; rw [hp2]; decide
    · refine ⟨(1, p.1), ?_, Prod.ext rfl ?_⟩
      · change (1 : ZMod 49) ^ 2 + p.1 ^ 2 = 1
        rw [hsq0 p.1 hp1]; decide
      · dsimp only [mod49QuotProj]; rw [hp2]; decide
    · refine ⟨(48, p.1), ?_, Prod.ext rfl ?_⟩
      · change (48 : ZMod 49) ^ 2 + p.1 ^ 2 = 1
        rw [hsq0 p.1 hp1]; decide
      · dsimp only [mod49QuotProj]; rw [hp2]; decide
    · -- Hensel lift `x = xb + 7*T` with `x ≡ p.2 (mod 7)` and `x^2 + p.1^2 = 1 (mod 49)`
      let xb : ZMod 49 := (p.2.val : ZMod 49)
      have hcast_xb : ZMod.castHom (⟨7, rfl⟩ : 7 ∣ 49) (ZMod 7) xb = p.2 := by
        simp [xb]
      have hunit7 : p.2 ^ 2 + (ZMod.castHom (⟨7, rfl⟩ : 7 ∣ 49) (ZMod 7) p.1) ^ 2 = 1 := by
        rcases hp2 with h2 | h2 <;> rcases hp1 with h1 | h1 <;> rw [h2, h1] <;> decide
      have hres0 : ZMod.castHom (⟨7, rfl⟩ : 7 ∣ 49) (ZMod 7) (1 - xb ^ 2 - p.1 ^ 2) = 0 := by
        rw [map_sub, map_sub, map_one, map_pow, map_pow, hcast_xb]
        linear_combination -hunit7
      obtain ⟨r, hr⟩ := zmod49_eq_seven_mul_of_cast7 _ hres0
      have hc_ne : (2 : ZMod 7) * p.2 ≠ 0 := by
        rcases hp2 with h2 | h2 <;> rw [h2] <;> decide
      obtain ⟨t, ht⟩ := zmod7_exists_mul_eq _ r hc_ne
      let T : ZMod 49 := (t.val : ZMod 49)
      refine ⟨(xb + 7 * T, p.1), ?_, Prod.ext rfl ?_⟩
      · change (xb + 7 * T) ^ 2 + p.1 ^ 2 = 1
        have h49 : (49 : ZMod 49) = 0 := by decide
        have hlin0 : ZMod.castHom (⟨7, rfl⟩ : 7 ∣ 49) (ZMod 7)
            (2 * xb * T - (r.val : ZMod 49)) = 0 := by
          simp only [map_sub, map_mul, map_ofNat, map_natCast, ZMod.natCast_zmod_val,
            hcast_xb, T]
          linear_combination ht
        have h7lin := zmod49_seven_mul_eq_zero_of_cast7 _ hlin0
        have hexp : (xb + 7 * T) ^ 2 + p.1 ^ 2 - (xb ^ 2 + p.1 ^ 2 + 7 * (r.val : ZMod 49)) =
            7 * (2 * xb * T - (r.val : ZMod 49)) + 49 * T ^ 2 := by ring
        rw [h7lin, h49, zero_mul, add_zero] at hexp
        linear_combination hexp - hr
      · simp only [mod49QuotProj, map_add, map_mul, hcast_xb]
        have h70 : ZMod.castHom (⟨7, rfl⟩ : 7 ∣ 49) (ZMod 7) 7 = 0 := by decide
        rw [h70, zero_mul, add_zero]

theorem q10AdjZero_card : (Finset.univ.filter q10AdjZero).card = 44 := by
  have hcard0 : (Finset.univ.filter fun y : ZMod 49 => y = 1 ∨ y = 48).card = 2 := by decide
  have hcard1 : (Finset.univ.filter fun y : ZMod 49 =>
      ZMod.castHom (⟨7, rfl⟩ : 7 ∣ 49) (ZMod 7) y = 0).card = 7 := by decide
  have hcard2 : (Finset.univ.filter fun y : ZMod 49 =>
      ZMod.castHom (⟨7, rfl⟩ : 7 ∣ 49) (ZMod 7) y = 2 ∨
      ZMod.castHom (⟨7, rfl⟩ : 7 ∣ 49) (ZMod 7) y = 5).card = 14 := by decide
  have hfib : ∀ (b : ZMod 7) (P : ZMod 49 → Prop) [DecidablePred P],
      (∀ y : ZMod 49, q10AdjZero (y, b) ↔ P y) →
      ((Finset.univ.filter q10AdjZero).filter fun p => p.2 = b).card =
        (Finset.univ.filter P).card := by
    intro b P _ hP
    refine Finset.card_bij (fun p _ => p.1) ?_ ?_ ?_
    · intro p hp
      rcases mem_filter.mp hp with ⟨hpq, hpb⟩
      have hq := (mem_filter.mp hpq).2
      have hpair : (p.1, b) = p := Prod.ext rfl hpb.symm
      rw [← hpair] at hq
      exact mem_filter.mpr ⟨mem_univ _, (hP p.1).mp hq⟩
    · intro p₁ hp₁ p₂ hp₂ heq
      exact Prod.ext heq ((mem_filter.mp hp₁).2.trans (mem_filter.mp hp₂).2.symm)
    · intro y hy
      refine ⟨(y, b), mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,
        (hP y).mpr (mem_filter.mp hy).2⟩, rfl⟩, rfl⟩
  have hpart := Finset.card_eq_sum_card_fiberwise
    (f := Prod.snd) (s := Finset.univ.filter q10AdjZero) (t := Finset.univ)
    (fun _ _ => mem_univ _)
  rw [hpart]
  have hval : ∀ b : ZMod 7,
      ((Finset.univ.filter q10AdjZero).filter fun p => p.2 = b).card =
        if b = 0 then 2 else if b = 1 ∨ b = 6 then 7 else if b = 2 ∨ b = 5 then 14 else 0 := by
    intro b
    have hb7 : b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3 ∨ b = 4 ∨ b = 5 ∨ b = 6 := by revert b; decide
    rcases hb7 with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [hfib 0 (fun y => y = 1 ∨ y = 48) (by intro y; revert y; decide), hcard0]; decide
    · rw [hfib 1 (fun y => ZMod.castHom (⟨7, rfl⟩ : 7 ∣ 49) (ZMod 7) y = 0)
        (by intro y; revert y; decide), hcard1]; decide
    · rw [hfib 2 (fun y => ZMod.castHom (⟨7, rfl⟩ : 7 ∣ 49) (ZMod 7) y = 2 ∨
        ZMod.castHom (⟨7, rfl⟩ : 7 ∣ 49) (ZMod 7) y = 5)
        (by intro y; revert y; decide), hcard2]; decide
    · rw [hfib 3 (fun _ => False) (by intro y; revert y; decide)]; decide
    · rw [hfib 4 (fun _ => False) (by intro y; revert y; decide)]; decide
    · rw [hfib 5 (fun y => ZMod.castHom (⟨7, rfl⟩ : 7 ∣ 49) (ZMod 7) y = 2 ∨
        ZMod.castHom (⟨7, rfl⟩ : 7 ∣ 49) (ZMod 7) y = 5)
        (by intro y; revert y; decide), hcard2]; decide
    · rw [hfib 6 (fun y => ZMod.castHom (⟨7, rfl⟩ : 7 ∣ 49) (ZMod 7) y = 0)
        (by intro y; revert y; decide), hcard1]; decide
  rw [Finset.sum_congr rfl fun b _ => hval b]
  decide

theorem q10_regular (u : ZMod 49 × ZMod 7) :
    ∃ S : Finset (ZMod 49 × ZMod 7), S.card = 44 ∧ ∀ v, v ∈ S ↔ (Mod49QuotGraph none).Adj u v := by
  let S : Finset (ZMod 49 × ZMod 7) := (Finset.univ.filter q10AdjZero).image fun p => u - p
  refine ⟨S, ?_, ?_⟩
  · dsimp only [S]
    rw [Finset.card_image_of_injective _ (fun p₁ p₂ h => by
      have := congrArg (fun x => u - x) h
      simpa using this)]
    exact q10AdjZero_card
  · intro v
    dsimp only [S]
    rw [Finset.mem_image, mod49QuotGraph_adj_iff, q10AdjZero_iff]
    constructor
    · rintro ⟨p, hp, rfl⟩
      have hp' := (mem_filter.mp hp).2
      have hsub : u - (u - p) = p := by abel
      rwa [hsub]
    · intro hv
      refine ⟨u - v, mem_filter.mpr ⟨mem_univ _, hv⟩, by abel⟩

/-- **Mod-49 Order-7 Quotient Classification (Part 2 — The 4 Exceptional Directions):**
Every remaining direction `d ∈ {none, some 0, some 1, some 6}` (`(1, 0), (0, 1), (1, 1), (6, 1)`)
is explicitly `SO₂(ℤ/49ℤ)`-isomorphic to `Q_{1,0}` (`d = none`), `44`-regular, and admits a
fractional coloring of weight `7 / 2` via reduction to `UD(𝔽₇²)`. -/
theorem mod49_quot_exceptional_iso_q10 (d : Option (ZMod 7))
    (hd : d = none ∨ d = some 0 ∨ d = some 1 ∨ d = some 6) :
    Nonempty (Mod49QuotGraph none ≃g Mod49QuotGraph d) ∧
    (∀ u : ZMod 49 × ZMod 7,
      ∃ S : Finset (ZMod 49 × ZMod 7), S.card = 44 ∧ ∀ v, v ∈ S ↔ (Mod49QuotGraph d).Adj u v) ∧
    (∃ fc : FractionalColoring (Mod49QuotGraph d), fc.totalWeight = 7 / 2) := by
  have hiso : Nonempty (Mod49QuotGraph none ≃g Mod49QuotGraph d) := by
    rcases hd with rfl | rfl | rfl | rfl
    · exact ⟨{
        toFun := id
        invFun := id
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_rel_iff' := Iff.rfl
      }⟩
    · exact ⟨mod49QuotIsoOfRot 0 0 1 (by decide) (by decide)⟩
    · exact ⟨mod49QuotIsoOfRot 1 37 2 (by decide) (by decide)⟩
    · exact ⟨mod49QuotIsoOfRot 6 37 47 (by decide) (by decide)⟩
  obtain ⟨φ⟩ := hiso
  refine ⟨⟨φ⟩, ?_, mod49QuotGraph_le_seven_halves d⟩
  intro u
  obtain ⟨S₀, hS₀_card, hS₀_iff⟩ := q10_regular (φ.symm u)
  refine ⟨S₀.image φ, ?_, ?_⟩
  · rw [Finset.card_image_of_injective S₀ φ.injective, hS₀_card]
  · intro v
    rw [Finset.mem_image]
    constructor
    · rintro ⟨w, hw, rfl⟩
      have hadj0 : (Mod49QuotGraph none).Adj (φ.symm u) w := (hS₀_iff w).mp hw
      have hadj := φ.map_rel_iff.mpr hadj0
      rwa [φ.apply_symm_apply u] at hadj
    · intro hadj
      refine ⟨φ.symm v, (hS₀_iff (φ.symm v)).mpr ?_, φ.apply_symm_apply v⟩
      exact φ.symm.map_rel_iff.mpr hadj

private theorem zmod49_no_step_card_le_24 (S : Finset (ZMod 49))
    (hS : ∀ a ∈ S, ∀ b ∈ S, a - b ≠ 1) : S.card ≤ 24 := by
  let f : ZMod 49 → ZMod 49 := fun y => y + 1
  have hfinj : Function.Injective f := fun x y hxy => by
    dsimp only [f] at hxy
    linear_combination hxy
  have hdisj : Disjoint S (S.image f) := by
    rw [Finset.disjoint_left]
    intro x hx hxim
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hxim
    exact hS (b + 1) hx b hb (by ring)
  have hunion : (S ∪ S.image f).card ≤ 49 :=
    (Finset.card_le_univ _).trans_eq (ZMod.card 49)
  rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective S hfinj] at hunion
  omega

private theorem zmod49_proper_mod7_exists_indep (S : Finset (ZMod 49))
    (hS : ∀ a ∈ S, ∀ b ∈ S, a - b ≠ 1) (m : ZMod 7)
    (hm : m ∉ S.image (ZMod.castHom (⟨7, rfl⟩ : 7 ∣ 49) (ZMod 7))) :
    ∃ A : Finset (ZMod 7),
      A ⊆ S.image (ZMod.castHom (⟨7, rfl⟩ : 7 ∣ 49) (ZMod 7)) ∧
      (∀ a ∈ A, ∀ b ∈ A, a - b ≠ 1) ∧
      S.card ≤ 7 * A.card := by
  let cast7 := ZMod.castHom (⟨7, rfl⟩ : 7 ∣ 49) (ZMod 7)
  let enc : Fin 7 × Fin 7 → ZMod 49 := fun kj =>
    ((m.val + 7 * kj.1.val + kj.2.val : ℕ) : ZMod 49)
  have hcast_enc : ∀ kj : Fin 7 × Fin 7, cast7 (enc kj) = m + (kj.2.val : ZMod 7) := by
    intro kj
    dsimp only [enc, cast7]
    rw [map_natCast, Nat.cast_add, Nat.cast_add, Nat.cast_mul, ZMod.natCast_zmod_val]
    have h70 : ((7 : ℕ) : ZMod 7) = 0 := by decide
    rw [h70, zero_mul, add_zero]
  have henc_inj : Function.Injective enc := by
    intro p q hpq
    have hsub : ((7 * p.1.val + p.2.val : ℕ) : ZMod 49) =
        ((7 * q.1.val + q.2.val : ℕ) : ZMod 49) := by
      dsimp only [enc] at hpq
      have hp' : ((m.val + 7 * p.1.val + p.2.val : ℕ) : ZMod 49) =
          (m.val : ZMod 49) + ((7 * p.1.val + p.2.val : ℕ) : ZMod 49) := by
        rw [Nat.add_assoc, Nat.cast_add]
      have hq' : ((m.val + 7 * q.1.val + q.2.val : ℕ) : ZMod 49) =
          (m.val : ZMod 49) + ((7 * q.1.val + q.2.val : ℕ) : ZMod 49) := by
        rw [Nat.add_assoc, Nat.cast_add]
      rw [hp', hq'] at hpq
      linear_combination hpq
    have hp1 := p.1.isLt; have hp2 := p.2.isLt; have hq1 := q.1.isLt; have hq2 := q.2.isLt
    have hv := congrArg ZMod.val hsub
    rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hv
    exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
  have henc_surj : ∀ y : ZMod 49, ∃ kj : Fin 7 × Fin 7, enc kj = y := by
    intro y
    let d : ZMod 49 := y - (m.val : ZMod 49)
    have hd : d.val < 49 := ZMod.val_lt d
    refine ⟨(⟨d.val / 7, by omega⟩, ⟨d.val % 7, by omega⟩), ?_⟩
    dsimp only [enc]
    have hdm : 7 * (d.val / 7) + d.val % 7 = d.val := Nat.div_add_mod d.val 7
    rw [Nat.add_assoc, hdm, Nat.cast_add, ZMod.natCast_zmod_val]
    dsimp only [d]; ring
  let T : Finset (Fin 7 × Fin 7) := Finset.univ.filter fun kj => enc kj ∈ S
  let J : Fin 7 → Finset (Fin 7) := fun k => Finset.univ.filter fun j : Fin 7 => enc (k, j) ∈ S
  let A : Fin 7 → Finset (ZMod 7) := fun k => (J k).image fun j : Fin 7 => m + (j.val : ZMod 7)
  have hT_card : T.card = S.card := by
    refine Finset.card_bij (fun kj _ => enc kj) ?_ ?_ ?_
    · intro kj hkj; exact (mem_filter.mp hkj).2
    · intro p _ q _ hpq; exact henc_inj hpq
    · intro y hy
      obtain ⟨kj, rfl⟩ := henc_surj y
      exact ⟨kj, mem_filter.mpr ⟨mem_univ _, hy⟩, rfl⟩
  have hA_card : ∀ k : Fin 7, (A k).card = (J k).card := by
    intro k
    refine Finset.card_image_of_injective (J k) ?_
    intro j₁ j₂ heq
    have hz : (j₁.val : ZMod 7) = (j₂.val : ZMod 7) := by linear_combination heq
    have hv := congrArg ZMod.val hz
    rw [ZMod.val_natCast_of_lt j₁.isLt, ZMod.val_natCast_of_lt j₂.isLt] at hv
    exact Fin.ext hv
  have hfib_J : ∀ k : Fin 7, (T.filter fun kj => kj.1 = k).card = (J k).card := by
    intro k
    refine Finset.card_bij (fun kj _ => kj.2) ?_ ?_ ?_
    · intro kj hkj
      rcases mem_filter.mp hkj with ⟨hkjT, hk⟩
      have hmemS : enc kj ∈ S := (mem_filter.mp hkjT).2
      have hpair : (k, kj.2) = kj := Prod.ext hk.symm rfl
      rw [← hpair] at hmemS
      exact mem_filter.mpr ⟨mem_univ _, hmemS⟩
    · intro p hp q hq h2
      exact Prod.ext ((mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm) h2
    · intro j hj
      exact ⟨(k, j), mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hj).2⟩, rfl⟩, rfl⟩
  have hcard_sum : ∑ k : Fin 7, (A k).card = S.card := by
    rw [← hT_card, Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (s := T) (t := Finset.univ)
      (fun _ _ => mem_univ _)]
    exact Finset.sum_congr rfl fun k _ => (hA_card k).trans (hfib_J k).symm
  have hex_k : ∃ k₀ : Fin 7, S.card ≤ 7 * (A k₀).card := by
    by_contra h
    push Not at h
    have hle : ∑ k : Fin 7, (7 * (A k).card + 1) ≤ ∑ _k : Fin 7, S.card :=
      Finset.sum_le_sum fun k _ => by have := h k; omega
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, hcard_sum] at hle
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at hle
    omega
  obtain ⟨k₀, hk₀⟩ := hex_k
  refine ⟨A k₀, ?_, ?_, hk₀⟩
  · intro b hb
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hb
    have hmemS : enc (k₀, j) ∈ S := (mem_filter.mp hj).2
    exact Finset.mem_image.mpr ⟨enc (k₀, j), hmemS, hcast_enc (k₀, j)⟩
  · intro a ha b hb hab
    obtain ⟨j₁, hj₁, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨j₂, hj₂, rfl⟩ := Finset.mem_image.mp hb
    have hS1 : enc (k₀, j₁) ∈ S := (mem_filter.mp hj₁).2
    have hS2 : enc (k₀, j₂) ∈ S := (mem_filter.mp hj₂).2
    have hj1_ne0 : j₁.val ≠ 0 := by
      intro h0
      have hc : cast7 (enc (k₀, j₁)) = m := by
        rw [hcast_enc (k₀, j₁), h0, Nat.cast_zero, add_zero]
      exact hm (Finset.mem_image.mpr ⟨enc (k₀, j₁), hS1, hc⟩)
    have hdiff7 : (j₁.val : ZMod 7) = ((j₂.val + 1 : ℕ) : ZMod 7) := by
      rw [Nat.cast_add, Nat.cast_one]
      linear_combination hab
    have hj2_lt6 : j₂.val < 6 := by
      by_contra hge
      have hj2_eq6 : j₂.val = 6 := by have := j₂.isLt; omega
      rw [hj2_eq6] at hdiff7
      have h70 : ((6 + 1 : ℕ) : ZMod 7) = 0 := by decide
      rw [h70] at hdiff7
      have hv := congrArg ZMod.val hdiff7
      rw [ZMod.val_natCast_of_lt j₁.isLt] at hv
      exact hj1_ne0 (hv.trans (by decide))
    have hj_succ : j₁.val = j₂.val + 1 := by
      have hv := congrArg ZMod.val hdiff7
      rw [ZMod.val_natCast_of_lt j₁.isLt, ZMod.val_natCast_of_lt (by omega)] at hv
      exact hv
    have henc_diff : enc (k₀, j₁) - enc (k₀, j₂) = 1 := by
      dsimp only [enc]
      rw [hj_succ]
      simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_one]
      ring
    exact hS (enc (k₀, j₁)) hS1 (enc (k₀, j₂)) hS2 henc_diff

/-- Elementary pure-kernel reduction to `ud7_alpha_le_14` proving `α(Q_{1,0}) ≤ 98`. -/
theorem q10_alpha_le_98 (I : Finset (ZMod 49 × ZMod 7))
    (hI : IsIndepSet (Mod49QuotGraph none) I) : I.card ≤ 98 := by
  let cast7 := ZMod.castHom (⟨7, rfl⟩ : 7 ∣ 49) (ZMod 7)
  let row : ZMod 7 → Finset (ZMod 49) := fun r => (I.filter fun p => p.2 = r).image Prod.fst
  let res : ZMod 7 → Finset (ZMod 7) := fun r => (row r).image cast7
  have hrow_card : ∀ r : ZMod 7, (I.filter fun p => p.2 = r).card = (row r).card := by
    intro r
    symm
    refine Finset.card_image_of_injOn ?_
    intro p hp q hq h1
    exact Prod.ext h1 ((mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm)
  have hrow_mem : ∀ (r : ZMod 7) (y : ZMod 49), y ∈ row r ↔ (y, r) ∈ I := by
    intro r y
    simp only [row, Finset.mem_image, mem_filter]
    constructor
    · rintro ⟨⟨y', r'⟩, ⟨hmem, rfl⟩, rfl⟩; exact hmem
    · intro hmem; exact ⟨(y, r), ⟨hmem, rfl⟩, rfl⟩
  have hrow_noadj : ∀ r : ZMod 7, ∀ a ∈ row r, ∀ b ∈ row r, a - b ≠ 1 := by
    intro r a ha b hb hab
    have haI : (a, r) ∈ I := (hrow_mem r a).mp ha
    have hbI : (b, r) ∈ I := (hrow_mem r b).mp hb
    have hadj : (Mod49QuotGraph none).Adj (a, r) (b, r) := by
      rw [mod49QuotGraph_adj_iff, q10AdjZero_iff]
      exact Or.inl ⟨sub_self r, Or.inl hab⟩
    exact hI haI hbI hadj
  have hrow_le_24 : ∀ r : ZMod 7, (row r).card ≤ 24 := fun r =>
    zmod49_no_step_card_le_24 (row r) (hrow_noadj r)
  have hI_part : I.card = ∑ r : ZMod 7, (row r).card := by
    rw [Finset.card_eq_sum_card_fiberwise (f := Prod.snd) (s := I) (t := Finset.univ)
      (fun _ _ => mem_univ _)]
    exact Finset.sum_congr rfl fun r _ => hrow_card r
  by_cases hfull : ∃ r₀ : ZMod 7, res r₀ = Finset.univ
  · obtain ⟨r₀, hr₀⟩ := hfull
    have hempty : ∀ r : ZMod 7,
        (r - r₀ = 1 ∨ r - r₀ = 6) ∨ (r - r₀ = 2 ∨ r - r₀ = 5) → (row r).card = 0 := by
      intro r hr
      by_contra hne
      obtain ⟨y, hy⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hne)
      rcases hr with h16 | h25
      · have hmem : cast7 y ∈ res r₀ := by rw [hr₀]; exact mem_univ _
        obtain ⟨y₀, hy₀, hcy⟩ := Finset.mem_image.mp hmem
        have hdiff0 : cast7 (y - y₀) = 0 := by rw [map_sub, hcy, sub_self]
        have hadj : (Mod49QuotGraph none).Adj (y, r) (y₀, r₀) := by
          rw [mod49QuotGraph_adj_iff, q10AdjZero_iff]
          exact Or.inr (Or.inl ⟨h16, hdiff0⟩)
        exact hI ((hrow_mem r y).mp hy) ((hrow_mem r₀ y₀).mp hy₀) hadj
      · have hmem : cast7 y - 2 ∈ res r₀ := by rw [hr₀]; exact mem_univ _
        obtain ⟨y₀, hy₀, hcy⟩ := Finset.mem_image.mp hmem
        have hdiff2 : cast7 (y - y₀) = 2 := by rw [map_sub, hcy]; ring
        have hadj : (Mod49QuotGraph none).Adj (y, r) (y₀, r₀) := by
          rw [mod49QuotGraph_adj_iff, q10AdjZero_iff]
          exact Or.inr (Or.inr ⟨h25, Or.inl hdiff2⟩)
        exact hI ((hrow_mem r y).mp hy) ((hrow_mem r₀ y₀).mp hy₀) hadj
    have hsub_rows : ∀ r : ZMod 7, r ≠ r₀ → r ≠ r₀ + 3 → r ≠ r₀ + 4 → (row r).card = 0 := by
      intro r h0 h3 h4
      have hd7 : ∀ d : ZMod 7, d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 := by decide
      have hcases : (r - r₀ = 1 ∨ r - r₀ = 6) ∨ (r - r₀ = 2 ∨ r - r₀ = 5) := by
        rcases hd7 (r - r₀) with hd | hd | hd | hd | hd | hd | hd
        · exact absurd (by linear_combination hd) h0
        · exact Or.inl (Or.inl hd)
        · exact Or.inr (Or.inl hd)
        · exact absurd (by linear_combination hd) h3
        · exact absurd (by linear_combination hd) h4
        · exact Or.inr (Or.inr hd)
        · exact Or.inl (Or.inr hd)
      exact hempty r hcases
    calc I.card
        = ∑ r : ZMod 7, (row r).card := hI_part
      _ ≤ ∑ r : ZMod 7,
            if r ∈ ({r₀, r₀ + 3, r₀ + 4} : Finset (ZMod 7)) then 24 else 0 := by
          refine Finset.sum_le_sum fun r _ => ?_
          by_cases hmem : r ∈ ({r₀, r₀ + 3, r₀ + 4} : Finset (ZMod 7))
          · simp only [hmem, ↓reduceIte]; exact hrow_le_24 r
          · simp only [hmem, ↓reduceIte]
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hmem
            rw [hsub_rows r hmem.1 hmem.2.1 hmem.2.2]
      _ = ({r₀, r₀ + 3, r₀ + 4} : Finset (ZMod 7)).card * 24 := by
          rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, smul_eq_mul]
      _ = 3 * 24 := by
          have h3 : ({r₀, r₀ + 3, r₀ + 4} : Finset (ZMod 7)).card = 3 :=
            (by decide : ∀ x : ZMod 7, ({x, x + 3, x + 4} : Finset (ZMod 7)).card = 3) r₀
          rw [h3]
      _ ≤ 98 := by decide
  · push Not at hfull
    have hex_m : ∀ r : ZMod 7, ∃ m : ZMod 7, m ∉ res r := by
      intro r
      by_contra h
      push Not at h
      exact hfull r (Finset.ext fun x => ⟨fun _ => mem_univ x, fun _ => h x⟩)
    choose m hm using hex_m
    have hex_A : ∀ r : ZMod 7, ∃ A : Finset (ZMod 7),
        A ⊆ res r ∧ (∀ a ∈ A, ∀ b ∈ A, a - b ≠ 1) ∧ (row r).card ≤ 7 * A.card := fun r =>
      zmod49_proper_mod7_exists_indep (row r) (hrow_noadj r) (m r) (hm r)
    choose A hA using hex_A
    have hA_sub : ∀ r : ZMod 7, A r ⊆ res r := fun r => (hA r).1
    have hA_indep : ∀ r : ZMod 7, ∀ a ∈ A r, ∀ b ∈ A r, a - b ≠ 1 := fun r => (hA r).2.1
    have hA_card : ∀ r : ZMod 7, (row r).card ≤ 7 * (A r).card := fun r => (hA r).2.2
    let J : Finset (ZMod 7 × ZMod 7) := Finset.univ.filter fun p : ZMod 7 × ZMod 7 => p.2 ∈ A p.1
    have hJ_card : J.card = ∑ r : ZMod 7, (A r).card := by
      rw [Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (s := J) (t := Finset.univ)
        (fun _ _ => mem_univ _)]
      refine Finset.sum_congr rfl fun r _ => ?_
      refine Finset.card_bij (fun p _ => p.2) ?_ ?_ ?_
      · intro p hp
        rcases mem_filter.mp hp with ⟨hpJ, hpr⟩
        have hpA : p.2 ∈ A p.1 := (mem_filter.mp hpJ).2
        rwa [hpr] at hpA
      · intro p hp q hq h2
        exact Prod.ext ((mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm) h2
      · intro b hb
        exact ⟨(r, b), mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hb⟩, rfl⟩, rfl⟩
    have hJ_indep : IsIndepSet UD7 J := by
      intro p hp q hq hadj
      have hpA : p.2 ∈ A p.1 := (mem_filter.mp hp).2
      have hqA : q.2 ∈ A q.1 := (mem_filter.mp hq).2
      change (p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2 = 1 at hadj
      by_cases hr : p.1 = q.1
      · rw [hr, sub_self, zero_pow (by decide), zero_add] at hadj
        have h16 : ∀ d : ZMod 7, d ^ 2 = 1 → d = 1 ∨ d = 6 := by decide
        rw [hr] at hpA
        rcases h16 (p.2 - q.2) hadj with h1 | h6
        · exact hA_indep q.1 p.2 hpA q.2 hqA h1
        · have h6' : -(6 : ZMod 7) = 1 := by decide
          exact hA_indep q.1 q.2 hqA p.2 hpA (by linear_combination -h6 + h6')
      · have hne0 : p.1 - q.1 ≠ 0 := sub_ne_zero.mpr hr
        have hmod7 : ∀ a b : ZMod 7, a ^ 2 + b ^ 2 = 1 → a ≠ 0 →
            ((a = 1 ∨ a = 6) ∧ b = 0) ∨ ((a = 2 ∨ a = 5) ∧ (b = 2 ∨ b = 5)) := by decide
        have hstep := hmod7 (p.1 - q.1) (p.2 - q.2) hadj hne0
        obtain ⟨y₁, hy₁, hcy₁⟩ := Finset.mem_image.mp (hA_sub p.1 hpA)
        obtain ⟨y₂, hy₂, hcy₂⟩ := Finset.mem_image.mp (hA_sub q.1 hqA)
        have hcdiff : cast7 (y₁ - y₂) = p.2 - q.2 := by rw [map_sub, hcy₁, hcy₂]
        have hq10 : (Mod49QuotGraph none).Adj (y₁, p.1) (y₂, q.1) := by
          rw [mod49QuotGraph_adj_iff, q10AdjZero_iff]
          right
          rcases hstep with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact Or.inl ⟨h1, hcdiff.trans h2⟩
          · exact Or.inr ⟨h1, h2.imp (fun h => hcdiff.trans h) (fun h => hcdiff.trans h)⟩
        exact hI ((hrow_mem p.1 y₁).mp hy₁) ((hrow_mem q.1 y₂).mp hy₂) hq10
    have hJle : J.card ≤ 14 := ud7_alpha_le_14 J hJ_indep
    calc I.card
        = ∑ r : ZMod 7, (row r).card := hI_part
      _ ≤ ∑ r : ZMod 7, 7 * (A r).card := Finset.sum_le_sum fun r _ => hA_card r
      _ = 7 * ∑ r : ZMod 7, (A r).card := (Finset.mul_sum _ _ _).symm
      _ = 7 * J.card := by rw [hJ_card]
      _ ≤ 7 * 14 := Nat.mul_le_mul_left 7 hJle
      _ = 98 := by decide

/-- Explicit `14`-vertex independent set in `UD(𝔽₇²)` attaining `α(UD(𝔽₇²)) = 14`. -/
def ud7Witness14 : Finset (ZMod 7 × ZMod 7) :=
  Finset.univ.filter fun p : ZMod 7 × ZMod 7 => ud7Proj p = 0 ∨ ud7Proj p = 3

theorem ud7Witness14_card : ud7Witness14.card = 14 := by decide

theorem ud7Witness14_indep : IsIndepSet (UDPrimeGraph 7) ud7Witness14 := by
  rw [UDPrimeGraph_7_eq]
  intro u hu v hv hadj
  have hstep := ud7Proj_step_mem (u - v) hadj
  have hdiff : ud7Proj u - ud7Proj v = ud7Proj (u - v) := by
    change (u.1 + 2 * u.2) - (v.1 + 2 * v.2) = (u.1 - v.1) + 2 * (u.2 - v.2); ring
  have hu' := (mem_filter.mp hu).2
  have hv' := (mem_filter.mp hv).2
  rcases hu' with hu0 | hu3 <;> rcases hv' with hv0 | hv3
  · exact hstep.1 (by rw [← hdiff, hu0, hv0, sub_self])
  · exact hstep.2.2 (by rw [← hdiff, hu0, hv3]; decide)
  · exact hstep.2.1 (by rw [← hdiff, hu3, hv0]; decide)
  · exact hstep.1 (by rw [← hdiff, hu3, hv3, sub_self])

/-- Pullback `98`-vertex independent set in `Mod49QuotGraph d` attaining `α(Q_d) = 98`
for every order-`7` direction `d : Option (ZMod 7)`. -/
def mod49Witness98 (d : Option (ZMod 7)) : Finset (ZMod 49 × ZMod 7) :=
  Finset.univ.filter fun u : ZMod 49 × ZMod 7 => mod49QuotToMod7 d u ∈ ud7Witness14

theorem mod49Witness98_indep (d : Option (ZMod 7)) :
    IsIndepSet (Mod49QuotGraph d) (mod49Witness98 d) :=
  IsIndepSet.preimage (mod49QuotToMod7Hom d) ud7Witness14_indep

theorem mod49Witness98_card (d : Option (ZMod 7)) : (mod49Witness98 d).card = 98 := by
  have hpart := Finset.card_eq_sum_card_fiberwise
    (f := mod49QuotToMod7 d) (s := mod49Witness98 d) (t := ud7Witness14)
    (fun u hu => (mem_filter.mp hu).2)
  have hfib_eq : ∀ q ∈ ud7Witness14,
      ((mod49Witness98 d).filter fun u => mod49QuotToMod7 d u = q).card = 7 := by
    intro q hq
    have hfeq : ((mod49Witness98 d).filter fun u => mod49QuotToMod7 d u = q) =
        Finset.univ.filter (fun u => mod49QuotToMod7 d u = q) := by
      ext u
      simp only [mod49Witness98, mem_filter, mem_univ, true_and]
      exact ⟨fun h => h.2, fun h => ⟨h ▸ hq, h⟩⟩
    rw [hfeq, mod49QuotToMod7_fiber_card d q]
  calc (mod49Witness98 d).card
      = ∑ q ∈ ud7Witness14, ((mod49Witness98 d).filter fun u => mod49QuotToMod7 d u = q).card :=
          hpart
    _ = ∑ _q ∈ ud7Witness14, 7 := Finset.sum_congr rfl hfib_eq
    _ = ud7Witness14.card * 7 := by rw [Finset.sum_const, smul_eq_mul]
    _ = 14 * 7 := by rw [ud7Witness14_card]
    _ = 98 := by decide

/-- **Complete Mod-49 Order-7 Quotient Exact Independence & Fractional Chromatic Number:**
Across ALL `8` order-`7` directions `d : Option (ZMod 7)` in `ℙ¹(𝔽₇)` (both the `4` blowup
directions and the `4` exceptional `44`-regular directions isomorphic to `Q_{1,0}`),
`Mod49QuotGraph d` (`343` vertices) has exact independence number `α(Mod49QuotGraph d) = 98`
and exact fractional chromatic number `χ_f(Mod49QuotGraph d) = 7 / 2`. -/
theorem mod49_quot_all_alpha_98_and_chi_f_exact (d : Option (ZMod 7)) :
    (∀ I : Finset (ZMod 49 × ZMod 7), IsIndepSet (Mod49QuotGraph d) I → I.card ≤ 98) ∧
    (∃ I : Finset (ZMod 49 × ZMod 7), IsIndepSet (Mod49QuotGraph d) I ∧ I.card = 98) ∧
    HasFractionalChromaticNumber (Mod49QuotGraph d) (7 / 2) := by
  have hcases :
      (d = some 2 ∨ d = some 3 ∨ d = some 4 ∨ d = some 5) ∨
      (d = none ∨ d = some 0 ∨ d = some 1 ∨ d = some 6) := by
    revert d; decide
  have halpha : ∀ I : Finset (ZMod 49 × ZMod 7), IsIndepSet (Mod49QuotGraph d) I → I.card ≤ 98 := by
    rcases hcases with hd_blow | hd_exc
    · obtain ⟨hadj_iff, hfib, _, _⟩ := mod49_quot_blowup_classification d hd_blow
      intro I hI
      let J : Finset (ZMod 7 × ZMod 7) := I.image (mod49QuotToMod7 d)
      have hJind : IsIndepSet (UDPrimeGraph 7) J := by
        intro q₁ hq₁ q₂ hq₂ hqadj
        obtain ⟨u₁, hu₁, rfl⟩ := Finset.mem_image.mp hq₁
        obtain ⟨u₂, hu₂, rfl⟩ := Finset.mem_image.mp hq₂
        exact hI hu₁ hu₂ ((hadj_iff u₁ u₂).mpr hqadj)
      have hJle : J.card ≤ 14 := ud7_alpha_le_14_spec J hJind
      have hpart := Finset.card_eq_sum_card_fiberwise
        (f := mod49QuotToMod7 d) (s := I) (t := J)
        (fun u hu => Finset.mem_image_of_mem _ hu)
      rw [hpart]
      calc ∑ q ∈ J, (I.filter fun u => mod49QuotToMod7 d u = q).card
          ≤ ∑ _q ∈ J, 7 := Finset.sum_le_sum fun q _ => by
            calc (I.filter fun u => mod49QuotToMod7 d u = q).card
                ≤ (Finset.univ.filter fun u => mod49QuotToMod7 d u = q).card :=
                  Finset.card_le_card (fun u hu =>
                    mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hu).2⟩)
              _ = 7 := hfib q
        _ = J.card * 7 := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ 14 * 7 := Nat.mul_le_mul_right 7 hJle
        _ = 98 := by decide
    · obtain ⟨⟨φ⟩, _, _⟩ := mod49_quot_exceptional_iso_q10 d hd_exc
      intro I hI
      let I₀ : Finset (ZMod 49 × ZMod 7) := I.image φ.symm
      have hI₀_card : I₀.card = I.card := Finset.card_image_of_injective I φ.symm.injective
      have hI₀_indep : IsIndepSet (Mod49QuotGraph none) I₀ := by
        intro u hu v hv hadj
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hu
        obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hv
        exact hI ha hb (φ.symm.map_rel_iff.mp hadj)
      rw [← hI₀_card]
      exact q10_alpha_le_98 I₀ hI₀_indep
  obtain ⟨fc, hfc⟩ := mod49QuotGraph_le_seven_halves d
  refine ⟨halpha, ⟨mod49Witness98 d, mod49Witness98_indep d, mod49Witness98_card d⟩,
    hasFractionalChromaticNumber_of_primal_dual fc hfc
      (FractionalClique.ofUniformAlpha 98 (by decide) halpha) ?_⟩
  rw [FractionalClique.ofUniformAlpha_totalWeight]
  have hcard : Fintype.card (ZMod 49 × ZMod 7) = 343 := by
    simp [Fintype.card_prod, ZMod.card]
  rw [hcard]; norm_num

end Mod49Quotients

/-! ## 5. Exact `T / 5T` (`α = 7`, `χ_f = 25 / 7`) and `T / 4T` (`α = 4`, Even 4-Coloring) -/

section SmallToriExact

theorem fin5_no_adj_card_le_two (S : Finset (Fin 5))
    (hS : ∀ a ∈ S, ∀ b ∈ S, (a.val + 1) % 5 ≠ b.val) : S.card ≤ 2 := by
  let f : Fin 5 → Fin 5 := fun j => ⟨(j.val + 1) % 5, by omega⟩
  have hfinj : Function.Injective f := by
    intro x y hxy
    have hv : (x.val + 1) % 5 = (y.val + 1) % 5 := congrArg Fin.val hxy
    have hx := x.isLt; have hy := y.isLt
    exact Fin.ext (by omega)
  have hdisj : Disjoint S (S.image f) := by
    rw [Finset.disjoint_left]
    intro x hx hxim
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hxim
    exact hS a ha (f a) hx rfl
  have hunion : (S ∪ S.image f).card ≤ 5 :=
    (Finset.card_le_univ _).trans_eq (Fintype.card_fin 5)
  rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective S hfinj] at hunion
  omega

/-- Pure row-counting proof that `α(T / 5T) ≤ 7`: every row is a `C₅` (size `≤ 2`), a size-`2`
row forbids `4` vertices in the next row (forcing size `≤ 1`), so size-`2` rows form an
independent set in the `C₅` of rows (`≤ 2` such rows), yielding `|I| ≤ 5 + 2 = 7`. -/
theorem torus5_alpha_le_7 (I : Finset (Fin 5 × Fin 5))
    (hI : IsIndepSet (SimpleGraph.fromRel (isTorusUnitStep 5)) I) : I.card ≤ 7 := by
  let row : Fin 5 → Finset (Fin 5) := fun r => (I.filter fun p => p.1 = r).image Prod.snd
  have hrow_card : ∀ r : Fin 5, (I.filter fun p => p.1 = r).card = (row r).card := by
    intro r
    symm
    refine Finset.card_image_of_injOn ?_
    intro p hp q hq h2
    exact Prod.ext ((mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm) h2
  have hrow_mem : ∀ (r j : Fin 5), j ∈ row r ↔ (r, j) ∈ I := by
    intro r j
    simp only [row, Finset.mem_image, mem_filter]
    constructor
    · rintro ⟨⟨r', j'⟩, ⟨hmem, rfl⟩, rfl⟩; exact hmem
    · intro hmem; exact ⟨(r, j), ⟨hmem, rfl⟩, rfl⟩
  have hrow_noadj : ∀ (r : Fin 5), ∀ a ∈ row r, ∀ b ∈ row r, (a.val + 1) % 5 ≠ b.val := by
    intro r a ha b hb hstep
    have haI : (r, a) ∈ I := (hrow_mem r a).mp ha
    have hbI : (r, b) ∈ I := (hrow_mem r b).mp hb
    have hne : (r, a) ≠ (r, b) := by
      intro heq
      have hab : a.val = b.val := congrArg (fun p => p.2.val) heq
      have haLt := a.isLt; omega
    exact hI haI hbI ⟨hne, Or.inl (Or.inr (Or.inr (Or.inl ⟨rfl, hstep⟩)))⟩
  have hrow_le2 : ∀ r : Fin 5, (row r).card ≤ 2 := fun r =>
    fin5_no_adj_card_le_two (row r) (hrow_noadj r)
  have hrow_next : ∀ r : Fin 5, (row r).card = 2 →
      (row ⟨(r.val + 1) % 5, by omega⟩).card ≤ 1 := by
    intro r hr2
    let r' : Fin 5 := ⟨(r.val + 1) % 5, by omega⟩
    let g : Fin 5 → Fin 5 := fun j => ⟨(j.val + 4) % 5, by omega⟩
    have hginj : Function.Injective g := by
      intro x y hxy
      have hv : (x.val + 4) % 5 = (y.val + 4) % 5 := congrArg Fin.val hxy
      have hx := x.isLt; have hy := y.isLt
      exact Fin.ext (by omega)
    have hdisj_rg : Disjoint (row r) ((row r).image g) := by
      rw [Finset.disjoint_left]
      intro x hx hxim
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hxim
      have haLt := a.isLt
      exact hrow_noadj r (g a) hx a ha (by dsimp only [g]; omega)
    let F : Finset (Fin 5) := row r ∪ (row r).image g
    have hF_card : F.card = 4 := by
      dsimp only [F]
      rw [Finset.card_union_of_disjoint hdisj_rg, Finset.card_image_of_injective _ hginj, hr2]
    have hdisj_next : Disjoint (row r') F := by
      rw [Finset.disjoint_left]
      intro j hj hF
      have hjI : (r', j) ∈ I := (hrow_mem r' j).mp hj
      have hr_ne : r ≠ r' := by
        intro heq
        have hv : r.val = r'.val := congrArg Fin.val heq
        dsimp only [r'] at hv
        have hrLt := r.isLt; omega
      rcases Finset.mem_union.mp hF with hjr | hjg
      · have hrI : (r, j) ∈ I := (hrow_mem r j).mp hjr
        exact hI hrI hjI ⟨fun h => hr_ne (congrArg Prod.fst h), Or.inl (Or.inl ⟨rfl, rfl⟩)⟩
      · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hjg
        have hrI : (r, a) ∈ I := (hrow_mem r a).mp ha
        have haLt := a.isLt
        exact hI hrI hjI
          ⟨fun h => hr_ne (congrArg Prod.fst h),
           Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, by dsimp only [g]; omega⟩)))))⟩
    have hunion : (row r' ∪ F).card ≤ 5 :=
      (Finset.card_le_univ _).trans_eq (Fintype.card_fin 5)
    rw [Finset.card_union_of_disjoint hdisj_next, hF_card] at hunion
    change (row r').card ≤ 1
    omega
  let heavy : Finset (Fin 5) := Finset.univ.filter fun r => (row r).card = 2
  have hheavy_le2 : heavy.card ≤ 2 := by
    refine fin5_no_adj_card_le_two heavy ?_
    intro r₁ hr₁ r₂ hr₂ hstep
    have hr1_eq : (row r₁).card = 2 := (mem_filter.mp hr₁).2
    have hr2_eq : (row r₂).card = 2 := (mem_filter.mp hr₂).2
    have hr2_eq' : r₂ = ⟨(r₁.val + 1) % 5, by omega⟩ := Fin.ext hstep.symm
    have hle1 := hrow_next r₁ hr1_eq
    rw [← hr2_eq'] at hle1
    omega
  have hpart := Finset.card_eq_sum_card_fiberwise
    (f := Prod.fst) (s := I) (t := Finset.univ) (fun _ _ => mem_univ _)
  rw [hpart]
  calc ∑ r : Fin 5, (I.filter fun p => p.1 = r).card
      = ∑ r : Fin 5, (row r).card := Finset.sum_congr rfl fun r _ => hrow_card r
    _ ≤ ∑ r : Fin 5, (1 + if r ∈ heavy then 1 else 0) := Finset.sum_le_sum fun r _ => by
        have hle := hrow_le2 r
        by_cases hmem : r ∈ heavy
        · simp [hmem, hle]
        · have hne2 : (row r).card ≠ 2 := fun h2 => hmem (mem_filter.mpr ⟨mem_univ _, h2⟩)
          simp only [hmem, ite_false, add_zero]; omega
    _ = (∑ _r : Fin 5, (1 : ℕ)) + (∑ r : Fin 5, if r ∈ heavy then 1 else 0) :=
        Finset.sum_add_distrib
    _ = 5 + heavy.card := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one,
          Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, smul_eq_mul, mul_one]
    _ ≤ 7 := by omega

/-- Explicit `7`-vertex independent set in `T / 5T` with `|W₅ ∩ (W₅ + δ)| = 4` on all `6`
`√3`-diamond steps `δ`. -/
def torus5Witness : Finset (Fin 5 × Fin 5) :=
  {(0, 0), (0, 2), (1, 3), (2, 1), (2, 4), (3, 2), (4, 4)}

theorem torus5Witness_card : torus5Witness.card = 7 := by decide

theorem torus5Witness_indep : IsIndepSet (SimpleGraph.fromRel (isTorusUnitStep 5)) torus5Witness := by
  have hno : ∀ u ∈ torus5Witness, ∀ v ∈ torus5Witness, ¬ isTorusUnitStep 5 u v := by
    simp only [isTorusUnitStep]; decide
  intro u hu v hv hadj
  rcases hadj.2 with h1 | h1
  · exact hno u hu v hv h1
  · exact hno v hv u hu h1

private def torus5Shift (t : Fin 5 × Fin 5) : Finset (Fin 5 × Fin 5) :=
  Finset.univ.filter fun p : Fin 5 × Fin 5 => torusUnshift (by decide : 0 < 5) t p ∈ torus5Witness

private theorem torus5Shift_cover_card (u : Fin 5 × Fin 5) :
    (Finset.univ.filter fun t : Fin 5 × Fin 5 => u ∈ torus5Shift t).card = 7 := by
  have hbij :
      (Finset.univ.filter fun t : Fin 5 × Fin 5 => u ∈ torus5Shift t).card =
        torus5Witness.card := by
    refine Finset.card_bij (fun t _ => torusUnshift (by decide : 0 < 5) t u) ?_ ?_ ?_
    · intro t ht
      exact (mem_filter.mp (mem_filter.mp ht).2).2
    · intro t₁ _ t₂ _ heq
      have := congrArg (fun x => torusUnshift (by decide : 0 < 5) x u) heq
      rwa [torusUnshift_invol, torusUnshift_invol] at this
    · intro q hq
      refine ⟨torusUnshift (by decide : 0 < 5) q u, ?_, torusUnshift_invol _ q u⟩
      refine mem_filter.mpr ⟨mem_univ _, mem_filter.mpr ⟨mem_univ _, ?_⟩⟩
      rwa [torusUnshift_invol]
  rw [hbij, torus5Witness_card]

private theorem torus5Shift_both_card {u d : Fin 5 × Fin 5} (hd : isTorusDiamondStep 5 u d) :
    (Finset.univ.filter fun t : Fin 5 × Fin 5 => u ∈ torus5Shift t ∧ d ∈ torus5Shift t).card = 4 := by
  have hδ : ∃ δ : Fin 5 × Fin 5, d = torusShift (by decide : 0 < 5) δ u ∧
      (torus5Witness.filter fun p => torusShift (by decide : 0 < 5) δ p ∈ torus5Witness).card = 4 := by
    have h1 := u.1.isLt; have h2 := u.2.isLt
    have hd1 := d.1.isLt; have hd2 := d.2.isLt
    rcases hd with ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩
    · exact ⟨(1, 1), Prod.ext (Fin.ext ha.symm) (Fin.ext hb.symm), by decide⟩
    · exact ⟨(4, 4), Prod.ext (Fin.ext (by change d.1.val = (u.1.val + 4) % 5; omega))
        (Fin.ext (by change d.2.val = (u.2.val + 4) % 5; omega)), by decide⟩
    · exact ⟨(4, 2), Prod.ext (Fin.ext (by change d.1.val = (u.1.val + 4) % 5; omega))
        (Fin.ext hb.symm), by decide⟩
    · exact ⟨(1, 3), Prod.ext (Fin.ext ha.symm)
        (Fin.ext (by change d.2.val = (u.2.val + 3) % 5; omega)), by decide⟩
    · exact ⟨(2, 4), Prod.ext (Fin.ext ha.symm)
        (Fin.ext (by change d.2.val = (u.2.val + 4) % 5; omega)), by decide⟩
    · exact ⟨(3, 1), Prod.ext (Fin.ext (by change d.1.val = (u.1.val + 3) % 5; omega))
        (Fin.ext hb.symm), by decide⟩
  obtain ⟨δ, rfl, hcard4⟩ := hδ
  have hbij :
      (Finset.univ.filter fun t : Fin 5 × Fin 5 =>
        u ∈ torus5Shift t ∧ torusShift (by decide : 0 < 5) δ u ∈ torus5Shift t).card =
      (torus5Witness.filter fun p => torusShift (by decide : 0 < 5) δ p ∈ torus5Witness).card := by
    refine Finset.card_bij (fun t _ => torusUnshift (by decide : 0 < 5) t u) ?_ ?_ ?_
    · intro t ht
      rcases (mem_filter.mp ht).2 with ⟨hu, hd'⟩
      refine mem_filter.mpr ⟨(mem_filter.mp hu).2, ?_⟩
      rw [← torusUnshift_shift_comm]
      exact (mem_filter.mp hd').2
    · intro t₁ _ t₂ _ heq
      have := congrArg (fun x => torusUnshift (by decide : 0 < 5) x u) heq
      rwa [torusUnshift_invol, torusUnshift_invol] at this
    · intro p hp
      rcases mem_filter.mp hp with ⟨hpW, hpδ⟩
      refine ⟨torusUnshift (by decide : 0 < 5) p u, ?_, torusUnshift_invol _ p u⟩
      refine mem_filter.mpr ⟨mem_univ _,
        mem_filter.mpr ⟨mem_univ _, by rwa [torusUnshift_invol]⟩,
        mem_filter.mpr ⟨mem_univ _, ?_⟩⟩
      rwa [torusUnshift_shift_comm, torusUnshift_invol]
  rw [hbij, hcard4]

/-- **Exact Mod-5 Torus Theorem (`α(T / 5T) = 7` and `χ_f(𝒮_comb(T / 5T)) = 25 / 7`):**
Establishes exact `α(T / 5T) = 7`, exact `χ_f(T / 5T) = 25 / 7`, and exact
`χ_f(SCombTorusGraph 5 k caps) = 25 / 7` for every diamond-cap attachment `caps`. -/
theorem torus_mod5_alpha_and_scomb_chi_f_exact {k : ℕ}
    (caps : Fin k → (Fin 5 × Fin 5) × (Fin 5 × Fin 5))
    (hcaps : ∀ j : Fin k, isTorusDiamondStep 5 (caps j).1 (caps j).2) :
    (∀ I : Finset (Fin 5 × Fin 5),
      IsIndepSet (SimpleGraph.fromRel (isTorusUnitStep 5)) I → I.card ≤ 7) ∧
    (∃ I : Finset (Fin 5 × Fin 5),
      IsIndepSet (SimpleGraph.fromRel (isTorusUnitStep 5)) I ∧ I.card = 7) ∧
    HasFractionalChromaticNumber (SimpleGraph.fromRel (isTorusUnitStep 5)) (25 / 7) ∧
    HasFractionalChromaticNumber (SCombTorusGraph 5 k caps) (25 / 7) := by
  have h5 : 0 < 5 := by decide
  have h5_indep : ∀ t : Fin 5 × Fin 5,
      IsIndepSet (SimpleGraph.fromRel (isTorusUnitStep 5)) (torus5Shift t) := by
    intro t u hu v hv hadj
    have hstep : isTorusUnitStep 5 u v := by
      rcases hadj.2 with h1 | h1
      · exact h1
      · exact isTorusUnitStep_symm h1
    have hu' := (mem_filter.mp hu).2
    have hv' := (mem_filter.mp hv).2
    have hstep' := isTorusUnitStep_unshift h5 t hstep
    exact torus5Witness_indep hu' hv' ⟨ne_of_isTorusUnitStep (by decide) hstep', Or.inl hstep'⟩
  -- Build the 25-set `(25 : 7)`-fold cover of `SCombTorusGraph 5 k caps`
  let both : Fin k → Finset (Fin 5 × Fin 5) := fun j =>
    Finset.univ.filter fun t => (caps j).1 ∈ torus5Shift t ∧ (caps j).2 ∈ torus5Shift t
  let onlyU : Fin k → Finset (Fin 5 × Fin 5) := fun j =>
    Finset.univ.filter fun t => (caps j).1 ∈ torus5Shift t ∧ (caps j).2 ∉ torus5Shift t
  let onlyD : Fin k → Finset (Fin 5 × Fin 5) := fun j =>
    Finset.univ.filter fun t => (caps j).1 ∉ torus5Shift t ∧ (caps j).2 ∈ torus5Shift t
  let neither : Fin k → Finset (Fin 5 × Fin 5) := fun j =>
    Finset.univ.filter fun t => (caps j).1 ∉ torus5Shift t ∧ (caps j).2 ∉ torus5Shift t
  have hcard_both : ∀ j, (both j).card = 4 := fun j => torus5Shift_both_card (hcaps j)
  have hcard_onlyU : ∀ j, (onlyU j).card = 3 := by
    intro j
    have hunion : both j ∪ onlyU j =
        Finset.univ.filter fun t => (caps j).1 ∈ torus5Shift t := by
      ext t; simp only [both, onlyU, Finset.mem_union, mem_filter, mem_univ, true_and]
      by_cases hd : (caps j).2 ∈ torus5Shift t <;> simp [hd]
    have hdisj : Disjoint (both j) (onlyU j) := by
      rw [Finset.disjoint_left]; intro t h1 h2
      exact (mem_filter.mp h2).2.2 (mem_filter.mp h1).2.2
    have htot := torus5Shift_cover_card (caps j).1
    rw [← hunion, Finset.card_union_of_disjoint hdisj, hcard_both j] at htot
    omega
  have hcard_onlyD : ∀ j, (onlyD j).card = 3 := by
    intro j
    have hunion : both j ∪ onlyD j =
        Finset.univ.filter fun t => (caps j).2 ∈ torus5Shift t := by
      ext t; simp only [both, onlyD, Finset.mem_union, mem_filter, mem_univ, true_and]
      by_cases hu : (caps j).1 ∈ torus5Shift t <;> simp [hu]
    have hdisj : Disjoint (both j) (onlyD j) := by
      rw [Finset.disjoint_left]; intro t h1 h2
      exact (mem_filter.mp h2).2.1 (mem_filter.mp h1).2.1
    have htot := torus5Shift_cover_card (caps j).2
    rw [← hunion, Finset.card_union_of_disjoint hdisj, hcard_both j] at htot
    omega
  have hcard_neither : ∀ j, (neither j).card = 15 := by
    intro j
    have h1 : (both j ∪ onlyU j) ∪ (onlyD j ∪ neither j) = Finset.univ := by
      ext t
      simp only [both, onlyU, onlyD, neither, Finset.mem_union, mem_filter, mem_univ, true_and,
        iff_true]
      by_cases hu : (caps j).1 ∈ torus5Shift t <;> by_cases hd : (caps j).2 ∈ torus5Shift t <;>
        simp [hu, hd]
    have hd1 : Disjoint (both j) (onlyU j) := by
      rw [Finset.disjoint_left]; intro t a b; exact (mem_filter.mp b).2.2 (mem_filter.mp a).2.2
    have hd2 : Disjoint (onlyD j) (neither j) := by
      rw [Finset.disjoint_left]; intro t a b; exact (mem_filter.mp b).2.2 (mem_filter.mp a).2.2
    have hd3 : Disjoint (both j ∪ onlyU j) (onlyD j ∪ neither j) := by
      rw [Finset.disjoint_left]; intro t a b
      have ha : (caps j).1 ∈ torus5Shift t := by
        rcases Finset.mem_union.mp a with h | h
        · exact (mem_filter.mp h).2.1
        · exact (mem_filter.mp h).2.1
      rcases Finset.mem_union.mp b with h | h
      · exact (mem_filter.mp h).2.1 ha
      · exact (mem_filter.mp h).2.1 ha
    have h25 : (Finset.univ : Finset (Fin 5 × Fin 5)).card = 25 := by decide
    rw [← h1, Finset.card_union_of_disjoint hd3, Finset.card_union_of_disjoint hd1,
      Finset.card_union_of_disjoint hd2, hcard_both j, hcard_onlyU j, hcard_onlyD j] at h25
    omega
  have hex_Ng : ∀ j, ∃ s : Finset (Fin 5 × Fin 5), s ⊆ neither j ∧ s.card = 4 := fun j =>
    Finset.exists_subset_card_eq (by rw [hcard_neither j]; decide)
  choose Ng hNg_sub hNg_card using hex_Ng
  let efPool : Fin k → Finset (Fin 5 × Fin 5) := fun j => onlyD j ∪ (neither j \ Ng j)
  have hcard_ef : ∀ j, (efPool j).card = 14 := by
    intro j
    have hdisj : Disjoint (onlyD j) (neither j \ Ng j) := by
      rw [Finset.disjoint_left]; intro t h1 h2
      exact (mem_filter.mp (Finset.mem_sdiff.mp h2).1).2.2 (mem_filter.mp h1).2.2
    dsimp only [efPool]
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_sdiff_of_subset (hNg_sub j),
      hcard_onlyD j, hcard_neither j, hNg_card j]
  have hex_Se : ∀ j, ∃ s : Finset (Fin 5 × Fin 5), s ⊆ efPool j ∧ s.card = 7 := fun j =>
    Finset.exists_subset_card_eq (by rw [hcard_ef j]; decide)
  choose Se hSe_sub hSe_card using hex_Se
  let Sf : Fin k → Finset (Fin 5 × Fin 5) := fun j => efPool j \ Se j
  have hSf_card : ∀ j, (Sf j).card = 7 := fun j => by
    dsimp only [Sf]
    rw [Finset.card_sdiff_of_subset (hSe_sub j), hcard_ef j, hSe_card j]
  let Sg : Fin k → Finset (Fin 5 × Fin 5) := fun j => onlyU j ∪ Ng j
  have hSg_card : ∀ j, (Sg j).card = 7 := by
    intro j
    have hdisj : Disjoint (onlyU j) (Ng j) := by
      rw [Finset.disjoint_left]; intro t h1 h2
      exact (mem_filter.mp (hNg_sub j h2)).2.1 (mem_filter.mp h1).2.1
    dsimp only [Sg]
    rw [Finset.card_union_of_disjoint hdisj, hcard_onlyU j, hNg_card j]
  let toFin25 : (Fin 5 × Fin 5) → Fin 25 := fun t =>
    ⟨t.1.val * 5 + t.2.val, by have := t.1.isLt; have := t.2.isLt; omega⟩
  have htoFin25_inj : Function.Injective toFin25 := by
    intro t₁ t₂ heq
    have hv : t₁.1.val * 5 + t₁.2.val = t₂.1.val * 5 + t₂.2.val := congrArg Fin.val heq
    obtain ⟨h1, h2⟩ := div_mod_unique t₁.2.isLt t₂.2.isLt hv
    exact Prod.ext (Fin.ext h1) (Fin.ext h2)
  let col5 : ((Fin 5 × Fin 5) ⊕ (Fin k × Fin 3)) → Finset (Fin 25) := fun
    | .inl p => (Finset.univ.filter fun t => p ∈ torus5Shift t).image toFin25
    | .inr (j, c) =>
        match c.val with
        | 0 => (Se j).image toFin25
        | 1 => (Sf j).image toFin25
        | _ => (Sg j).image toFin25
  have hcol5_card : ∀ v, 7 ≤ (col5 v).card := by
    intro v
    cases v with
    | inl p =>
      dsimp only [col5]
      rw [Finset.card_image_of_injective _ htoFin25_inj, torus5Shift_cover_card]
    | inr jc =>
      rcases jc with ⟨j, c⟩
      have hc3 : c = 0 ∨ c = 1 ∨ c = 2 := by revert c; decide
      rcases hc3 with rfl | rfl | rfl
      · change 7 ≤ ((Se j).image toFin25).card
        rw [Finset.card_image_of_injective _ htoFin25_inj, hSe_card j]
      · change 7 ≤ ((Sf j).image toFin25).card
        rw [Finset.card_image_of_injective _ htoFin25_inj, hSf_card j]
      · change 7 ≤ ((Sg j).image toFin25).card
        rw [Finset.card_image_of_injective _ htoFin25_inj, hSg_card j]
  have hcol5_disj : ∀ ⦃u v⦄, (SCombTorusGraph 5 k caps).Adj u v → Disjoint (col5 u) (col5 v) := by
    intro u v hadj
    have hrel : spindleExtendAdj (SimpleGraph.fromRel (isTorusUnitStep 5)) caps u v := by
      rcases hadj.2 with h1 | h1
      · exact h1
      · exact spindleExtendAdj_symm h1
    have hdisj_img : ∀ {A B : Finset (Fin 5 × Fin 5)}, Disjoint A B →
        Disjoint (A.image toFin25) (B.image toFin25) := by
      intro A B hAB
      rw [Finset.disjoint_left]
      intro x hxA hxB
      obtain ⟨t₁, ht₁, rfl⟩ := Finset.mem_image.mp hxA
      obtain ⟨t₂, ht₂, heq⟩ := Finset.mem_image.mp hxB
      have ht := htoFin25_inj heq
      subst ht
      exact Finset.disjoint_left.mp hAB ht₁ ht₂
    have hef_notU : ∀ j t, t ∈ efPool j → (caps j).1 ∉ torus5Shift t := by
      intro j t ht
      rcases Finset.mem_union.mp ht with hD | hN
      · exact (mem_filter.mp hD).2.1
      · exact (mem_filter.mp (Finset.mem_sdiff.mp hN).1).2.1
    have hSg_notD : ∀ j t, t ∈ Sg j → (caps j).2 ∉ torus5Shift t := by
      intro j t ht
      rcases Finset.mem_union.mp ht with hU | hN
      · exact (mem_filter.mp hU).2.2
      · exact (mem_filter.mp (hNg_sub j hN)).2.2
    have hdisj_ef_Sg : ∀ j, Disjoint (efPool j) (Sg j) := by
      intro j
      rw [Finset.disjoint_left]
      intro t hef hsg
      rcases Finset.mem_union.mp hsg with hU | hNg
      · exact hef_notU j t hef (mem_filter.mp hU).2.1
      · rcases Finset.mem_union.mp hef with hD | hNs
        · exact (mem_filter.mp (hNg_sub j hNg)).2.2 (mem_filter.mp hD).2.2
        · exact (Finset.mem_sdiff.mp hNs).2 hNg
    cases u with
    | inl p =>
      cases v with
      | inl q =>
        refine hdisj_img (Finset.disjoint_left.mpr fun t hp hq => ?_)
        exact h5_indep t (mem_filter.mp hp).2 (mem_filter.mp hq).2 hrel
      | inr jc =>
        rcases jc with ⟨j, c⟩
        dsimp only [spindleExtendAdj] at hrel
        rcases hrel with ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl⟩
        · exact hdisj_img (Finset.disjoint_left.mpr fun t hp hse =>
            hef_notU j t (hSe_sub j hse) (mem_filter.mp hp).2)
        · exact hdisj_img (Finset.disjoint_left.mpr fun t hp hsf =>
            hef_notU j t (Finset.mem_sdiff.mp hsf).1 (mem_filter.mp hp).2)
        · exact hdisj_img (Finset.disjoint_left.mpr fun t hp hsg =>
            hSg_notD j t hsg (mem_filter.mp hp).2)
    | inr jc =>
      rcases jc with ⟨j, c⟩
      cases v with
      | inl p =>
        dsimp only [spindleExtendAdj] at hrel
        rcases hrel with ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl⟩
        · exact (hdisj_img (Finset.disjoint_left.mpr fun t hp hse =>
            hef_notU j t (hSe_sub j hse) (mem_filter.mp hp).2)).symm
        · exact (hdisj_img (Finset.disjoint_left.mpr fun t hp hsf =>
            hef_notU j t (Finset.mem_sdiff.mp hsf).1 (mem_filter.mp hp).2)).symm
        · exact (hdisj_img (Finset.disjoint_left.mpr fun t hp hsg =>
            hSg_notD j t hsg (mem_filter.mp hp).2)).symm
      | inr jc' =>
        rcases jc' with ⟨j', c'⟩
        dsimp only [spindleExtendAdj] at hrel
        rcases hrel with ⟨rfl, hne⟩
        have hd_ef : Disjoint (Se j) (Sf j) :=
          Finset.disjoint_left.mpr fun t h1 h2 => (Finset.mem_sdiff.mp h2).2 h1
        have hd_eg : Disjoint (Se j) (Sg j) :=
          Finset.disjoint_left.mpr fun t h1 h2 =>
            Finset.disjoint_left.mp (hdisj_ef_Sg j) (hSe_sub j h1) h2
        have hd_fg : Disjoint (Sf j) (Sg j) :=
          Finset.disjoint_left.mpr fun t h1 h2 =>
            Finset.disjoint_left.mp (hdisj_ef_Sg j) (Finset.mem_sdiff.mp h1).1 h2
        fin_cases c <;> fin_cases c'
        · exact absurd rfl hne
        · exact hdisj_img hd_ef
        · exact hdisj_img hd_eg
        · exact (hdisj_img hd_ef).symm
        · exact absurd rfl hne
        · exact hdisj_img hd_fg
        · exact (hdisj_img hd_eg).symm
        · exact (hdisj_img hd_fg).symm
        · exact absurd rfl hne
  let fc5 : FractionalColoring (SCombTorusGraph 5 k caps) :=
    FractionalColoring.ofBfoldColoring (k := 25) (b := 7) (by decide) col5 hcol5_card hcol5_disj
  have hfc5_wt : fc5.totalWeight = 25 / 7 := by
    rw [FractionalColoring.ofBfoldColoring_totalWeight]; norm_num
  let dq5 : FractionalClique (SCombTorusGraph 5 k caps) := {
    y := inlWeight ((1 : ℚ) / 7)
    nonneg := fun v => by cases v <;> dsimp only [inlWeight] <;> norm_num
    indep_le := fun I hI => by
      rw [sum_inl_const I ((1 : ℚ) / 7)]
      have hcore_ind : IsIndepSet (SimpleGraph.fromRel (isTorusUnitStep 5))
          (Finset.univ.filter fun p : Fin 5 × Fin 5 => Sum.inl p ∈ I) := by
        intro p hp q hq hadj
        exact hI (mem_filter.mp hp).2 (mem_filter.mp hq).2
          ⟨fun h => hadj.1 (Sum.inl.inj h), Or.inl hadj⟩
      have hle : ((Finset.univ.filter fun p : Fin 5 × Fin 5 => Sum.inl p ∈ I).card : ℚ) ≤ 7 := by
        exact_mod_cast torus5_alpha_le_7 _ hcore_ind
      linarith
  }
  have hdq5_wt : dq5.totalWeight = 25 / 7 := by
    dsimp only [FractionalClique.totalWeight, dq5]
    rw [sum_inl_const Finset.univ ((1 : ℚ) / 7)]
    have huniv : (Finset.univ.filter fun p : Fin 5 × Fin 5 =>
        (Sum.inl p : (Fin 5 × Fin 5) ⊕ (Fin k × Fin 3)) ∈ Finset.univ).card = 25 := by
      have : (Finset.univ.filter fun p : Fin 5 × Fin 5 =>
          (Sum.inl p : (Fin 5 × Fin 5) ⊕ (Fin k × Fin 3)) ∈ Finset.univ) = Finset.univ := by
        ext p; simp
      rw [this, Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
    rw [huniv]; norm_num
  let inlHom : SimpleGraph.fromRel (isTorusUnitStep 5) →g SCombTorusGraph 5 k caps := {
    toFun := Sum.inl
    map_rel' := fun {_ _} h => ⟨fun heq => h.1 (Sum.inl.inj heq), Or.inl h⟩
  }
  refine ⟨torus5_alpha_le_7, ⟨torus5Witness, torus5Witness_indep, torus5Witness_card⟩, ?_,
    hasFractionalChromaticNumber_of_primal_dual fc5 hfc5_wt dq5 hdq5_wt⟩
  refine hasFractionalChromaticNumber_of_primal_dual
    (fc5.ofGraphHom inlHom)
    (by rw [FractionalColoring.ofGraphHom_totalWeight, hfc5_wt])
    (FractionalClique.ofUniformAlpha 7 (by decide) torus5_alpha_le_7) ?_
  rw [FractionalClique.ofUniformAlpha_totalWeight]
  have hcard : Fintype.card (Fin 5 × Fin 5) = 25 := by simp [Fintype.card_prod, Fintype.card_fin]
  rw [hcard]; norm_num

theorem fin4_no_adj_card_le_two (S : Finset (Fin 4))
    (hS : ∀ a ∈ S, ∀ b ∈ S, (a.val + 1) % 4 ≠ b.val) : S.card ≤ 2 := by
  let f : Fin 4 → Fin 4 := fun j => ⟨(j.val + 1) % 4, by omega⟩
  have hfinj : Function.Injective f := by
    intro x y hxy
    have hv : (x.val + 1) % 4 = (y.val + 1) % 4 := congrArg Fin.val hxy
    have hx := x.isLt; have hy := y.isLt
    exact Fin.ext (by omega)
  have hdisj : Disjoint S (S.image f) := by
    rw [Finset.disjoint_left]
    intro x hx hxim
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hxim
    exact hS a ha (f a) hx rfl
  have hunion : (S ∪ S.image f).card ≤ 4 :=
    (Finset.card_le_univ _).trans_eq (Fintype.card_fin 4)
  rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective S hfinj] at hunion
  omega

/-- Pure row-counting proof that `α(T / 4T) ≤ 4`. -/
theorem torus4_alpha_le_4 (I : Finset (Fin 4 × Fin 4))
    (hI : IsIndepSet (SimpleGraph.fromRel (isTorusUnitStep 4)) I) : I.card ≤ 4 := by
  let row : Fin 4 → Finset (Fin 4) := fun r => (I.filter fun p => p.1 = r).image Prod.snd
  have hrow_card : ∀ r : Fin 4, (I.filter fun p => p.1 = r).card = (row r).card := by
    intro r; symm
    refine Finset.card_image_of_injOn fun p hp q hq h2 =>
      Prod.ext ((mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm) h2
  have hrow_mem : ∀ (r j : Fin 4), j ∈ row r ↔ (r, j) ∈ I := by
    intro r j
    simp only [row, Finset.mem_image, mem_filter]
    constructor
    · rintro ⟨⟨r', j'⟩, ⟨hmem, rfl⟩, rfl⟩; exact hmem
    · intro hmem; exact ⟨(r, j), ⟨hmem, rfl⟩, rfl⟩
  have hrow_noadj : ∀ (r : Fin 4), ∀ a ∈ row r, ∀ b ∈ row r, (a.val + 1) % 4 ≠ b.val := by
    intro r a ha b hb hstep
    have haI := (hrow_mem r a).mp ha
    have hbI := (hrow_mem r b).mp hb
    have hne : (r, a) ≠ (r, b) := by
      intro heq
      have hab : a.val = b.val := congrArg (fun p => p.2.val) heq
      have haLt := a.isLt; omega
    exact hI haI hbI ⟨hne, Or.inl (Or.inr (Or.inr (Or.inl ⟨rfl, hstep⟩)))⟩
  have hrow_le2 : ∀ r : Fin 4, (row r).card ≤ 2 := fun r =>
    fin4_no_adj_card_le_two (row r) (hrow_noadj r)
  have hrow_next0 : ∀ r : Fin 4, (row r).card = 2 →
      (row ⟨(r.val + 1) % 4, by omega⟩).card = 0 := by
    intro r hr2
    let r' : Fin 4 := ⟨(r.val + 1) % 4, by omega⟩
    let g : Fin 4 → Fin 4 := fun j => ⟨(j.val + 3) % 4, by omega⟩
    have hginj : Function.Injective g := by
      intro x y hxy
      have hv : (x.val + 3) % 4 = (y.val + 3) % 4 := congrArg Fin.val hxy
      have hx := x.isLt; have hy := y.isLt
      exact Fin.ext (by omega)
    have hdisj_rg : Disjoint (row r) ((row r).image g) := by
      rw [Finset.disjoint_left]
      intro x hx hxim
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hxim
      have haLt := a.isLt
      exact hrow_noadj r (g a) hx a ha (by dsimp only [g]; omega)
    let F : Finset (Fin 4) := row r ∪ (row r).image g
    have hF_card : F.card = 4 := by
      dsimp only [F]
      rw [Finset.card_union_of_disjoint hdisj_rg, Finset.card_image_of_injective _ hginj, hr2]
    have hdisj_next : Disjoint (row r') F := by
      rw [Finset.disjoint_left]
      intro j hj hF
      have hjI := (hrow_mem r' j).mp hj
      have hr_ne : r ≠ r' := by
        intro heq; have hv := congrArg Fin.val heq; have hrLt := r.isLt; dsimp only [r'] at hv; omega
      rcases Finset.mem_union.mp hF with hjr | hjg
      · exact hI ((hrow_mem r j).mp hjr) hjI
          ⟨fun h => hr_ne (congrArg Prod.fst h), Or.inl (Or.inl ⟨rfl, rfl⟩)⟩
      · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hjg
        have haLt := a.isLt
        exact hI ((hrow_mem r a).mp ha) hjI
          ⟨fun h => hr_ne (congrArg Prod.fst h),
           Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, by dsimp only [g]; omega⟩)))))⟩
    have hunion : (row r' ∪ F).card ≤ 4 :=
      (Finset.card_le_univ _).trans_eq (Fintype.card_fin 4)
    rw [Finset.card_union_of_disjoint hdisj_next, hF_card] at hunion
    change (row r').card = 0
    omega
  have hrow_prev0 : ∀ r : Fin 4, (row r).card = 2 →
      (row ⟨(r.val + 3) % 4, by omega⟩).card = 0 := by
    intro r hr2
    let r' : Fin 4 := ⟨(r.val + 3) % 4, by omega⟩
    let g : Fin 4 → Fin 4 := fun j => ⟨(j.val + 1) % 4, by omega⟩
    have hginj : Function.Injective g := by
      intro x y hxy
      have hv : (x.val + 1) % 4 = (y.val + 1) % 4 := congrArg Fin.val hxy
      have hx := x.isLt; have hy := y.isLt
      exact Fin.ext (by omega)
    have hdisj_rg : Disjoint (row r) ((row r).image g) := by
      rw [Finset.disjoint_left]
      intro x hx hxim
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hxim
      exact hrow_noadj r a ha (g a) hx rfl
    let F : Finset (Fin 4) := row r ∪ (row r).image g
    have hF_card : F.card = 4 := by
      dsimp only [F]
      rw [Finset.card_union_of_disjoint hdisj_rg, Finset.card_image_of_injective _ hginj, hr2]
    have hdisj_prev : Disjoint (row r') F := by
      rw [Finset.disjoint_left]
      intro j hj hF
      have hjI := (hrow_mem r' j).mp hj
      have hrLt := r.isLt
      have hr_ne : r ≠ r' := by
        intro heq; have hv := congrArg Fin.val heq; dsimp only [r'] at hv; omega
      have hstep_r : (r'.val + 1) % 4 = r.val := by dsimp only [r']; omega
      rcases Finset.mem_union.mp hF with hjr | hjg
      · exact hI ((hrow_mem r j).mp hjr) hjI
          ⟨fun h => hr_ne (congrArg Prod.fst h), Or.inl (Or.inr (Or.inl ⟨hstep_r, rfl⟩))⟩
      · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hjg
        exact hI ((hrow_mem r a).mp ha) hjI
          ⟨fun h => hr_ne (congrArg Prod.fst h),
           Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hstep_r, rfl⟩)))))⟩
    have hunion : (row r' ∪ F).card ≤ 4 :=
      (Finset.card_le_univ _).trans_eq (Fintype.card_fin 4)
    rw [Finset.card_union_of_disjoint hdisj_prev, hF_card] at hunion
    change (row r').card = 0
    omega
  have hpart := Finset.card_eq_sum_card_fiberwise
    (f := Prod.fst) (s := I) (t := Finset.univ) (fun _ _ => mem_univ _)
  rw [hpart, Finset.sum_congr rfl fun r _ => hrow_card r, Fin.sum_univ_four]
  have h0 := hrow_le2 0; have h1 := hrow_le2 1; have h2 := hrow_le2 2; have h3 := hrow_le2 3
  by_cases c0 : (row 0).card = 2
  · have hn1 := hrow_next0 0 c0; have hp3 := hrow_prev0 0 c0
    change (row 1).card = 0 at hn1; change (row 3).card = 0 at hp3; omega
  · by_cases c1 : (row 1).card = 2
    · have hn2 := hrow_next0 1 c1; have hp0 := hrow_prev0 1 c1
      change (row 2).card = 0 at hn2; change (row 0).card = 0 at hp0; omega
    · by_cases c2 : (row 2).card = 2
      · have hn3 := hrow_next0 2 c2; have hp1 := hrow_prev0 2 c2
        change (row 3).card = 0 at hn3; change (row 1).card = 0 at hp1; omega
      · by_cases c3 : (row 3).card = 2
        · have hn0 := hrow_next0 3 c3; have hp2 := hrow_prev0 3 c3
          change (row 0).card = 0 at hn0; change (row 2).card = 0 at hp2; omega
        · omega

def torus4Witness : Finset (Fin 4 × Fin 4) :=
  {(0, 0), (0, 2), (2, 0), (2, 2)}

theorem torus4Witness_card : torus4Witness.card = 4 := by decide

theorem torus4Witness_indep : IsIndepSet (SimpleGraph.fromRel (isTorusUnitStep 4)) torus4Witness := by
  have hno : ∀ u ∈ torus4Witness, ∀ v ∈ torus4Witness, ¬ isTorusUnitStep 4 u v := by
    simp only [isTorusUnitStep]; decide
  intro u hu v hv hadj
  rcases hadj.2 with h1 | h1
  · exact hno u hu v hv h1
  · exact hno v hv u hu h1

theorem mod_two_of_dvd2 {m a b : ℕ} (h2 : 2 ∣ m) (h : a % m = b) : a % 2 = b % 2 := by
  obtain ⟨q, rfl⟩ := h2
  have hd : 2 * (q * (a / (2 * q))) + b = a := by
    rw [← mul_assoc, ← h]
    exact Nat.div_add_mod a (2 * q)
  omega

private def torusBaseCol4 {m : ℕ} (p : Fin m × Fin m) : Fin 4 :=
  ⟨p.1.val % 2 + 2 * (p.2.val % 2), by omega⟩

private theorem torusBaseCol4_ne_of_unit {m : ℕ} (h2 : 2 ∣ m) {p q : Fin m × Fin m}
    (h : isTorusUnitStep m p q) : torusBaseCol4 p ≠ torusBaseCol4 q := by
  intro heq
  have hv := congrArg Fin.val heq
  simp only [torusBaseCol4] at hv
  rcases h with ⟨h1, h2'⟩ | ⟨h1, h2'⟩ | ⟨h1, h2'⟩ | ⟨h1, h2'⟩ | ⟨h1, h2'⟩ | ⟨h1, h2'⟩
  · have := mod_two_of_dvd2 h2 h1; omega
  · have := mod_two_of_dvd2 h2 h1; omega
  · have := mod_two_of_dvd2 h2 h2'; omega
  · have := mod_two_of_dvd2 h2 h2'; omega
  · have ha := mod_two_of_dvd2 h2 h1; have hb := mod_two_of_dvd2 h2 h2'; omega
  · have ha := mod_two_of_dvd2 h2 h1; have hb := mod_two_of_dvd2 h2 h2'; omega

private def torusCapCol4 (cu cd : Fin 4) (t : Fin 3) : Fin 4 :=
  let u1 : Fin 4 := ⟨(cu.val + 1) % 4, by omega⟩
  let u2 : Fin 4 := ⟨(cu.val + 2) % 4, by omega⟩
  let u3 : Fin 4 := ⟨(cu.val + 3) % 4, by omega⟩
  if cd = u1 then
    match t.val with | 0 => u2 | 1 => u3 | _ => cu
  else if cd = u2 then
    match t.val with | 0 => u1 | 1 => u3 | _ => cu
  else if cd = u3 then
    match t.val with | 0 => u1 | 1 => u2 | _ => cu
  else
    match t.val with | 0 => u1 | 1 => u2 | _ => u3

private theorem torusCapCol4_valid (cu cd : Fin 4) :
    torusCapCol4 cu cd 0 ≠ cu ∧ torusCapCol4 cu cd 1 ≠ cu ∧ torusCapCol4 cu cd 2 ≠ cd ∧
    torusCapCol4 cu cd 0 ≠ torusCapCol4 cu cd 1 ∧
    torusCapCol4 cu cd 0 ≠ torusCapCol4 cu cd 2 ∧
    torusCapCol4 cu cd 1 ≠ torusCapCol4 cu cd 2 := by
  revert cu cd; decide

theorem scomb_torus_even_coloring {m k : ℕ} (h2 : 2 ∣ m)
    (caps : Fin k → (Fin m × Fin m) × (Fin m × Fin m)) :
    ∃ c : ((Fin m × Fin m) ⊕ (Fin k × Fin 3)) → Fin 4,
      ∀ u v, (SCombTorusGraph m k caps).Adj u v → c u ≠ c v := by
  let c : ((Fin m × Fin m) ⊕ (Fin k × Fin 3)) → Fin 4 := fun
    | .inl p => torusBaseCol4 p
    | .inr (j, t) => torusCapCol4 (torusBaseCol4 (caps j).1) (torusBaseCol4 (caps j).2) t
  refine ⟨c, ?_⟩
  intro u v hadj
  have hrel : spindleExtendAdj (SimpleGraph.fromRel (isTorusUnitStep m)) caps u v := by
    rcases hadj.2 with h1 | h1
    · exact h1
    · exact spindleExtendAdj_symm h1
  cases u with
  | inl p =>
    cases v with
    | inl q =>
      have hstep : isTorusUnitStep m p q := by
        rcases hrel.2 with h1 | h1
        · exact h1
        · exact isTorusUnitStep_symm h1
      exact torusBaseCol4_ne_of_unit h2 hstep
    | inr jt =>
      rcases jt with ⟨j, t⟩
      have hval := torusCapCol4_valid (torusBaseCol4 (caps j).1) (torusBaseCol4 (caps j).2)
      dsimp only [spindleExtendAdj] at hrel
      rcases hrel with ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl⟩
      · exact hval.1.symm
      · exact hval.2.1.symm
      · exact hval.2.2.1.symm
  | inr jt =>
    rcases jt with ⟨j, t⟩
    have hval := torusCapCol4_valid (torusBaseCol4 (caps j).1) (torusBaseCol4 (caps j).2)
    cases v with
    | inl p =>
      dsimp only [spindleExtendAdj] at hrel
      rcases hrel with ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl⟩
      · exact hval.1
      · exact hval.2.1
      · exact hval.2.2.1
    | inr jt' =>
      rcases jt' with ⟨j', t'⟩
      dsimp only [spindleExtendAdj] at hrel
      rcases hrel with ⟨rfl, hne⟩
      fin_cases t <;> fin_cases t'
      · exact absurd rfl hne
      · exact hval.2.2.2.1
      · exact hval.2.2.2.2.1
      · exact hval.2.2.2.1.symm
      · exact absurd rfl hne
      · exact hval.2.2.2.2.2
      · exact hval.2.2.2.2.1.symm
      · exact hval.2.2.2.2.2.symm
      · exact absurd rfl hne

/-- **Exact Mod-4 Torus Theorem (`α(T / 4T) = 4`, Universal Even `4`-Coloring, and Exact
`χ_f(𝒮_comb(T / 4T)) = 4`):**
Establishes `α(T / 4T) = 4`, an explicit proper `4`-coloring of `SCombTorusGraph m k caps` for
every even `m` (`2 ∣ m`), and exact `HasFractionalChromaticNumber (SCombTorusGraph 4 k caps) 4`. -/
theorem torus_mod4_alpha_and_even_four_colorable :
    (∀ I : Finset (Fin 4 × Fin 4),
      IsIndepSet (SimpleGraph.fromRel (isTorusUnitStep 4)) I → I.card ≤ 4) ∧
    (∃ I : Finset (Fin 4 × Fin 4),
      IsIndepSet (SimpleGraph.fromRel (isTorusUnitStep 4)) I ∧ I.card = 4) ∧
    (∀ {m k : ℕ}, 2 ∣ m → ∀ (caps : Fin k → (Fin m × Fin m) × (Fin m × Fin m)),
      ∃ c : ((Fin m × Fin m) ⊕ (Fin k × Fin 3)) → Fin 4,
        ∀ u v, (SCombTorusGraph m k caps).Adj u v → c u ≠ c v) ∧
    (∀ {k : ℕ} (caps : Fin k → (Fin 4 × Fin 4) × (Fin 4 × Fin 4)),
      HasFractionalChromaticNumber (SCombTorusGraph 4 k caps) 4) := by
  refine ⟨torus4_alpha_le_4, ⟨torus4Witness, torus4Witness_indep, torus4Witness_card⟩,
    fun h2 caps => scomb_torus_even_coloring h2 caps, ?_⟩
  intro k caps
  obtain ⟨c, hc⟩ := scomb_torus_even_coloring (m := 4) (by decide) caps
  let col : (SCombTorusGraph 4 k caps).Coloring (Fin 4) := SimpleGraph.Coloring.mk c (fun {u v} h => hc u v h)
  let dq4 : FractionalClique (SCombTorusGraph 4 k caps) := {
    y := inlWeight ((1 : ℚ) / 4)
    nonneg := fun v => by cases v <;> dsimp only [inlWeight] <;> norm_num
    indep_le := fun I hI => by
      rw [sum_inl_const I ((1 : ℚ) / 4)]
      have hcore_ind : IsIndepSet (SimpleGraph.fromRel (isTorusUnitStep 4))
          (Finset.univ.filter fun p : Fin 4 × Fin 4 => Sum.inl p ∈ I) := by
        intro p hp q hq hadj
        exact hI (mem_filter.mp hp).2 (mem_filter.mp hq).2
          ⟨fun h => hadj.1 (Sum.inl.inj h), Or.inl hadj⟩
      have hle : ((Finset.univ.filter fun p : Fin 4 × Fin 4 => Sum.inl p ∈ I).card : ℚ) ≤ 4 := by
        exact_mod_cast torus4_alpha_le_4 _ hcore_ind
      linarith
  }
  refine hasFractionalChromaticNumber_of_primal_dual
    (FractionalColoring.ofColoring col)
    (by rw [FractionalColoring.ofColoring_totalWeight]; norm_num)
    dq4 ?_
  dsimp only [FractionalClique.totalWeight, dq4]
  rw [sum_inl_const Finset.univ ((1 : ℚ) / 4)]
  have huniv : (Finset.univ.filter fun p : Fin 4 × Fin 4 =>
      (Sum.inl p : (Fin 4 × Fin 4) ⊕ (Fin k × Fin 3)) ∈ Finset.univ).card = 16 := by
    have : (Finset.univ.filter fun p : Fin 4 × Fin 4 =>
        (Sum.inl p : (Fin 4 × Fin 4) ⊕ (Fin k × Fin 3)) ∈ Finset.univ) = Finset.univ := by
      ext p; simp
    rw [this, Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
  rw [huniv]; norm_num

end SmallToriExact

end HadwigerNelson
