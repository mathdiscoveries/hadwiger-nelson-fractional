/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import HadwigerNelson.Basic
public import HadwigerNelson.AlgebraicUnitGraphs
public import HadwigerNelson.ExtremalBarriers
public import HadwigerNelson.PalomarDefs
public import HadwigerNelson.PalomarBridge
public import HadwigerNelson.E1CertCore
public import HadwigerNelson.E1CertReps
public import HadwigerNelson.E1CertSmall
public import HadwigerNelson.E1CertN7
public import HadwigerNelson.E1CertN8A
public import HadwigerNelson.E1CertN8B
public import HadwigerNelson.E1CertN8C
public import HadwigerNelson.E1CertN9A
public import HadwigerNelson.E1CertN9B
public import HadwigerNelson.E1CertN9C
public import HadwigerNelson.E1CertN9D
public import HadwigerNelson.E1CertClass

public import Mathlib.Tactic.SplitIfs

/-!
# Exact Golomb Independence Number (`C72`) and Pure-Kernel `E1` `n ≤ 9` Planar UDG Census (`C73`)

Pure-kernel Lean 4 (`0 sorry`, `0 native_decide`, standard axioms only) proofs of:

* **`golomb10_indepNum_eq_4` (`C72`):** Exact independence number `α(G₁₀) = 4` on `GolombG10Spec`
  (upper bound via the 4-clique partition `{0, 1, 2}, {3, 4}, {5, 6}, {7, 8, 9}`; lower bound via
  the independent set `{2, 4, 6, 7}`).
* **`planar_udg_chi_f_le_seven_halves_of_le_nine` (`C73`):** Complete pure-kernel closure of
  former barrier `E1`: every finite planar unit-distance graph `G` in `ℝ × ℝ` on `n ≤ 9` vertices
  admits a rational `FractionalColoring G` of total weight `7 / 2` (hence `n* ≥ 10`, and
  `Φ(8) = Φ(9) = 7 / 2` with `C41` and isolated points added outside Lean). The proof combines:
  1. `planar_udg_chi_f_le_three_of_le_six` (`C35`), `planar_udg_chi_f_le_seven_halves_of_seven`
     (`C36`), and `degree_two_deletion_invariance` (`C04`, Lemma 2.2) to reduce orders `n = 8, 9`
     to minimum degree `δ(G) ≥ 3`;
  2. Sharded zero-Mathlib canonical maximum-degree augmentation certificates (`E1CertSmall`,
     `E1CertN7`, `E1CertN8A`–`E1CertN8C`, `E1CertN9A`–`E1CertN9D`) classifying every
     `{K₄, K₂,₃, W₅}`-free graph up to `n = 8` (`δ ≥ 2`, `602` classes) and `n = 9` (`δ ≥ 3`,
     `331` classes);
  3. Zero-Mathlib per-representative classification certificates (`E1CertClass`) resolving all
     `602` (`n = 8`) and `331` (`n = 9`) classes via `deg < 3` (`563` at `n = 8`), proper
     3-colorings (`30` at `n = 8`, `240` at `n = 9`), rational primal covers of weight `≤ 7 / 2`
     (`8` at `n = 8`, `90` at `n = 9`), and explicit isomorphisms to `G₈*` and `G₉*`, which are
     refuted as planar UDGs by `not_udg_G8Star` and `not_udg_G9Star`.

Generated and checked by AI systems.
-/

@[expose] public section

namespace HadwigerNelson

open Finset
open HadwigerNelson.E1Cert

/-! ## 1. Elementary Bitmask, Division, and `Fin` Combinators -/

section E1Helpers

private theorem beqBool_eq_true (a b : Bool) : beqBool a b = true ↔ a = b := by
  cases a <;> cases b <;> simp [beqBool]

private theorem allLt_eq_true {p : Nat → Bool} : ∀ {n : Nat},
    allLt p n = true → ∀ i, i < n → p i = true
  | 0, _, _, hi => absurd hi (Nat.not_lt_zero _)
  | k + 1, h, i, hi => by
    simp only [allLt, Bool.and_eq_true] at h
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hlt | rfl
    · exact allLt_eq_true h.1 i hlt
    · exact h.2

private theorem pow2_pos (u : Nat) : 0 < pow2 u := by
  match u with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | _ + 9 => simp [pow2]

private theorem pow2_eq : ∀ u : Nat, u ≤ 8 → pow2 u = 2 ^ u
  | 0, _ => rfl
  | 1, _ => rfl
  | 2, _ => rfl
  | 3, _ => rfl
  | 4, _ => rfl
  | 5, _ => rfl
  | 6, _ => rfl
  | 7, _ => rfl
  | 8, _ => rfl
  | _ + 9, h => by omega

private theorem pow2_mul_even {u v : Nat} (hu : u ≤ 8) (hv : v ≤ 8) (hlt : u < v) :
    ∃ k : Nat, 0 < k ∧ pow2 v = pow2 u * (2 * k) := by
  refine ⟨2 ^ (v - u - 1), by positivity, ?_⟩
  rw [pow2_eq u hu, pow2_eq v hv]
  have hadd : u + (1 + (v - u - 1)) = v := by omega
  calc 2 ^ v = 2 ^ (u + (1 + (v - u - 1))) := by rw [hadd]
    _ = 2 ^ u * (2 ^ 1 * 2 ^ (v - u - 1)) := by rw [pow_add, pow_add]
    _ = 2 ^ u * (2 * 2 ^ (v - u - 1)) := by rw [pow_one]

private theorem nat_div_eq_of_eq {n d q r : ℕ} (hr : r < d) (heq : d * q + r = n) :
    n / d = q := by
  have hd : 0 < d := by omega
  have hdm := Nat.div_add_mod n d
  have hm := Nat.mod_lt n hd
  rcases Nat.lt_trichotomy (n / d) q with hlt | heq' | hgt
  · have h1 : d * (n / d + 1) ≤ d * q := Nat.mul_le_mul_left d hlt
    rw [Nat.mul_add, Nat.mul_one] at h1
    omega
  · exact heq'
  · have h1 : d * (q + 1) ≤ d * (n / d) := Nat.mul_le_mul_left d hgt
    rw [Nat.mul_add, Nat.mul_one] at h1
    omega

private theorem hasBit_add_pow2_self {m u : Nat} (h0 : hasBit m u = false) :
    hasBit (m + pow2 u) u = true := by
  have hpos : 0 < pow2 u := pow2_pos u
  have hdiv : (m + pow2 u) / pow2 u = m / pow2 u + 1 :=
    nat_div_eq_of_eq (Nat.mod_lt m hpos) (by
      have hdm := Nat.div_add_mod m (pow2 u)
      rw [Nat.mul_add, Nat.mul_one]
      omega)
  have hne : (m / pow2 u) % 2 ≠ 1 := by
    intro h1
    have ht : hasBit m u = true := by simp only [hasBit, Nat.beq_eq]; exact h1
    rw [h0] at ht
    exact Bool.false_ne_true ht
  simp only [hasBit, hdiv, Nat.beq_eq]
  omega

private theorem hasBit_add_pow2_ne {m u v : Nat} (hu : u ≤ 8) (hv : v ≤ 8) (hne : u ≠ v)
    (h0 : hasBit m v = false) :
    hasBit (m + pow2 v) u = hasBit m u := by
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · obtain ⟨k, _, hk⟩ := pow2_mul_even hu hv hlt
    have hpos : 0 < pow2 u := pow2_pos u
    have hdiv : (m + pow2 v) / pow2 u = m / pow2 u + 2 * k :=
      nat_div_eq_of_eq (Nat.mod_lt m hpos) (by
        have hdm := Nat.div_add_mod m (pow2 u)
        rw [Nat.mul_add, ← hk]
        omega)
    have hmod : (m / pow2 u + 2 * k) % 2 = (m / pow2 u) % 2 := by omega
    simp only [hasBit, hdiv, hmod]
  · obtain ⟨k, _, hk⟩ := pow2_mul_even hv hu hgt
    have hd_pos : 0 < pow2 u := pow2_pos u
    have hs_pos : 0 < pow2 v := pow2_pos v
    set d := pow2 u
    set s := pow2 v
    set q := m / d
    set r := m % d
    have hdm : d * q + r = m := Nat.div_add_mod m d
    have hr_lt : r < d := Nat.mod_lt m hd_pos
    have hrm : s * (r / s) + r % s = r := Nat.div_add_mod r s
    have hrm_lt : r % s < s := Nat.mod_lt r hs_pos
    have hms : m / s = 2 * k * q + r / s :=
      nat_div_eq_of_eq hrm_lt (by
        have h1 : s * (2 * k * q + r / s) + r % s = (s * (2 * k)) * q + (s * (r / s) + r % s) := by ring
        rw [h1, ← hk, hrm, hdm])
    have hne1 : (m / s) % 2 ≠ 1 := by
      intro h1
      have ht : hasBit m v = true := by simp only [hasBit, Nat.beq_eq]; exact h1
      rw [h0] at ht
      exact Bool.false_ne_true ht
    have hre : (r / s) % 2 = 0 := by
      have h2kq : 2 * k * q = 2 * (k * q) := by ring
      rw [hms, h2kq] at hne1
      omega
    have hrs_lt : r / s < 2 * k := by
      by_contra hge
      have hge' : 2 * k ≤ r / s := by omega
      have hmul : s * (2 * k) ≤ s * (r / s) := Nat.mul_le_mul_left s hge'
      rw [← hk] at hmul
      omega
    have hrs_le : r / s + 2 ≤ 2 * k := by omega
    have hmul2 : s * (r / s + 2) ≤ s * (2 * k) := Nat.mul_le_mul_left s hrs_le
    rw [← hk] at hmul2
    have hrs_bound : r + s < d := by
      have : s * (r / s + 2) = s * (r / s) + s + s := by ring
      omega
    have hdiv : (m + s) / d = q :=
      nat_div_eq_of_eq hrs_bound (by rw [← add_assoc, hdm])
    unfold hasBit
    rw [show (m + s) / pow2 u = m / pow2 u from hdiv]

private theorem sum_pow2_eq : ∀ w : Nat, w ≤ 8 → (∑ u : Fin w, pow2 u.val) = pow2 w - 1
  | 0, _ => by decide
  | 1, _ => by decide
  | 2, _ => by decide
  | 3, _ => by decide
  | 4, _ => by decide
  | 5, _ => by decide
  | 6, _ => by decide
  | 7, _ => by decide
  | 8, _ => by decide
  | _ + 9, h => by omega

private theorem hasBit_zero (u : Nat) : hasBit 0 u = false := by
  simp only [hasBit, Nat.zero_div, Nat.zero_mod]
  rfl

private theorem hasBit_sum_pow2 {w : Nat} (hw : w ≤ 8) (S : Finset (Fin w)) :
    ∀ u : Fin w, hasBit (∑ x ∈ S, pow2 x.val) u.val = decide (u ∈ S) := by
  induction S using Finset.induction_on with
  | empty =>
    intro u
    simp [hasBit_zero]
  | @insert a s ha ih =>
    intro u
    rw [Finset.sum_insert ha, add_comm]
    have ha0 : hasBit (∑ x ∈ s, pow2 x.val) a.val = false := by
      rw [ih a]; simp [ha]
    by_cases hua : u = a
    · subst hua
      rw [hasBit_add_pow2_self ha0]
      simp
    · have hne : u.val ≠ a.val := fun h => hua (Fin.ext h)
      rw [hasBit_add_pow2_ne (by omega) (by omega) hne ha0, ih u]
      simp [hua]

private theorem all_decided_of_sum_eq {w : Nat} (hw : w ≤ 8) (P : Fin w → Bool)
    (hsum : (∑ u : Fin w, if P u = true then pow2 u.val else 0) = pow2 w - 1) :
    ∀ u : Fin w, P u = true := by
  intro u₀
  by_contra hne
  have hf : P u₀ = false := Bool.eq_false_iff.mpr hne
  have h1 : (∑ u : Fin w, if P u = true then pow2 u.val else 0) =
      (if P u₀ = true then pow2 u₀.val else 0) +
      ∑ u ∈ Finset.univ.erase u₀, if P u = true then pow2 u.val else 0 :=
    (Finset.add_sum_erase Finset.univ _ (Finset.mem_univ u₀)).symm
  have h2 : (∑ u ∈ Finset.univ.erase u₀, if P u = true then pow2 u.val else 0) ≤
      ∑ u ∈ Finset.univ.erase u₀, pow2 u.val :=
    Finset.sum_le_sum fun u _ => by split_ifs <;> omega
  have h3 : pow2 u₀.val + ∑ u ∈ Finset.univ.erase u₀, pow2 u.val = pow2 w - 1 := by
    rw [Finset.add_sum_erase Finset.univ (fun u : Fin w => pow2 u.val) (Finset.mem_univ u₀)]
    exact sum_pow2_eq w hw
  have hpos : 0 < pow2 u₀.val := pow2_pos u₀.val
  rw [hf] at h1
  simp only [Bool.false_eq_true, ↓reduceIte, zero_add] at h1
  omega

private def finSwap {n : ℕ} (a b : Fin n) : Fin n ≃ Fin n where
  toFun x := if x = a then b else if x = b then a else x
  invFun x := if x = a then b else if x = b then a else x
  left_inv x := by
    by_cases hxa : x = a
    · rw [hxa]; by_cases hab : a = b <;> simp [hab]
    · by_cases hxb : x = b
      · rw [hxb]; simp
      · simp [hxa, hxb]
  right_inv x := by
    by_cases hxa : x = a
    · rw [hxa]; by_cases hab : a = b <;> simp [hab]
    · by_cases hxb : x = b
      · rw [hxb]; simp
      · simp [hxa, hxb]

private theorem finExistsMax : ∀ {n : ℕ} (f : Fin (n + 1) → ℕ),
    ∃ v : Fin (n + 1), ∀ u : Fin (n + 1), f u ≤ f v
  | 0, f => ⟨0, fun u => by have hu : u = 0 := Fin.ext (by omega); rw [hu]⟩
  | n + 1, f => by
    obtain ⟨v, hv⟩ := finExistsMax (fun i : Fin (n + 1) => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
    let vl : Fin (n + 2) := ⟨n + 1, Nat.lt_succ_self (n + 1)⟩
    let vc : Fin (n + 2) := ⟨v.val, Nat.lt_succ_of_lt v.isLt⟩
    by_cases h : f vc ≤ f vl
    · refine ⟨vl, fun u => ?_⟩
      by_cases hu : u.val < n + 1
      · have h1 := hv ⟨u.val, hu⟩
        have heq : (⟨u.val, Nat.lt_succ_of_lt hu⟩ : Fin (n + 2)) = u := Fin.ext rfl
        rw [heq] at h1
        exact le_trans h1 h
      · have heq : u = vl := Fin.ext (by dsimp [vl]; omega)
        rw [heq]
    · refine ⟨vc, fun u => ?_⟩
      by_cases hu : u.val < n + 1
      · have h1 := hv ⟨u.val, hu⟩
        have heq : (⟨u.val, Nat.lt_succ_of_lt hu⟩ : Fin (n + 2)) = u := Fin.ext rfl
        rwa [heq] at h1
      · have heq : u = vl := Fin.ext (by dsimp [vl]; omega)
        rw [heq]; omega

private noncomputable def finEquivOfInj {n : ℕ} (f : Fin n → Fin n)
    (hinj : Function.Injective f) : Fin n ≃ Fin n :=
  let hsurj : ∀ y : Fin n, ∃ x : Fin n, f x = y := fun y => by
    by_contra h
    have hnot : y ∉ Finset.univ.image f := by
      intro hy
      obtain ⟨x, _, hfx⟩ := Finset.mem_image.mp hy
      exact h ⟨x, hfx⟩
    have h1 : (insert y (Finset.univ.image f)).card ≤ (Finset.univ : Finset (Fin n)).card :=
      Finset.card_le_univ _
    rw [Finset.card_insert_of_notMem hnot, Finset.card_image_of_injective _ hinj] at h1
    omega
  { toFun := f
    invFun := fun y => Classical.choose (hsurj y)
    left_inv := fun x => hinj (Classical.choose_spec (hsurj (f x)))
    right_inv := fun y => Classical.choose_spec (hsurj y) }

private def padFractionalColoring {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (fc : FractionalColoring G) (target : ℚ) (hle : fc.totalWeight ≤ target) :
    FractionalColoring G where
  numSets := fc.numSets + 1
  sets i := if h : i.val = 0 then ∅ else fc.sets ⟨i.val - 1, by omega⟩
  weight i := if h : i.val = 0 then target - fc.totalWeight else fc.weight ⟨i.val - 1, by omega⟩
  nonneg i := by
    split_ifs with h
    · exact sub_nonneg.mpr hle
    · exact fc.nonneg ⟨i.val - 1, by omega⟩
  indep i := by
    split_ifs with h
    · exact IsIndepSet.empty G
    · exact fc.indep ⟨i.val - 1, by omega⟩
  covers v := by
    rw [Fin.sum_univ_succ]
    have h0 : (if v ∈ (if h : (0 : Fin (fc.numSets + 1)).val = 0 then ∅
        else fc.sets ⟨(0 : Fin (fc.numSets + 1)).val - 1, by omega⟩)
        then (if h : (0 : Fin (fc.numSets + 1)).val = 0 then target - fc.totalWeight
        else fc.weight ⟨(0 : Fin (fc.numSets + 1)).val - 1, by omega⟩) else 0) = 0 := by
      simp
    have hsucc : ∀ i : Fin fc.numSets,
        (if v ∈ (if h : i.succ.val = 0 then ∅ else fc.sets ⟨i.succ.val - 1, by omega⟩)
         then (if h : i.succ.val = 0 then target - fc.totalWeight else fc.weight ⟨i.succ.val - 1, by omega⟩)
         else 0) = if v ∈ fc.sets i then fc.weight i else 0 := by
      intro i
      have hne : i.succ.val ≠ 0 := Nat.succ_ne_zero i.val
      rw [dite_eq_right hne, dite_eq_right hne]
      have heq : (⟨i.succ.val - 1, by omega⟩ : Fin fc.numSets) = i := Fin.ext (by simp)
      rw [heq]
    rw [h0, zero_add, Finset.sum_congr rfl (fun i _ => hsucc i)]
    exact fc.covers v

private theorem padFractionalColoring_totalWeight {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (fc : FractionalColoring G) (target : ℚ) (hle : fc.totalWeight ≤ target) :
    (padFractionalColoring fc target hle).totalWeight = target := by
  unfold FractionalColoring.totalWeight padFractionalColoring
  dsimp only
  rw [Fin.sum_univ_succ]
  have h0 : (if h : (0 : Fin (fc.numSets + 1)).val = 0 then target - fc.totalWeight
      else fc.weight ⟨(0 : Fin (fc.numSets + 1)).val - 1, by omega⟩) = target - fc.totalWeight := by
    simp
  have hsucc : ∀ i : Fin fc.numSets,
      (if h : i.succ.val = 0 then target - fc.totalWeight
       else fc.weight ⟨i.succ.val - 1, by omega⟩) = fc.weight i := by
    intro i
    have hne : i.succ.val ≠ 0 := Nat.succ_ne_zero i.val
    rw [dite_eq_right hne]
    have heq : (⟨i.succ.val - 1, by omega⟩ : Fin fc.numSets) = i := Fin.ext (by simp)
    rw [heq]
  rw [h0, Finset.sum_congr rfl (fun i _ => hsucc i)]
  change (target - fc.totalWeight) + fc.totalWeight = target
  ring

private def isoTrans {U V W : Type*} {G : SimpleGraph U} {H : SimpleGraph V} {K : SimpleGraph W}
    (φ : G ≃g H) (ψ : H ≃g K) : G ≃g K where
  toFun u := ψ (φ u)
  invFun w := φ.symm (ψ.symm w)
  left_inv u := by simp
  right_inv w := by simp
  map_rel_iff' := by
    intro a b
    exact (ψ.map_rel_iff).trans (φ.map_rel_iff)

private def homOfIso {U V : Type*} {G : SimpleGraph U} {H : SimpleGraph V} (φ : G ≃g H) :
    G →g H where
  toFun := φ
  map_rel' h := φ.map_rel_iff.mpr h

private noncomputable def vdeg {n : ℕ} (G : SimpleGraph (Fin n)) (u : Fin n) : ℕ :=
  letI := Classical.decRel G.Adj
  (Finset.univ.filter fun v : Fin n => G.Adj u v).card

private theorem vdeg_eq_degree {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (u : Fin n) :
    vdeg G u = G.degree u := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  unfold vdeg
  congr 1
  ext v
  simp [SimpleGraph.mem_neighborFinset]

private theorem vdeg_iso {n : ℕ} {G H : SimpleGraph (Fin n)} (φ : G ≃g H) (u : Fin n) :
    vdeg H (φ u) = vdeg G u := by
  unfold vdeg
  refine Finset.card_bij (fun w _ => φ.symm w) ?_ ?_ ?_
  · intro w hw
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
    have h1 : H.Adj (φ u) (φ (φ.symm w)) := by rwa [φ.apply_symm_apply]
    exact φ.map_rel_iff.mp h1
  · intro w₁ _ w₂ _ h
    exact φ.symm.injective h
  · intro v hv
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
    refine ⟨φ v, ?_, φ.symm_apply_apply v⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact φ.map_rel_iff.mpr hv

private theorem k4Free_of_iso {U V : Type*} {G : SimpleGraph U} {H : SimpleGraph V}
    (φ : G ≃g H) (h : K4Free G) : K4Free H := by
  intro a b c d ⟨h1, h2, h3, h4, h5, h6⟩
  exact h (φ.symm a) (φ.symm b) (φ.symm c) (φ.symm d)
    ⟨φ.symm.map_rel_iff.mpr h1, φ.symm.map_rel_iff.mpr h2, φ.symm.map_rel_iff.mpr h3,
     φ.symm.map_rel_iff.mpr h4, φ.symm.map_rel_iff.mpr h5, φ.symm.map_rel_iff.mpr h6⟩

private theorem k23Free_of_iso {U V : Type*} {G : SimpleGraph U} {H : SimpleGraph V}
    (φ : G ≃g H) (h : K23Free G) : K23Free H := by
  intro p q r₁ r₂ r₃ hpq h12 h13 h23 ⟨h1, h2, h3, h4, h5, h6⟩
  exact h (φ.symm p) (φ.symm q) (φ.symm r₁) (φ.symm r₂) (φ.symm r₃)
    (fun heq => hpq (φ.symm.injective heq))
    (fun heq => h12 (φ.symm.injective heq))
    (fun heq => h13 (φ.symm.injective heq))
    (fun heq => h23 (φ.symm.injective heq))
    ⟨φ.symm.map_rel_iff.mpr h1, φ.symm.map_rel_iff.mpr h2, φ.symm.map_rel_iff.mpr h3,
     φ.symm.map_rel_iff.mpr h4, φ.symm.map_rel_iff.mpr h5, φ.symm.map_rel_iff.mpr h6⟩

private theorem w5Free_of_iso {U V : Type*} {G : SimpleGraph U} {H : SimpleGraph V}
    (φ : G ≃g H) (h : W5Free G) : W5Free H := by
  intro hub rim hrim ⟨hh, hr⟩
  exact h (φ.symm hub) (fun i => φ.symm (rim i))
    (fun i j hij => hrim (φ.symm.injective hij))
    ⟨fun i => φ.symm.map_rel_iff.mpr (hh i),
     fun i => φ.symm.map_rel_iff.mpr (hr i)⟩

private theorem k4Free_comap {U V : Type*} {G : SimpleGraph V} (f : U → V) (h : K4Free G) :
    K4Free (SimpleGraph.comap f G) :=
  fun a b c d habcd => h (f a) (f b) (f c) (f d) habcd

private theorem k23Free_comap {U V : Type*} {G : SimpleGraph V} {f : U → V}
    (hf : Function.Injective f) (h : K23Free G) :
    K23Free (SimpleGraph.comap f G) :=
  fun p q r₁ r₂ r₃ hpq h12 h13 h23 hadj =>
    h (f p) (f q) (f r₁) (f r₂) (f r₃)
      (fun e => hpq (hf e)) (fun e => h12 (hf e)) (fun e => h13 (hf e)) (fun e => h23 (hf e)) hadj

private theorem w5Free_comap {U V : Type*} {G : SimpleGraph V} {f : U → V}
    (hf : Function.Injective f) (h : W5Free G) :
    W5Free (SimpleGraph.comap f G) :=
  fun hub rim hrim ⟨hh, hr⟩ =>
    h (f hub) (fun i => f (rim i)) (fun i j hij => hrim (hf hij)) ⟨hh, hr⟩

end E1Helpers

/-! ## 2. `Rows9` Graphs, Extensions, and Isomorphism Checkers -/

section Rows9Graphs

private def graphOfRows (n : Nat) (g : Rows9) : SimpleGraph (Fin n) :=
  SimpleGraph.fromRel fun u v => adjBit g u.val v.val = true

private theorem isValidRows_irrefl {n : Nat} {g : Rows9} (hv : isValidRows n g = true) :
    ∀ i < n, adjBit g i i = false := by
  intro i hi
  have h1 := allLt_eq_true hv i hi
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at h1
  exact h1.1

private theorem isValidRows_symm {n : Nat} {g : Rows9} (hv : isValidRows n g = true) :
    ∀ i < n, ∀ j < n, adjBit g i j = adjBit g j i := by
  intro i hi j hj
  have h1 := allLt_eq_true hv i hi
  simp only [Bool.and_eq_true] at h1
  have h2 := allLt_eq_true h1.2 j hj
  exact (beqBool_eq_true _ _).mp h2

private theorem graphOfRows_adj {n : Nat} {g : Rows9} (hv : isValidRows n g = true)
    (u v : Fin n) : (graphOfRows n g).Adj u v ↔ adjBit g u.val v.val = true := by
  change (u ≠ v ∧ (adjBit g u.val v.val = true ∨ adjBit g v.val u.val = true)) ↔
    adjBit g u.val v.val = true
  constructor
  · rintro ⟨_, h | h⟩
    · exact h
    · rwa [isValidRows_symm hv v.val v.isLt u.val u.isLt] at h
  · intro h
    refine ⟨?_, Or.inl h⟩
    rintro rfl
    rw [isValidRows_irrefl hv u.val u.isLt] at h
    exact Bool.false_ne_true h

private theorem degRowsAux_eq_card {n : Nat} (g : Rows9) (u : Nat) :
    ∀ k, k ≤ n →
      degRowsAux g u k = (Finset.univ.filter fun v : Fin n => v.val < k ∧ adjBit g u v.val = true).card
  | 0, _ => by
    have hempty : (Finset.univ.filter fun v : Fin n => v.val < 0 ∧ adjBit g u v.val = true) = ∅ := by
      ext v; simp
    rw [hempty]; rfl
  | k + 1, hk => by
    have ih := degRowsAux_eq_card g u k (Nat.le_of_succ_le hk)
    let vk : Fin n := ⟨k, hk⟩
    let Sk := Finset.univ.filter fun v : Fin n => v.val < k ∧ adjBit g u v.val = true
    let Sk1 := Finset.univ.filter fun v : Fin n => v.val < k + 1 ∧ adjBit g u v.val = true
    change degRowsAux g u k + (if adjBit g u k = true then 1 else 0) = Sk1.card
    rw [ih]
    by_cases hadj : adjBit g u k = true
    · have hnot : vk ∉ Sk := by simp [Sk, vk]
      have heq : Sk1 = insert vk Sk := by
        ext v
        simp only [Sk1, Sk, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, vk]
        constructor
        · rintro ⟨hlt, ha⟩
          rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hlt) with h1 | h2
          · exact Or.inr ⟨h1, ha⟩
          · exact Or.inl (Fin.ext h2)
        · rintro (rfl | ⟨h1, ha⟩)
          · exact ⟨Nat.lt_succ_self k, hadj⟩
          · exact ⟨Nat.lt_succ_of_lt h1, ha⟩
      rw [heq, Finset.card_insert_of_notMem hnot]
      simp [hadj]
      rfl
    · have heq : Sk1 = Sk := by
        ext v
        simp only [Sk1, Sk, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨hlt, ha⟩
          rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hlt) with h1 | h2
          · exact ⟨h1, ha⟩
          · rw [h2] at ha; exact absurd ha hadj
        · rintro ⟨h1, ha⟩
          exact ⟨Nat.lt_succ_of_lt h1, ha⟩
      rw [heq]
      simp [hadj]
      rfl

private theorem degRows_eq_vdeg {n : Nat} {g : Rows9} (hv : isValidRows n g = true) (u : Fin n) :
    degRows g n u.val = vdeg (graphOfRows n g) u := by
  unfold degRows vdeg
  rw [degRowsAux_eq_card g u.val n (le_refl n)]
  congr 1
  ext v
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun h => (graphOfRows_adj hv u v).mpr h.2, fun h => ⟨v.isLt, (graphOfRows_adj hv u v).mp h⟩⟩

private def extendGraph (w : Nat) (g : Rows9) (mask : Nat) : SimpleGraph (Fin (w + 1)) :=
  SimpleGraph.fromRel fun u v => adjExt g w mask u.val v.val = true

private theorem adjExt_irrefl {w : Nat} {g : Rows9} (hv : isValidRows w g = true)
    (mask u : Nat) (_hu : u < w + 1) : adjExt g w mask u u = false := by
  unfold adjExt
  by_cases hlt : u < w
  · have hb : Nat.blt u w = true := Nat.blt_eq.mpr hlt
    simp only [hb, ↓reduceIte]
    exact isValidRows_irrefl hv u hlt
  · have hb : Nat.blt u w = false := Bool.eq_false_iff.mpr (fun h => hlt (Nat.blt_eq.mp h))
    simp [hb]

private theorem adjExt_symm {w : Nat} {g : Rows9} (hv : isValidRows w g = true)
    (mask u v : Nat) (hu : u < w + 1) (hvlt : v < w + 1) :
    adjExt g w mask u v = adjExt g w mask v u := by
  unfold adjExt
  by_cases h1 : u < w <;> by_cases h2 : v < w
  · have hb1 : Nat.blt u w = true := Nat.blt_eq.mpr h1
    have hb2 : Nat.blt v w = true := Nat.blt_eq.mpr h2
    simp only [hb1, hb2, ↓reduceIte]
    exact isValidRows_symm hv u h1 v h2
  · have hb1 : Nat.blt u w = true := Nat.blt_eq.mpr h1
    have hb2 : Nat.blt v w = false := Bool.eq_false_iff.mpr (fun h => h2 (Nat.blt_eq.mp h))
    have hveq : v = w := by omega
    subst hveq
    simp [hb1, hb2]
  · have hb1 : Nat.blt u w = false := Bool.eq_false_iff.mpr (fun h => h1 (Nat.blt_eq.mp h))
    have hb2 : Nat.blt v w = true := Nat.blt_eq.mpr h2
    have hueq : u = w := by omega
    subst hueq
    simp [hb1, hb2]
  · have hb1 : Nat.blt u w = false := Bool.eq_false_iff.mpr (fun h => h1 (Nat.blt_eq.mp h))
    have hb2 : Nat.blt v w = false := Bool.eq_false_iff.mpr (fun h => h2 (Nat.blt_eq.mp h))
    simp [hb1, hb2]

private theorem extendGraph_adj {w : Nat} {g : Rows9} (hv : isValidRows w g = true)
    (mask : Nat) (u v : Fin (w + 1)) :
    (extendGraph w g mask).Adj u v ↔ adjExt g w mask u.val v.val = true := by
  change (u ≠ v ∧ (adjExt g w mask u.val v.val = true ∨ adjExt g w mask v.val u.val = true)) ↔
    adjExt g w mask u.val v.val = true
  constructor
  · rintro ⟨_, h | h⟩
    · exact h
    · rwa [adjExt_symm hv mask v.val u.val v.isLt u.isLt] at h
  · intro h
    refine ⟨?_, Or.inl h⟩
    rintro rfl
    rw [adjExt_irrefl hv mask u.val u.isLt] at h
    exact Bool.false_ne_true h

private theorem adjExt_old_old {w : Nat} {g : Rows9} {mask u v : Nat}
    (hu : u < w) (hv : v < w) : adjExt g w mask u v = adjBit g u v := by
  have hb1 : Nat.blt u w = true := Nat.blt_eq.mpr hu
  have hb2 : Nat.blt v w = true := Nat.blt_eq.mpr hv
  simp [adjExt, hb1, hb2]

private theorem adjExt_old_new {w : Nat} {g : Rows9} {mask u : Nat} (hu : u < w) :
    adjExt g w mask u w = hasBit mask u := by
  have hb1 : Nat.blt u w = true := Nat.blt_eq.mpr hu
  have hb2 : Nat.blt w w = false := Bool.eq_false_iff.mpr (fun h => Nat.lt_irrefl w (Nat.blt_eq.mp h))
  simp [adjExt, hb1, hb2]

private theorem adjExt_new_old {w : Nat} {g : Rows9} {mask v : Nat} (hv : v < w) :
    adjExt g w mask w v = hasBit mask v := by
  have hb1 : Nat.blt w w = false := Bool.eq_false_iff.mpr (fun h => Nat.lt_irrefl w (Nat.blt_eq.mp h))
  have hb2 : Nat.blt v w = true := Nat.blt_eq.mpr hv
  simp [adjExt, hb1, hb2]

private theorem adjExt_mono {w : Nat} {g : Rows9} {inMask mask : Nat}
    (hsub : ∀ u < w, hasBit inMask u = true → hasBit mask u = true)
    {u v : Nat} (h : adjExt g w inMask u v = true) :
    adjExt g w mask u v = true := by
  unfold adjExt at h ⊢
  by_cases h1 : u < w
  · have hb1 : Nat.blt u w = true := Nat.blt_eq.mpr h1
    simp only [hb1, ↓reduceIte] at h ⊢
    by_cases h2 : v < w
    · have hb2 : Nat.blt v w = true := Nat.blt_eq.mpr h2
      simp only [hb2, ↓reduceIte] at h ⊢
      exact h
    · have hb2 : Nat.blt v w = false := Bool.eq_false_iff.mpr (fun hk => h2 (Nat.blt_eq.mp hk))
      simp only [hb2, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at h ⊢
      exact ⟨h.1, hsub u h1 h.2⟩
  · have hb1 : Nat.blt u w = false := Bool.eq_false_iff.mpr (fun hk => h1 (Nat.blt_eq.mp hk))
    simp only [hb1, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, Nat.blt_eq] at h ⊢
    exact ⟨h.1, hsub v h.1.2 h.2⟩

private theorem vdeg_extendGraph_last {w : Nat} {g : Rows9} (hv : isValidRows w g = true)
    (mask : Nat) :
    vdeg (extendGraph w g mask) ⟨w, Nat.lt_succ_self w⟩ =
      (Finset.univ.filter fun u : Fin w => hasBit mask u.val = true).card := by
  unfold vdeg
  symm
  refine Finset.card_bij (fun u _ => (⟨u.val, Nat.lt_succ_of_lt u.isLt⟩ : Fin (w + 1))) ?_ ?_ ?_
  · intro u hu
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
    rw [extendGraph_adj hv, adjExt_new_old u.isLt]
    exact hu
  · intro u₁ _ u₂ _ heq
    exact Fin.ext (congrArg (fun x : Fin (w + 1) => x.val) heq)
  · intro v hvmem
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hvmem
    rw [extendGraph_adj hv] at hvmem
    have hlt : v.val < w := by
      by_contra hge
      have hveq : v.val = w := by omega
      rw [hveq, adjExt_irrefl hv mask w (Nat.lt_succ_self w)] at hvmem
      exact Bool.false_ne_true hvmem
    refine ⟨⟨v.val, hlt⟩, ?_, Fin.ext rfl⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rwa [adjExt_new_old hlt] at hvmem

private theorem vdeg_extendGraph_old {w : Nat} {g : Rows9} (hv : isValidRows w g = true)
    (mask : Nat) (u : Fin w) :
    vdeg (extendGraph w g mask) ⟨u.val, Nat.lt_succ_of_lt u.isLt⟩ =
      degRows g w u.val + (if hasBit mask u.val = true then 1 else 0) := by
  let : DecidableRel (extendGraph w g mask).Adj := Classical.decRel (extendGraph w g mask).Adj
  let uf : Fin (w + 1) := ⟨u.val, Nat.lt_succ_of_lt u.isLt⟩
  let wf : Fin (w + 1) := ⟨w, Nat.lt_succ_self w⟩
  let N := Finset.univ.filter fun v : Fin (w + 1) => (extendGraph w g mask).Adj uf v
  let Nold := N.filter fun v : Fin (w + 1) => v.val < w
  have hNold_card : Nold.card = degRows g w u.val := by
    unfold degRows
    rw [degRowsAux_eq_card g u.val w (le_refl w)]
    symm
    refine Finset.card_bij (fun v _ => (⟨v.val, Nat.lt_succ_of_lt v.isLt⟩ : Fin (w + 1))) ?_ ?_ ?_
    · intro v hvmem
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hvmem
      simp only [Nold, N, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨?_, v.isLt⟩
      rw [extendGraph_adj hv]
      dsimp only [uf]
      rw [adjExt_old_old u.isLt v.isLt]
      exact hvmem.2
    · intro v₁ _ v₂ _ heq
      exact Fin.ext (congrArg (fun x : Fin (w + 1) => x.val) heq)
    · intro v hvmem
      simp only [Nold, N, Finset.mem_filter, Finset.mem_univ, true_and] at hvmem
      refine ⟨⟨v.val, hvmem.2⟩, ?_, Fin.ext rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨hvmem.2, ?_⟩
      have hadj := (extendGraph_adj hv mask uf v).mp hvmem.1
      dsimp only [uf] at hadj
      rwa [adjExt_old_old u.isLt hvmem.2] at hadj
  unfold vdeg
  change N.card = degRows g w u.val + (if hasBit mask u.val = true then 1 else 0)
  by_cases hbit : hasBit mask u.val = true
  · have hwf_not : wf ∉ Nold := by simp [Nold, wf]
    have hNeq : N = insert wf Nold := by
      ext v
      simp only [Nold, Finset.mem_filter, Finset.mem_insert, wf]
      constructor
      · intro hvmem
        by_cases hlt : v.val < w
        · exact Or.inr ⟨hvmem, hlt⟩
        · exact Or.inl (Fin.ext (by dsimp only; omega))
      · rintro (rfl | ⟨hvmem, _⟩)
        · simp only [N, Finset.mem_filter, Finset.mem_univ, true_and]
          rw [extendGraph_adj hv]
          dsimp only [uf]
          rw [adjExt_old_new u.isLt]
          exact hbit
        · exact hvmem
    rw [hNeq, Finset.card_insert_of_notMem hwf_not, hNold_card]
    simp [hbit]
  · have hNeq : N = Nold := by
      ext v
      simp only [Nold, Finset.mem_filter]
      constructor
      · intro hvmem
        refine ⟨hvmem, ?_⟩
        by_contra hge
        have hveq : v.val = w := by omega
        dsimp only [N] at hvmem
        have hadj := (extendGraph_adj hv mask uf v).mp (Finset.mem_filter.mp hvmem).2
        dsimp only [uf] at hadj
        rw [hveq, adjExt_old_new u.isLt] at hadj
        exact hbit hadj
      · exact fun h => h.1
    rw [hNeq, hNold_card]
    simp [hbit]

private noncomputable def checkPermBijection_equiv {n : Nat} {p : Perm9}
    (h : checkPermBijection n p = true) : Fin n ≃ Fin n := by
  have hlt : ∀ i : Fin n, permAt p i.val < n := fun i => by
    have h1 := allLt_eq_true h i.val i.isLt
    simp only [Bool.and_eq_true, Nat.blt_eq] at h1
    exact h1.1
  let f : Fin n → Fin n := fun i => ⟨permAt p i.val, hlt i⟩
  have hinj : Function.Injective f := by
    intro i j hij
    have heq : permAt p i.val = permAt p j.val := congrArg Fin.val hij
    rcases Nat.lt_trichotomy i.val j.val with h1 | h2 | h3
    · have hj := allLt_eq_true h j.val j.isLt
      simp only [Bool.and_eq_true] at hj
      have hne := allLt_eq_true hj.2 i.val h1
      simp only [Bool.not_eq_true'] at hne
      have ht : Nat.beq (permAt p j.val) (permAt p i.val) = true := Nat.beq_eq.mpr heq.symm
      rw [hne] at ht
      exact absurd ht Bool.false_ne_true
    · exact Fin.ext h2
    · have hi := allLt_eq_true h i.val i.isLt
      simp only [Bool.and_eq_true] at hi
      have hne := allLt_eq_true hi.2 j.val h3
      simp only [Bool.not_eq_true'] at hne
      have ht : Nat.beq (permAt p i.val) (permAt p j.val) = true := Nat.beq_eq.mpr heq
      rw [hne] at ht
      exact absurd ht Bool.false_ne_true
  exact finEquivOfInj f hinj

private theorem checkPermBijection_equiv_val {n : Nat} {p : Perm9}
    (h : checkPermBijection n p = true) (i : Fin n) :
    (checkPermBijection_equiv h i).val = permAt p i.val := rfl

private noncomputable def checkExtIso_iso {w : Nat} {g target : Rows9}
    (hg : isValidRows w g = true) (ht : isValidRows (w + 1) target = true)
    {inMask : Nat} {p : Perm9} (h : checkExtIso w g inMask target p = true) :
    extendGraph w g inMask ≃g graphOfRows (w + 1) target := by
  simp only [checkExtIso, Bool.and_eq_true] at h
  let e := checkPermBijection_equiv h.1
  refine { toEquiv := e, map_rel_iff' := ?_ }
  intro u v
  rw [graphOfRows_adj ht, extendGraph_adj hg]
  dsimp only [e]
  rw [checkPermBijection_equiv_val h.1 u, checkPermBijection_equiv_val h.1 v]
  rcases Nat.lt_trichotomy u.val v.val with hlt | heq | hgt
  · have h1 := allLt_eq_true h.2 v.val v.isLt
    have h2 := (beqBool_eq_true _ _).mp (allLt_eq_true h1 u.val hlt)
    rw [adjExt_symm hg inMask v.val u.val v.isLt u.isLt] at h2
    rw [isValidRows_symm ht (permAt p v.val) (e v).isLt (permAt p u.val) (e u).isLt] at h2
    rw [h2]
  · have hveq : u = v := Fin.ext heq
    subst hveq
    rw [isValidRows_irrefl ht (permAt p u.val) (e u).isLt, adjExt_irrefl hg inMask u.val u.isLt]
  · have h1 := allLt_eq_true h.2 u.val u.isLt
    have h2 := (beqBool_eq_true _ _).mp (allLt_eq_true h1 v.val hgt)
    rw [h2]

private noncomputable def checkGraphIso_iso {n : Nat} {g target : Rows9}
    (hg : isValidRows n g = true) (ht : isValidRows n target = true)
    {p : Perm9} (h : checkGraphIso n g target p = true) :
    graphOfRows n g ≃g graphOfRows n target := by
  simp only [checkGraphIso, Bool.and_eq_true] at h
  let e := checkPermBijection_equiv h.1
  refine { toEquiv := e, map_rel_iff' := ?_ }
  intro u v
  rw [graphOfRows_adj ht, graphOfRows_adj hg]
  dsimp only [e]
  rw [checkPermBijection_equiv_val h.1 u, checkPermBijection_equiv_val h.1 v]
  rcases Nat.lt_trichotomy u.val v.val with hlt | heq | hgt
  · have h1 := allLt_eq_true h.2 v.val v.isLt
    have h2 := (beqBool_eq_true _ _).mp (allLt_eq_true h1 u.val hlt)
    rw [isValidRows_symm hg v.val v.isLt u.val u.isLt] at h2
    rw [isValidRows_symm ht (permAt p v.val) (e v).isLt (permAt p u.val) (e u).isLt] at h2
    rw [h2]
  · have hveq : u = v := Fin.ext heq
    subst hveq
    rw [isValidRows_irrefl ht (permAt p u.val) (e u).isLt, isValidRows_irrefl hg u.val u.isLt]
  · have h1 := allLt_eq_true h.2 u.val u.isLt
    have h2 := (beqBool_eq_true _ _).mp (allLt_eq_true h1 v.val hgt)
    rw [h2]

end Rows9Graphs

/-! ## 3. Soundness of `AugCert` and `ClassCert` -/

section CertSoundness

private theorem checkAugCert_sound {w md countCurr : Nat} (hw : w ≤ 8)
    {g : Rows9} (hg : isValidRows w g = true)
    {repsCurr : RepTree Rows9}
    (hrepsCurr : ∀ idx < countCurr, isValidRows (w + 1) (repsCurr.get idx) = true)
    {mask : Nat}
    (hK4 : K4Free (extendGraph w g mask))
    (hK23 : K23Free (extendGraph w g mask))
    (hW5 : W5Free (extendGraph w g mask))
    (hmd : ∀ v : Fin (w + 1), md ≤ vdeg (extendGraph w g mask) v)
    (hmax : ∀ u : Fin (w + 1), vdeg (extendGraph w g mask) u ≤
      vdeg (extendGraph w g mask) ⟨w, Nat.lt_succ_self w⟩)
    (cert : AugCert) :
    ∀ (inMask outMask outCnt : Nat),
      (∀ u < w, ¬ (hasBit inMask u = true ∧ hasBit outMask u = true)) →
      (∀ u < w, hasBit inMask u = true → hasBit mask u = true) →
      (∀ u < w, hasBit outMask u = true → hasBit mask u = false) →
      outCnt = (Finset.univ.filter fun u : Fin w => hasBit outMask u.val = true).card →
      inMask + outMask = (∑ u : Fin w,
        if (hasBit inMask u.val || hasBit outMask u.val) = true then pow2 u.val else 0) →
      checkAugCert w md g repsCurr countCurr cert inMask outMask outCnt = true →
      ∃ target < countCurr,
        Nonempty (extendGraph w g mask ≃g graphOfRows (w + 1) (repsCurr.get target)) := by
  have hdeg_le_rem : ∀ (outMask outCnt : Nat),
      (∀ u < w, hasBit outMask u = true → hasBit mask u = false) →
      outCnt = (Finset.univ.filter fun u : Fin w => hasBit outMask u.val = true).card →
      vdeg (extendGraph w g mask) ⟨w, Nat.lt_succ_self w⟩ ≤ w - outCnt := by
    intro outMask outCnt hout houtCnt
    rw [vdeg_extendGraph_last hg mask]
    let A := Finset.univ.filter fun u : Fin w => hasBit mask u.val = true
    let B := Finset.univ.filter fun u : Fin w => hasBit outMask u.val = true
    have hdisj : Disjoint A B := by
      rw [Finset.disjoint_left]
      intro u huA huB
      simp only [A, B, Finset.mem_filter, Finset.mem_univ, true_and] at huA huB
      have hf := hout u.val u.isLt huB
      rw [hf] at huA
      exact Bool.false_ne_true huA
    have hle : (A ∪ B).card ≤ (Finset.univ : Finset (Fin w)).card := Finset.card_le_univ _
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_univ, Fintype.card_fin] at hle
    change A.card ≤ w - outCnt
    have : outCnt = B.card := houtCnt
    omega
  induction cert with
  | wDegLow =>
    intro inMask outMask outCnt _ _ hout houtCnt _ hcheck
    simp only [checkAugCert, Nat.blt_eq] at hcheck
    have h1 := hmd ⟨w, Nat.lt_succ_self w⟩
    have h2 := hdeg_le_rem outMask outCnt hout houtCnt
    omega
  | notMax u =>
    intro inMask outMask outCnt _ hin hout houtCnt _ hcheck
    simp only [checkAugCert, Bool.and_eq_true, Nat.blt_eq] at hcheck
    rcases hcheck with ⟨hu, hlt⟩
    let uf : Fin w := ⟨u, hu⟩
    have h1 := hmax ⟨u, Nat.lt_succ_of_lt hu⟩
    rw [vdeg_extendGraph_old hg mask uf] at h1
    dsimp only [uf] at h1
    have h2 := hdeg_le_rem outMask outCnt hout houtCnt
    have hbit_le : (if hasBit inMask u = true then 1 else 0) ≤
        (if hasBit mask u = true then 1 else 0) := by
      by_cases h : hasBit inMask u = true
      · simp [h, hin u hu h]
      · simp [h]
    omega
  | k4 a b c =>
    intro inMask outMask outCnt _ hin _ _ _ hcheck
    simp only [checkAugCert, Bool.and_eq_true, Nat.blt_eq] at hcheck
    rcases hcheck with ⟨⟨⟨⟨⟨⟨⟨⟨ha, hb⟩, hc⟩, hia⟩, hib⟩, hic⟩, hab⟩, hac⟩, hbc⟩
    exfalso
    refine hK4 ⟨a, Nat.lt_succ_of_lt ha⟩ ⟨b, Nat.lt_succ_of_lt hb⟩
      ⟨c, Nat.lt_succ_of_lt hc⟩ ⟨w, Nat.lt_succ_self w⟩ ?_
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [extendGraph_adj hg, adjExt_old_old ha hb]; exact hab
    · rw [extendGraph_adj hg, adjExt_old_old ha hc]; exact hac
    · rw [extendGraph_adj hg, adjExt_old_new ha]; exact hin a ha hia
    · rw [extendGraph_adj hg, adjExt_old_old hb hc]; exact hbc
    · rw [extendGraph_adj hg, adjExt_old_new hb]; exact hin b hb hib
    · rw [extendGraph_adj hg, adjExt_old_new hc]; exact hin c hc hic
  | k23Side3 a b x y =>
    intro inMask outMask outCnt _ hin _ _ _ hcheck
    simp only [checkAugCert, Bool.and_eq_true, Nat.blt_eq, Bool.not_eq_true'] at hcheck
    rcases hcheck with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨ha, hb⟩, hx⟩, hy⟩, hab_ne⟩, hxy_ne⟩, hia⟩, hib⟩, hax⟩, hay⟩, hbx⟩, hby⟩
    have hne_ab : (⟨a, Nat.lt_succ_of_lt ha⟩ : Fin (w + 1)) ≠ ⟨b, Nat.lt_succ_of_lt hb⟩ := fun h => by
      have heq : a = b := Fin.mk.inj h
      have ht : Nat.beq a b = true := Nat.beq_eq.mpr heq
      rw [hab_ne] at ht; exact Bool.false_ne_true ht
    have hne_xy : (⟨x, Nat.lt_succ_of_lt hx⟩ : Fin (w + 1)) ≠ ⟨y, Nat.lt_succ_of_lt hy⟩ := fun h => by
      have heq : x = y := Fin.mk.inj h
      have ht : Nat.beq x y = true := Nat.beq_eq.mpr heq
      rw [hxy_ne] at ht; exact Bool.false_ne_true ht
    have hne_xw : (⟨x, Nat.lt_succ_of_lt hx⟩ : Fin (w + 1)) ≠ ⟨w, Nat.lt_succ_self w⟩ := fun h => by
      have : x = w := Fin.mk.inj h; omega
    have hne_yw : (⟨y, Nat.lt_succ_of_lt hy⟩ : Fin (w + 1)) ≠ ⟨w, Nat.lt_succ_self w⟩ := fun h => by
      have : y = w := Fin.mk.inj h; omega
    exfalso
    refine hK23 ⟨a, Nat.lt_succ_of_lt ha⟩ ⟨b, Nat.lt_succ_of_lt hb⟩
      ⟨x, Nat.lt_succ_of_lt hx⟩ ⟨y, Nat.lt_succ_of_lt hy⟩ ⟨w, Nat.lt_succ_self w⟩
      hne_ab hne_xy hne_xw hne_yw ?_
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [extendGraph_adj hg, adjExt_old_old ha hx]; exact hax
    · rw [extendGraph_adj hg, adjExt_old_old ha hy]; exact hay
    · rw [extendGraph_adj hg, adjExt_old_new ha]; exact hin a ha hia
    · rw [extendGraph_adj hg, adjExt_old_old hb hx]; exact hbx
    · rw [extendGraph_adj hg, adjExt_old_old hb hy]; exact hby
    · rw [extendGraph_adj hg, adjExt_old_new hb]; exact hin b hb hib
  | k23Side2 x a b c =>
    intro inMask outMask outCnt _ hin _ _ _ hcheck
    simp only [checkAugCert, Bool.and_eq_true, Nat.blt_eq, Bool.not_eq_true'] at hcheck
    rcases hcheck with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hx, ha⟩, hb⟩, hc⟩, hab_ne⟩, hac_ne⟩, hbc_ne⟩, hia⟩, hib⟩, hic⟩, hxa⟩, hxb⟩, hxc⟩
    have hne_xw : (⟨x, Nat.lt_succ_of_lt hx⟩ : Fin (w + 1)) ≠ ⟨w, Nat.lt_succ_self w⟩ := fun h => by
      have : x = w := Fin.mk.inj h; omega
    have hne_ab : (⟨a, Nat.lt_succ_of_lt ha⟩ : Fin (w + 1)) ≠ ⟨b, Nat.lt_succ_of_lt hb⟩ := fun h => by
      have ht : Nat.beq a b = true := Nat.beq_eq.mpr (Fin.mk.inj h)
      rw [hab_ne] at ht; exact Bool.false_ne_true ht
    have hne_ac : (⟨a, Nat.lt_succ_of_lt ha⟩ : Fin (w + 1)) ≠ ⟨c, Nat.lt_succ_of_lt hc⟩ := fun h => by
      have ht : Nat.beq a c = true := Nat.beq_eq.mpr (Fin.mk.inj h)
      rw [hac_ne] at ht; exact Bool.false_ne_true ht
    have hne_bc : (⟨b, Nat.lt_succ_of_lt hb⟩ : Fin (w + 1)) ≠ ⟨c, Nat.lt_succ_of_lt hc⟩ := fun h => by
      have ht : Nat.beq b c = true := Nat.beq_eq.mpr (Fin.mk.inj h)
      rw [hbc_ne] at ht; exact Bool.false_ne_true ht
    exfalso
    refine hK23 ⟨x, Nat.lt_succ_of_lt hx⟩ ⟨w, Nat.lt_succ_self w⟩
      ⟨a, Nat.lt_succ_of_lt ha⟩ ⟨b, Nat.lt_succ_of_lt hb⟩ ⟨c, Nat.lt_succ_of_lt hc⟩
      hne_xw hne_ab hne_ac hne_bc ?_
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [extendGraph_adj hg, adjExt_old_old hx ha]; exact hxa
    · rw [extendGraph_adj hg, adjExt_old_old hx hb]; exact hxb
    · rw [extendGraph_adj hg, adjExt_old_old hx hc]; exact hxc
    · rw [extendGraph_adj hg, adjExt_new_old ha]; exact hin a ha hia
    · rw [extendGraph_adj hg, adjExt_new_old hb]; exact hin b hb hib
    · rw [extendGraph_adj hg, adjExt_new_old hc]; exact hin c hc hic
  | w5 hub r0 r1 r2 r3 r4 =>
    intro inMask outMask outCnt _ hin _ _ _ hcheck
    simp only [checkAugCert, Bool.and_eq_true, Nat.ble_eq] at hcheck
    rcases hcheck with
      ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hh, hr0⟩, hr1⟩, hr2⟩, hr3⟩, hr4⟩, hd⟩,
        eh0⟩, eh1⟩, eh2⟩, eh3⟩, eh4⟩, e01⟩, e12⟩, e23⟩, e34⟩, e40⟩
    simp only [allDistinct5, Bool.and_eq_true, Bool.not_eq_true'] at hd
    rcases hd with ⟨⟨⟨⟨⟨⟨⟨⟨⟨d01, d02⟩, d03⟩, d04⟩, d12⟩, d13⟩, d14⟩, d23⟩, d24⟩, d34⟩
    let rim : Fin 5 → Fin (w + 1) := fun i =>
      match i.val with
      | 0 => ⟨r0, Nat.lt_succ_of_le hr0⟩
      | 1 => ⟨r1, Nat.lt_succ_of_le hr1⟩
      | 2 => ⟨r2, Nat.lt_succ_of_le hr2⟩
      | 3 => ⟨r3, Nat.lt_succ_of_le hr3⟩
      | _ => ⟨r4, Nat.lt_succ_of_le hr4⟩
    have hneq_of_f : ∀ {x y : Nat}, Nat.beq x y = false → x ≠ y := fun hf heq => by
      have ht := Nat.beq_eq.mpr heq; rw [hf] at ht; exact Bool.false_ne_true ht
    have hrim_inj : Function.Injective rim := by
      intro i j hij
      have hval : (rim i).val = (rim j).val := congrArg Fin.val hij
      fin_cases i <;> fin_cases j <;> first
        | rfl
        | exact absurd (show r0 = r1 from hval) (hneq_of_f d01)
        | exact absurd (show r0 = r2 from hval) (hneq_of_f d02)
        | exact absurd (show r0 = r3 from hval) (hneq_of_f d03)
        | exact absurd (show r0 = r4 from hval) (hneq_of_f d04)
        | exact absurd (show r1 = r2 from hval) (hneq_of_f d12)
        | exact absurd (show r1 = r3 from hval) (hneq_of_f d13)
        | exact absurd (show r1 = r4 from hval) (hneq_of_f d14)
        | exact absurd (show r2 = r3 from hval) (hneq_of_f d23)
        | exact absurd (show r2 = r4 from hval) (hneq_of_f d24)
        | exact absurd (show r3 = r4 from hval) (hneq_of_f d34)
        | exact absurd (show r1 = r0 from hval).symm (hneq_of_f d01)
        | exact absurd (show r2 = r0 from hval).symm (hneq_of_f d02)
        | exact absurd (show r3 = r0 from hval).symm (hneq_of_f d03)
        | exact absurd (show r4 = r0 from hval).symm (hneq_of_f d04)
        | exact absurd (show r2 = r1 from hval).symm (hneq_of_f d12)
        | exact absurd (show r3 = r1 from hval).symm (hneq_of_f d13)
        | exact absurd (show r4 = r1 from hval).symm (hneq_of_f d14)
        | exact absurd (show r3 = r2 from hval).symm (hneq_of_f d23)
        | exact absurd (show r4 = r2 from hval).symm (hneq_of_f d24)
        | exact absurd (show r4 = r3 from hval).symm (hneq_of_f d34)
    exfalso
    refine hW5 ⟨hub, Nat.lt_succ_of_le hh⟩ rim hrim_inj ⟨?_, ?_⟩
    · intro i
      fin_cases i
      · change (extendGraph w g mask).Adj ⟨hub, Nat.lt_succ_of_le hh⟩ ⟨r0, Nat.lt_succ_of_le hr0⟩
        rw [extendGraph_adj hg]; exact adjExt_mono hin eh0
      · change (extendGraph w g mask).Adj ⟨hub, Nat.lt_succ_of_le hh⟩ ⟨r1, Nat.lt_succ_of_le hr1⟩
        rw [extendGraph_adj hg]; exact adjExt_mono hin eh1
      · change (extendGraph w g mask).Adj ⟨hub, Nat.lt_succ_of_le hh⟩ ⟨r2, Nat.lt_succ_of_le hr2⟩
        rw [extendGraph_adj hg]; exact adjExt_mono hin eh2
      · change (extendGraph w g mask).Adj ⟨hub, Nat.lt_succ_of_le hh⟩ ⟨r3, Nat.lt_succ_of_le hr3⟩
        rw [extendGraph_adj hg]; exact adjExt_mono hin eh3
      · change (extendGraph w g mask).Adj ⟨hub, Nat.lt_succ_of_le hh⟩ ⟨r4, Nat.lt_succ_of_le hr4⟩
        rw [extendGraph_adj hg]; exact adjExt_mono hin eh4
    · intro i
      fin_cases i
      · change (extendGraph w g mask).Adj ⟨r0, Nat.lt_succ_of_le hr0⟩ ⟨r1, Nat.lt_succ_of_le hr1⟩
        rw [extendGraph_adj hg]; exact adjExt_mono hin e01
      · change (extendGraph w g mask).Adj ⟨r1, Nat.lt_succ_of_le hr1⟩ ⟨r2, Nat.lt_succ_of_le hr2⟩
        rw [extendGraph_adj hg]; exact adjExt_mono hin e12
      · change (extendGraph w g mask).Adj ⟨r2, Nat.lt_succ_of_le hr2⟩ ⟨r3, Nat.lt_succ_of_le hr3⟩
        rw [extendGraph_adj hg]; exact adjExt_mono hin e23
      · change (extendGraph w g mask).Adj ⟨r3, Nat.lt_succ_of_le hr3⟩ ⟨r4, Nat.lt_succ_of_le hr4⟩
        rw [extendGraph_adj hg]; exact adjExt_mono hin e34
      · change (extendGraph w g mask).Adj ⟨r4, Nat.lt_succ_of_le hr4⟩ ⟨r0, Nat.lt_succ_of_le hr0⟩
        rw [extendGraph_adj hg]; exact adjExt_mono hin e40
  | iso target p =>
    intro inMask outMask outCnt hdisj hin hout _ hsum hcheck
    simp only [checkAugCert, Bool.and_eq_true, Nat.beq_eq, Nat.blt_eq] at hcheck
    rcases hcheck with ⟨⟨hfull, htlt⟩, hiso⟩
    have hall : ∀ u : Fin w, (hasBit inMask u.val || hasBit outMask u.val) = true :=
      all_decided_of_sum_eq hw (fun u : Fin w => hasBit inMask u.val || hasBit outMask u.val)
        (hsum.symm.trans hfull)
    have hbit_eq : ∀ u < w, hasBit mask u = hasBit inMask u := by
      intro u hu
      have hd := hall ⟨u, hu⟩
      simp only [Bool.or_eq_true] at hd
      rcases hd with hi | ho
      · rw [hi, hin u hu hi]
      · have hinf : hasBit inMask u = false :=
          Bool.eq_false_iff.mpr fun hi => hdisj u hu ⟨hi, ho⟩
        rw [hinf, hout u hu ho]
    have hg_eq : extendGraph w g mask = extendGraph w g inMask := by
      ext u v
      rw [extendGraph_adj hg mask u v, extendGraph_adj hg inMask u v]
      have hadj_eq : adjExt g w mask u.val v.val = adjExt g w inMask u.val v.val := by
        unfold adjExt
        by_cases h1 : u.val < w
        · have hb1 : Nat.blt u.val w = true := Nat.blt_eq.mpr h1
          simp only [hb1, ↓reduceIte]
          by_cases h2 : v.val < w
          · have hb2 : Nat.blt v.val w = true := Nat.blt_eq.mpr h2
            simp [hb2]
          · have hb2 : Nat.blt v.val w = false := Bool.eq_false_iff.mpr (fun hk => h2 (Nat.blt_eq.mp hk))
            simp [hb2, hbit_eq u.val h1]
        · have hb1 : Nat.blt u.val w = false := Bool.eq_false_iff.mpr (fun hk => h1 (Nat.blt_eq.mp hk))
          simp only [hb1, Bool.false_eq_true, ↓reduceIte]
          by_cases h2 : v.val < w
          · have hb2 : Nat.blt v.val w = true := Nat.blt_eq.mpr h2
            simp [hb2, hbit_eq v.val h2]
          · have hb2 : Nat.blt v.val w = false := Bool.eq_false_iff.mpr (fun hk => h2 (Nat.blt_eq.mp hk))
            simp [hb2]
      rw [hadj_eq]
    refine ⟨target, htlt, ⟨?_⟩⟩
    rw [hg_eq]
    exact checkExtIso_iso hg (hrepsCurr target htlt) hiso
  | force v next ih =>
    intro inMask outMask outCnt hdisj hin hout houtCnt hsum hcheck
    simp only [checkAugCert, Bool.and_eq_true, Nat.blt_eq, Bool.not_eq_true'] at hcheck
    rcases hcheck with ⟨⟨⟨⟨hv, hinv⟩, houtv⟩, hdeg_lt⟩, hnext⟩
    have hmaskv : hasBit mask v = true := by
      by_contra hne
      have hf : hasBit mask v = false := Bool.eq_false_iff.mpr hne
      have h1 := hmd ⟨v, Nat.lt_succ_of_lt hv⟩
      rw [vdeg_extendGraph_old hg mask ⟨v, hv⟩] at h1
      dsimp only at h1
      rw [hf] at h1
      simp only [Bool.false_eq_true, ↓reduceIte, add_zero] at h1
      omega
    refine ih (inMask + pow2 v) outMask outCnt ?_ ?_ hout houtCnt ?_ hnext
    · intro u hu ⟨hi, ho⟩
      by_cases huv : u = v
      · subst huv; rw [houtv] at ho; exact Bool.false_ne_true ho
      · rw [hasBit_add_pow2_ne (by omega) (by omega) huv hinv] at hi
        exact hdisj u hu ⟨hi, ho⟩
    · intro u hu hi
      by_cases huv : u = v
      · subst huv; exact hmaskv
      · rw [hasBit_add_pow2_ne (by omega) (by omega) huv hinv] at hi
        exact hin u hu hi
    · let vf : Fin w := ⟨v, hv⟩
      have h1 := Finset.add_sum_erase Finset.univ
        (fun u : Fin w => if (hasBit (inMask + pow2 v) u.val || hasBit outMask u.val) = true
          then pow2 u.val else 0) (Finset.mem_univ vf)
      have h2 := Finset.add_sum_erase Finset.univ
        (fun u : Fin w => if (hasBit inMask u.val || hasBit outMask u.val) = true
          then pow2 u.val else 0) (Finset.mem_univ vf)
      have hrest :
          (∑ u ∈ Finset.univ.erase vf,
            if (hasBit (inMask + pow2 v) u.val || hasBit outMask u.val) = true then pow2 u.val else 0) =
          ∑ u ∈ Finset.univ.erase vf,
            if (hasBit inMask u.val || hasBit outMask u.val) = true then pow2 u.val else 0 := by
        refine Finset.sum_congr rfl fun u hu => ?_
        have huv : u.val ≠ v := fun heq => (Finset.mem_erase.mp hu).1 (Fin.ext heq)
        rw [hasBit_add_pow2_ne (by omega) (by omega) huv hinv]
      have hv_new : (if (hasBit (inMask + pow2 v) vf.val || hasBit outMask vf.val) = true
          then pow2 vf.val else 0) = pow2 v := by
        simp [vf, hasBit_add_pow2_self hinv]
      have hv_old : (if (hasBit inMask vf.val || hasBit outMask vf.val) = true
          then pow2 vf.val else 0) = 0 := by
        simp [vf, hinv, houtv]
      rw [hv_new, hrest] at h1
      rw [hv_old, zero_add] at h2
      omega
  | split v yes no ihYes ihNo =>
    intro inMask outMask outCnt hdisj hin hout houtCnt hsum hcheck
    simp only [checkAugCert, Bool.and_eq_true, Nat.blt_eq, Bool.not_eq_true'] at hcheck
    rcases hcheck with ⟨⟨⟨⟨hv, hinv⟩, houtv⟩, hyes⟩, hno⟩
    let vf : Fin w := ⟨v, hv⟩
    cases hmaskv : hasBit mask v with
    | true =>
      refine ihYes (inMask + pow2 v) outMask outCnt ?_ ?_ hout houtCnt ?_ hyes
      · intro u hu ⟨hi, ho⟩
        by_cases huv : u = v
        · subst huv; rw [houtv] at ho; exact Bool.false_ne_true ho
        · rw [hasBit_add_pow2_ne (by omega) (by omega) huv hinv] at hi
          exact hdisj u hu ⟨hi, ho⟩
      · intro u hu hi
        by_cases huv : u = v
        · subst huv; exact hmaskv
        · rw [hasBit_add_pow2_ne (by omega) (by omega) huv hinv] at hi
          exact hin u hu hi
      · have h1 := Finset.add_sum_erase Finset.univ
          (fun u : Fin w => if (hasBit (inMask + pow2 v) u.val || hasBit outMask u.val) = true
            then pow2 u.val else 0) (Finset.mem_univ vf)
        have h2 := Finset.add_sum_erase Finset.univ
          (fun u : Fin w => if (hasBit inMask u.val || hasBit outMask u.val) = true
            then pow2 u.val else 0) (Finset.mem_univ vf)
        have hrest :
            (∑ u ∈ Finset.univ.erase vf,
              if (hasBit (inMask + pow2 v) u.val || hasBit outMask u.val) = true then pow2 u.val else 0) =
            ∑ u ∈ Finset.univ.erase vf,
              if (hasBit inMask u.val || hasBit outMask u.val) = true then pow2 u.val else 0 := by
          refine Finset.sum_congr rfl fun u hu => ?_
          have huv : u.val ≠ v := fun heq => (Finset.mem_erase.mp hu).1 (Fin.ext heq)
          rw [hasBit_add_pow2_ne (by omega) (by omega) huv hinv]
        have hv_new : (if (hasBit (inMask + pow2 v) vf.val || hasBit outMask vf.val) = true
            then pow2 vf.val else 0) = pow2 v := by
          simp [vf, hasBit_add_pow2_self hinv]
        have hv_old : (if (hasBit inMask vf.val || hasBit outMask vf.val) = true
            then pow2 vf.val else 0) = 0 := by
          simp [vf, hinv, houtv]
        rw [hv_new, hrest] at h1
        rw [hv_old, zero_add] at h2
        omega
    | false =>
      refine ihNo inMask (outMask + pow2 v) (outCnt + 1) ?_ hin ?_ ?_ ?_ hno
      · intro u hu ⟨hi, ho⟩
        by_cases huv : u = v
        · subst huv; rw [hinv] at hi; exact Bool.false_ne_true hi
        · rw [hasBit_add_pow2_ne (by omega) (by omega) huv houtv] at ho
          exact hdisj u hu ⟨hi, ho⟩
      · intro u hu ho
        by_cases huv : u = v
        · subst huv; exact hmaskv
        · rw [hasBit_add_pow2_ne (by omega) (by omega) huv houtv] at ho
          exact hout u hu ho
      · have hnot : vf ∉ Finset.univ.filter (fun u : Fin w => hasBit outMask u.val = true) := by
          simp [vf, houtv]
        have hset :
            (Finset.univ.filter fun u : Fin w => hasBit (outMask + pow2 v) u.val = true) =
            insert vf (Finset.univ.filter fun u : Fin w => hasBit outMask u.val = true) := by
          ext u
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
          by_cases huv : u = vf
          · rw [huv]; simp [vf, hasBit_add_pow2_self houtv]
          · have hne : u.val ≠ v := fun h => huv (Fin.ext h)
            simp [huv, hasBit_add_pow2_ne (by omega) (by omega) hne houtv]
        rw [hset, Finset.card_insert_of_notMem hnot, houtCnt]
      · have h1 := Finset.add_sum_erase Finset.univ
          (fun u : Fin w => if (hasBit inMask u.val || hasBit (outMask + pow2 v) u.val) = true
            then pow2 u.val else 0) (Finset.mem_univ vf)
        have h2 := Finset.add_sum_erase Finset.univ
          (fun u : Fin w => if (hasBit inMask u.val || hasBit outMask u.val) = true
            then pow2 u.val else 0) (Finset.mem_univ vf)
        have hrest :
            (∑ u ∈ Finset.univ.erase vf,
              if (hasBit inMask u.val || hasBit (outMask + pow2 v) u.val) = true then pow2 u.val else 0) =
            ∑ u ∈ Finset.univ.erase vf,
              if (hasBit inMask u.val || hasBit outMask u.val) = true then pow2 u.val else 0 := by
          refine Finset.sum_congr rfl fun u hu => ?_
          have huv : u.val ≠ v := fun heq => (Finset.mem_erase.mp hu).1 (Fin.ext heq)
          rw [hasBit_add_pow2_ne (by omega) (by omega) huv houtv]
        have hv_new : (if (hasBit inMask vf.val || hasBit (outMask + pow2 v) vf.val) = true
            then pow2 vf.val else 0) = pow2 v := by
          simp [vf, hasBit_add_pow2_self houtv]
        have hv_old : (if (hasBit inMask vf.val || hasBit outMask vf.val) = true
            then pow2 vf.val else 0) = 0 := by
          simp [vf, hinv, houtv]
        rw [hv_new, hrest] at h1
        rw [hv_old, zero_add] at h2
        omega

private theorem maskIndep_sound {n : Nat} {g : Rows9} (hg : isValidRows n g = true)
    {mask : Nat} (hm : maskIndep n g mask = true) :
    IsIndepSet (graphOfRows n g) (Finset.univ.filter fun v : Fin n => hasBit mask v.val = true) := by
  intro u hu v hv hadj
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu hv
  have hadj' := (graphOfRows_adj hg u v).mp hadj
  rcases Nat.lt_trichotomy u.val v.val with hlt | heq | hgt
  · have h1 := allLt_eq_true hm v.val v.isLt
    simp only [Bool.or_eq_true, Bool.not_eq_true'] at h1
    rcases h1 with hvf | hall
    · rw [hvf] at hv; exact Bool.false_ne_true hv
    · have h2 := allLt_eq_true hall u.val hlt
      simp only [Bool.or_eq_true, Bool.not_eq_true'] at h2
      rcases h2 with huf | hadjf
      · rw [huf] at hu; exact Bool.false_ne_true hu
      · rw [isValidRows_symm hg u.val u.isLt v.val v.isLt] at hadj'
        rw [hadjf] at hadj'; exact Bool.false_ne_true hadj'
  · have hveq : u = v := Fin.ext heq
    subst hveq
    exact (graphOfRows n g).loopless.irrefl u hadj
  · have h1 := allLt_eq_true hm u.val u.isLt
    simp only [Bool.or_eq_true, Bool.not_eq_true'] at h1
    rcases h1 with huf | hall
    · rw [huf] at hu; exact Bool.false_ne_true hu
    · have h2 := allLt_eq_true hall v.val hgt
      simp only [Bool.or_eq_true, Bool.not_eq_true'] at h2
      rcases h2 with hvf | hadjf
      · rw [hvf] at hv; exact Bool.false_ne_true hv
      · rw [hadjf] at hadj'; exact Bool.false_ne_true hadj'

private theorem allMasksIndep_mem {n : Nat} {g : Rows9} :
    ∀ {sets : List (Nat × Nat)}, allMasksIndep n g sets = true →
      ∀ p ∈ sets, maskIndep n g p.1 = true
  | [], _, _, hp => absurd hp List.not_mem_nil
  | (m, wt) :: rest, h, p, hp => by
    simp only [allMasksIndep, Bool.and_eq_true] at h
    rcases List.mem_cons.mp hp with rfl | hrest
    · exact h.1
    · exact allMasksIndep_mem h.2 p hrest

private theorem checkClassCert_sound {n : Nat} {g star : Rows9}
    (hg : isValidRows n g = true) (hstar : isValidRows n star = true)
    {pts : Fin n → ℝ × ℝ} (hUDG : IsUnitDistanceEmbedding (graphOfRows n g) pts)
    (hdeg : ∀ v : Fin n, 3 ≤ vdeg (graphOfRows n g) v)
    (hnoStar : ¬ ∃ qts : Fin n → ℝ × ℝ, IsUnitDistanceEmbedding (graphOfRows n star) qts)
    {cert : ClassCert} (hcheck : checkClassCert n g star cert = true) :
    ∃ fc : FractionalColoring (graphOfRows n g), fc.totalWeight = 7 / 2 := by
  cases cert with
  | degLt3 u =>
    simp only [checkClassCert, Bool.and_eq_true, Nat.blt_eq] at hcheck
    have h1 := hdeg ⟨u, hcheck.1⟩
    rw [← degRows_eq_vdeg hg ⟨u, hcheck.1⟩] at h1
    dsimp only at h1
    omega
  | col3 c =>
    simp only [checkClassCert] at hcheck
    have hlt : ∀ i : Fin n, permAt c i.val < 3 := fun i => by
      have h1 := allLt_eq_true hcheck i.val i.isLt
      simp only [Bool.and_eq_true, Nat.blt_eq] at h1
      exact h1.1
    let col : (graphOfRows n g).Coloring (Fin 3) :=
      SimpleGraph.Coloring.mk (fun i => ⟨permAt c i.val, hlt i⟩) (by
        intro u v hadj hceq
        have heq : permAt c u.val = permAt c v.val := congrArg Fin.val hceq
        have hadj' := (graphOfRows_adj hg u v).mp hadj
        rcases Nat.lt_trichotomy u.val v.val with h1 | h2 | h3
        · have hv := allLt_eq_true hcheck v.val v.isLt
          simp only [Bool.and_eq_true] at hv
          have hpair := allLt_eq_true hv.2 u.val h1
          simp only [Bool.or_eq_true, Bool.not_eq_true'] at hpair
          rcases hpair with hadjf | hneq
          · rw [isValidRows_symm hg u.val u.isLt v.val v.isLt] at hadj'
            rw [hadjf] at hadj'; exact Bool.false_ne_true hadj'
          · have ht := Nat.beq_eq.mpr heq.symm
            rw [hneq] at ht; exact Bool.false_ne_true ht
        · have huv : v = u := Fin.ext h2.symm
          rw [huv] at hadj
          exact (graphOfRows n g).loopless.irrefl u hadj
        · have hu := allLt_eq_true hcheck u.val u.isLt
          simp only [Bool.and_eq_true] at hu
          have hpair := allLt_eq_true hu.2 v.val h3
          simp only [Bool.or_eq_true, Bool.not_eq_true'] at hpair
          rcases hpair with hadjf | hneq
          · rw [hadjf] at hadj'; exact Bool.false_ne_true hadj'
          · have ht := Nat.beq_eq.mpr heq
            rw [hneq] at ht; exact Bool.false_ne_true ht)
    let fc0 := FractionalColoring.ofColoring col
    have hle : fc0.totalWeight ≤ 7 / 2 := by
      rw [FractionalColoring.ofColoring_totalWeight]; norm_num
    exact ⟨padFractionalColoring fc0 (7 / 2) hle, padFractionalColoring_totalWeight fc0 (7 / 2) hle⟩
  | cover den sets =>
    simp only [checkClassCert, Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq] at hcheck
    rcases hcheck with ⟨⟨⟨hden, hwt⟩, hindep⟩, hcov⟩
    have hden_pos : (0 : ℚ) < (den : ℚ) := by exact_mod_cast hden
    let fc0 : FractionalColoring (graphOfRows n g) := {
      numSets := sets.length
      sets := fun i => Finset.univ.filter fun v : Fin n => hasBit (sets.get i).1 v.val = true
      weight := fun i => ((sets.get i).2 : ℚ) / (den : ℚ)
      nonneg := fun i => by positivity
      indep := fun i => maskIndep_sound hg (allMasksIndep_mem hindep (sets.get i) (List.get_mem sets i))
      covers := fun v => by
        have hvn : den ≤ coverAt v.val sets := Nat.ble_eq.mp (allLt_eq_true hcov v.val v.isLt)
        have hsum_eq :
            (∑ i : Fin sets.length,
              if v ∈ Finset.univ.filter (fun u : Fin n => hasBit (sets.get i).1 u.val = true)
              then ((sets.get i).2 : ℚ) / (den : ℚ) else 0) =
            ((coverAt v.val sets : ℕ) : ℚ) / (den : ℚ) := by
          rw [sum_fin_get sets (fun p =>
            if v ∈ Finset.univ.filter (fun u : Fin n => hasBit p.1 u.val = true)
            then (p.2 : ℚ) / (den : ℚ) else 0)]
          clear hden hwt hindep hcov hvn
          induction sets with
          | nil => simp [coverAt]
          | cons hd tl ih =>
            rcases hd with ⟨m, wt⟩
            rw [List.map_cons, List.sum_cons, ih]
            simp only [coverAt, Finset.mem_filter, Finset.mem_univ, true_and, Nat.cast_add, add_div]
            by_cases hb : hasBit m v.val = true <;> simp [hb]
        rw [hsum_eq, le_div_iff₀ hden_pos, one_mul]
        exact_mod_cast hvn
    }
    have htot0 : fc0.totalWeight = ((sumWeights sets : ℕ) : ℚ) / (den : ℚ) := by
      change ∑ i : Fin sets.length, ((sets.get i).2 : ℚ) / (den : ℚ) = _
      rw [sum_fin_get sets (fun p : Nat × Nat => (p.2 : ℚ) / (den : ℚ))]
      clear hden hwt hindep hcov hden_pos fc0
      induction sets with
      | nil => simp [sumWeights]
      | cons hd tl ih =>
        rcases hd with ⟨m, wt⟩
        rw [List.map_cons, List.sum_cons, ih]
        simp only [sumWeights, Nat.cast_add, add_div]
    have hle : fc0.totalWeight ≤ 7 / 2 := by
      rw [htot0, div_le_iff₀ hden_pos]
      have hq : ((2 * sumWeights sets : ℕ) : ℚ) ≤ ((7 * den : ℕ) : ℚ) := by exact_mod_cast hwt
      push_cast at hq
      linarith
    exact ⟨padFractionalColoring fc0 (7 / 2) hle, padFractionalColoring_totalWeight fc0 (7 / 2) hle⟩
  | isoStar p =>
    exfalso
    let φ : graphOfRows n g ≃g graphOfRows n star := checkGraphIso_iso hg hstar hcheck
    refine hnoStar ⟨fun v => pts (φ.symm v), ?_, ?_⟩
    · exact hUDG.1.comp φ.symm.injective
    · intro u v hadj
      exact hUDG.2 (φ.symm.map_rel_iff.mpr hadj)

end CertSoundness

/-! ## 4. Chunk Combinators and General Augmentation Induction Step -/

section EnumInduction

private theorem checkValidChunk_sound {n base : Nat} {reps : RepTree Rows9} :
    ∀ {len : Nat}, checkValidChunk n reps base len = true →
      ∀ k < len, isValidRows n (reps.get (base + k)) = true
  | 0, _, _, hk => absurd hk (Nat.not_lt_zero _)
  | len + 1, h, k, hk => by
    simp only [checkValidChunk, Bool.and_eq_true] at h
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hk) with hlt | rfl
    · exact checkValidChunk_sound h.1 k hlt
    · exact h.2

private theorem checkAugChunk_sound {w md countCurr base : Nat}
    {repsPrev repsCurr : RepTree Rows9} {certs : RepTree AugCert} :
    ∀ {len : Nat}, checkAugChunk w md repsPrev repsCurr countCurr certs base len = true →
      ∀ k < len,
        checkAugCert w md (repsPrev.get (base + k)) repsCurr countCurr (certs.get k) 0 0 0 = true
  | 0, _, _, hk => absurd hk (Nat.not_lt_zero _)
  | len + 1, h, k, hk => by
    simp only [checkAugChunk, Bool.and_eq_true] at h
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hk) with hlt | rfl
    · exact checkAugChunk_sound h.1 k hlt
    · exact h.2

private theorem checkClassChunk_sound {n base : Nat} {reps : RepTree Rows9} {star : Rows9}
    {certs : RepTree ClassCert} :
    ∀ {len : Nat}, checkClassChunk n reps star certs base len = true →
      ∀ k < len, checkClassCert n (reps.get (base + k)) star (certs.get k) = true
  | 0, _, _, hk => absurd hk (Nat.not_lt_zero _)
  | len + 1, h, k, hk => by
    simp only [checkClassChunk, Bool.and_eq_true] at h
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hk) with hlt | rfl
    · exact checkClassChunk_sound h.1 k hlt
    · exact h.2

private theorem range_join {P : Nat → Prop} {a b c : Nat}
    (h1 : ∀ i, a ≤ i → i < b → P i) (h2 : ∀ i, b ≤ i → i < c → P i) :
    ∀ i, a ≤ i → i < c → P i :=
  fun i ha hc => if h : i < b then h1 i ha h else h2 i (by omega) hc

private theorem validChunk_range {n base len : Nat} {reps : RepTree Rows9}
    (h : checkValidChunk n reps base len = true) :
    ∀ idx, base ≤ idx → idx < base + len → isValidRows n (reps.get idx) = true := by
  intro idx hlo hhi
  have h1 := checkValidChunk_sound h (idx - base) (by omega)
  rwa [show base + (idx - base) = idx by omega] at h1

private theorem augChunk_range {w md countCurr base len : Nat}
    {repsPrev repsCurr : RepTree Rows9} {certs : RepTree AugCert}
    (h : checkAugChunk w md repsPrev repsCurr countCurr certs base len = true) :
    ∀ pidx, base ≤ pidx → pidx < base + len →
      ∃ c : AugCert, checkAugCert w md (repsPrev.get pidx) repsCurr countCurr c 0 0 0 = true := by
  intro pidx hlo hhi
  have h1 := checkAugChunk_sound h (pidx - base) (by omega)
  rw [show base + (pidx - base) = pidx by omega] at h1
  exact ⟨certs.get (pidx - base), h1⟩

private theorem classChunk_range {n base len : Nat} {reps : RepTree Rows9} {star : Rows9}
    {certs : RepTree ClassCert}
    (h : checkClassChunk n reps star certs base len = true) :
    ∀ idx, base ≤ idx → idx < base + len →
      ∃ c : ClassCert, checkClassCert n (reps.get idx) star c = true := by
  intro idx hlo hhi
  have h1 := checkClassChunk_sound h (idx - base) (by omega)
  rw [show base + (idx - base) = idx by omega] at h1
  exact ⟨certs.get (idx - base), h1⟩

private theorem enum_step {w mdPrev mdCurr countPrev countCurr : Nat} (hw : w ≤ 8)
    {repsPrev repsCurr : RepTree Rows9}
    (hvalidPrev : ∀ idx < countPrev, isValidRows w (repsPrev.get idx) = true)
    (hvalidCurr : ∀ idx < countCurr, isValidRows (w + 1) (repsCurr.get idx) = true)
    (hmdRel : ∀ d : Nat, mdCurr ≤ d + 1 → mdPrev ≤ d)
    (hprev : ∀ H : SimpleGraph (Fin w), K4Free H → K23Free H → W5Free H →
      (∀ u : Fin w, mdPrev ≤ vdeg H u) →
      ∃ pidx < countPrev, Nonempty (H ≃g graphOfRows w (repsPrev.get pidx)))
    (hcerts : ∀ pidx < countPrev,
      ∃ c : AugCert, checkAugCert w mdCurr (repsPrev.get pidx) repsCurr countCurr c 0 0 0 = true) :
    ∀ G : SimpleGraph (Fin (w + 1)), K4Free G → K23Free G → W5Free G →
      (∀ v : Fin (w + 1), mdCurr ≤ vdeg G v) →
      ∃ tidx < countCurr, Nonempty (G ≃g graphOfRows (w + 1) (repsCurr.get tidx)) := by
  intro G hK4 hK23 hW5 hmd
  -- 1. Move a maximum-degree vertex `v*` to vertex `w` via `finSwap`.
  obtain ⟨vstar, hvstar⟩ := finExistsMax (fun v : Fin (w + 1) => vdeg G v)
  let wf : Fin (w + 1) := ⟨w, Nat.lt_succ_self w⟩
  let eSwap : Fin (w + 1) ≃ Fin (w + 1) := finSwap vstar wf
  let G₁ : SimpleGraph (Fin (w + 1)) := SimpleGraph.comap eSwap.symm G
  let φ₁ : G ≃g G₁ := {
    toEquiv := eSwap
    map_rel_iff' := by
      intro a b
      change G.Adj (eSwap.symm (eSwap a)) (eSwap.symm (eSwap b)) ↔ G.Adj a b
      simp
  }
  have hK4₁ : K4Free G₁ := k4Free_of_iso φ₁ hK4
  have hK23₁ : K23Free G₁ := k23Free_of_iso φ₁ hK23
  have hW5₁ : W5Free G₁ := w5Free_of_iso φ₁ hW5
  have hmd₁ : ∀ v : Fin (w + 1), mdCurr ≤ vdeg G₁ v := fun v => by
    have h1 := vdeg_iso φ₁ (φ₁.symm v)
    rw [φ₁.apply_symm_apply] at h1
    rw [h1]
    exact hmd (φ₁.symm v)
  have hmax₁ : ∀ u : Fin (w + 1), vdeg G₁ u ≤ vdeg G₁ wf := fun u => by
    have hsw : φ₁ vstar = wf := by
      simp [φ₁, eSwap, finSwap]
    have h1 := vdeg_iso φ₁ (φ₁.symm u)
    rw [φ₁.apply_symm_apply] at h1
    have h2 := vdeg_iso φ₁ vstar
    rw [hsw] at h2
    rw [h1, h2]
    exact hvstar (φ₁.symm u)
  -- 2. Delete vertex `wf`, obtaining `H` on `Fin w` with `δ(H) ≥ mdPrev`.
  let emb : Fin w → Fin (w + 1) := fun u => ⟨u.val, Nat.lt_succ_of_lt u.isLt⟩
  have hemb_inj : Function.Injective emb := fun a b h =>
    Fin.ext (congrArg (fun x : Fin (w + 1) => x.val) h)
  let H : SimpleGraph (Fin w) := SimpleGraph.comap emb G₁
  have hH_deg : ∀ u : Fin w, mdPrev ≤ vdeg H u := fun u => by
    apply hmdRel
    have hle : vdeg G₁ (emb u) ≤ vdeg H u + 1 := by
      let : DecidableRel G₁.Adj := Classical.decRel G₁.Adj
      let : DecidableRel H.Adj := Classical.decRel H.Adj
      let N := Finset.univ.filter fun v : Fin (w + 1) => G₁.Adj (emb u) v
      let NH := Finset.univ.filter fun v : Fin w => H.Adj u v
      have hsub : N ⊆ insert wf (NH.image emb) := by
        intro v hv
        simp only [N, Finset.mem_filter, Finset.mem_univ, true_and] at hv
        by_cases hlt : v.val < w
        · refine Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨⟨v.val, hlt⟩, ?_, Fin.ext rfl⟩)
          simp only [NH, Finset.mem_filter, Finset.mem_univ, true_and]
          exact hv
        · have heq : v = wf := Fin.ext (by dsimp [wf]; omega)
          rw [heq]
          exact Finset.mem_insert_self wf _
      have h1 : N.card ≤ (insert wf (NH.image emb)).card := Finset.card_le_card hsub
      have h2 : (insert wf (NH.image emb)).card ≤ (NH.image emb).card + 1 := by
        by_cases hmem : wf ∈ NH.image emb
        · rw [Finset.insert_eq_of_mem hmem]; omega
        · rw [Finset.card_insert_of_notMem hmem]
      have h3 : (NH.image emb).card = NH.card := Finset.card_image_of_injective _ hemb_inj
      unfold vdeg
      change N.card ≤ NH.card + 1
      omega
    exact le_trans (hmd₁ (emb u)) hle
  -- 3. Apply induction hypothesis to `H`.
  obtain ⟨pidx, hpidx, ⟨ψ⟩⟩ := hprev H (k4Free_comap emb hK4₁) (k23Free_comap hemb_inj hK23₁)
    (w5Free_comap hemb_inj hW5₁) hH_deg
  let gPrev := repsPrev.get pidx
  have hgPrev : isValidRows w gPrev = true := hvalidPrev pidx hpidx
  -- 4. Lift `ψ : H ≃g graphOfRows w gPrev` to `Φ : G₁ ≃g extendGraph w gPrev mask`.
  let : DecidableRel G₁.Adj := Classical.decRel G₁.Adj
  let S : Finset (Fin w) := Finset.univ.filter fun u : Fin w => G₁.Adj (emb (ψ.symm u)) wf
  let mask : Nat := ∑ u ∈ S, pow2 u.val
  have hmask_bit : ∀ u : Fin w, hasBit mask u.val = true ↔ G₁.Adj (emb (ψ.symm u)) wf := by
    intro u
    rw [hasBit_sum_pow2 hw S u]
    simp [S]
  let toF : Fin (w + 1) → Fin (w + 1) := fun v =>
    if h : v.val < w then emb (ψ ⟨v.val, h⟩) else wf
  let invF : Fin (w + 1) → Fin (w + 1) := fun v =>
    if h : v.val < w then emb (ψ.symm ⟨v.val, h⟩) else wf
  let Φ : G₁ ≃g extendGraph w gPrev mask := {
    toFun := toF
    invFun := invF
    left_inv := fun v => by
      dsimp only [toF, invF]
      by_cases h : v.val < w
      · rw [dite_eq_left h]
        have hlt : (emb (ψ ⟨v.val, h⟩)).val < w := (ψ ⟨v.val, h⟩).isLt
        rw [dite_eq_left hlt]
        have hmk : (⟨(emb (ψ ⟨v.val, h⟩)).val, hlt⟩ : Fin w) = ψ ⟨v.val, h⟩ := Fin.ext rfl
        rw [hmk, ψ.symm_apply_apply]
      · rw [dite_eq_right h]
        have hlt : ¬ wf.val < w := Nat.lt_irrefl w
        rw [dite_eq_right hlt]
        exact Fin.ext (by dsimp [wf]; omega)
    right_inv := fun v => by
      dsimp only [toF, invF]
      by_cases h : v.val < w
      · rw [dite_eq_left h]
        have hlt : (emb (ψ.symm ⟨v.val, h⟩)).val < w := (ψ.symm ⟨v.val, h⟩).isLt
        rw [dite_eq_left hlt]
        have hmk : (⟨(emb (ψ.symm ⟨v.val, h⟩)).val, hlt⟩ : Fin w) = ψ.symm ⟨v.val, h⟩ := Fin.ext rfl
        rw [hmk, ψ.apply_symm_apply]
      · rw [dite_eq_right h]
        have hlt : ¬ wf.val < w := Nat.lt_irrefl w
        rw [dite_eq_right hlt]
        exact Fin.ext (by dsimp [wf]; omega)
    map_rel_iff' := by
      intro u v
      change (extendGraph w gPrev mask).Adj (toF u) (toF v) ↔ G₁.Adj u v
      rw [extendGraph_adj hgPrev mask (toF u) (toF v)]
      dsimp only [toF]
      by_cases hu : u.val < w <;> by_cases hv : v.val < w
      · rw [dite_eq_left hu, dite_eq_left hv]
        dsimp only [emb]
        rw [adjExt_old_old (ψ ⟨u.val, hu⟩).isLt (ψ ⟨v.val, hv⟩).isLt]
        rw [← graphOfRows_adj hgPrev, ψ.map_rel_iff]
        have hu_eq : emb ⟨u.val, hu⟩ = u := Fin.ext rfl
        have hv_eq : emb ⟨v.val, hv⟩ = v := Fin.ext rfl
        change G₁.Adj (emb ⟨u.val, hu⟩) (emb ⟨v.val, hv⟩) ↔ G₁.Adj u v
        rw [hu_eq, hv_eq]
      · rw [dite_eq_left hu, dite_eq_right hv]
        dsimp only [emb, wf]
        rw [adjExt_old_new (ψ ⟨u.val, hu⟩).isLt, hmask_bit]
        have hv_eq : v = wf := Fin.ext (by dsimp [wf]; omega)
        have hu_eq : emb (ψ.symm (ψ ⟨u.val, hu⟩)) = u := by
          rw [ψ.symm_apply_apply]
        rw [hu_eq, hv_eq]
      · rw [dite_eq_right hu, dite_eq_left hv]
        dsimp only [emb, wf]
        rw [adjExt_new_old (ψ ⟨v.val, hv⟩).isLt, hmask_bit]
        have hu_eq : u = wf := Fin.ext (by dsimp [wf]; omega)
        have hv_eq : emb (ψ.symm (ψ ⟨v.val, hv⟩)) = v := by
          rw [ψ.symm_apply_apply]
        rw [hv_eq, hu_eq]
        exact ⟨fun h => h.symm, fun h => h.symm⟩
      · rw [dite_eq_right hu, dite_eq_right hv]
        dsimp only [wf]
        rw [adjExt_irrefl hgPrev mask w (Nat.lt_succ_self w)]
        have hu_eq : u = wf := Fin.ext (by dsimp [wf]; omega)
        have hv_eq : v = wf := Fin.ext (by dsimp [wf]; omega)
        rw [hu_eq, hv_eq]
        exact ⟨fun h => absurd h Bool.false_ne_true, fun h => absurd h (G₁.loopless.irrefl wf)⟩
  }
  -- 5. Apply verified `AugCert` for `pidx`.
  obtain ⟨cert, hcert⟩ := hcerts pidx hpidx
  have hΦ_wf : Φ wf = wf := by
    change toF wf = wf
    dsimp only [toF]
    rw [dite_eq_right (Nat.lt_irrefl w)]
  have hmd_ext : ∀ v : Fin (w + 1), mdCurr ≤ vdeg (extendGraph w gPrev mask) v := fun v => by
    have h1 := vdeg_iso Φ (Φ.symm v)
    rw [Φ.apply_symm_apply] at h1
    rw [h1]
    exact hmd₁ (Φ.symm v)
  have hmax_ext : ∀ u : Fin (w + 1),
      vdeg (extendGraph w gPrev mask) u ≤ vdeg (extendGraph w gPrev mask) wf := fun u => by
    have h1 := vdeg_iso Φ (Φ.symm u)
    rw [Φ.apply_symm_apply] at h1
    have h2 := vdeg_iso Φ wf
    rw [hΦ_wf] at h2
    rw [h1, h2]
    exact hmax₁ (Φ.symm u)
  obtain ⟨tidx, htidx, ⟨χ⟩⟩ := checkAugCert_sound hw hgPrev hvalidCurr
    (k4Free_of_iso Φ hK4₁) (k23Free_of_iso Φ hK23₁) (w5Free_of_iso Φ hW5₁)
    hmd_ext hmax_ext cert 0 0 0
    (fun u _ ⟨hi, _⟩ => by rw [hasBit_zero] at hi; exact Bool.false_ne_true hi)
    (fun u _ hi => by rw [hasBit_zero] at hi; exact absurd hi Bool.false_ne_true)
    (fun u _ ho => by rw [hasBit_zero] at ho; exact absurd ho Bool.false_ne_true)
    (by
      have hempty : (Finset.univ.filter fun u : Fin w => hasBit 0 u.val = true) = ∅ := by
        ext u; simp [hasBit_zero]
      rw [hempty]; rfl)
    (by simp [hasBit_zero])
    hcert
  exact ⟨tidx, htidx, ⟨isoTrans (isoTrans φ₁ Φ) χ⟩⟩

end EnumInduction

/-! ## 5. Combined Chunk Verification Theorems -/

private theorem reps1_all_valid : ∀ idx < 1, isValidRows 1 (reps1.get idx) = true :=
  fun idx h => (validChunk_range reps1_valid_0) idx (Nat.zero_le idx) h

private theorem reps2_all_valid : ∀ idx < 2, isValidRows 2 (reps2.get idx) = true :=
  fun idx h => (validChunk_range reps2_valid_0) idx (Nat.zero_le idx) h

private theorem reps3_all_valid : ∀ idx < 4, isValidRows 3 (reps3.get idx) = true :=
  fun idx h => (validChunk_range reps3_valid_0) idx (Nat.zero_le idx) h

private theorem reps4_all_valid : ∀ idx < 10, isValidRows 4 (reps4.get idx) = true :=
  fun idx h => (validChunk_range reps4_valid_0) idx (Nat.zero_le idx) h

private theorem reps5_all_valid : ∀ idx < 25, isValidRows 5 (reps5.get idx) = true :=
  fun idx h => (validChunk_range reps5_valid_0) idx (Nat.zero_le idx) h

private theorem reps6_all_valid : ∀ idx < 86, isValidRows 6 (reps6.get idx) = true :=
  fun idx h => (range_join (validChunk_range reps6_valid_0) (validChunk_range reps6_valid_1)) idx (Nat.zero_le idx) h

private theorem reps7_all_valid : ∀ idx < 262, isValidRows 7 (reps7.get idx) = true :=
  fun idx h => (range_join (range_join (validChunk_range reps7_valid_0) (range_join (validChunk_range reps7_valid_1) (validChunk_range reps7_valid_2))) (range_join (validChunk_range reps7_valid_3) (range_join (validChunk_range reps7_valid_4) (validChunk_range reps7_valid_5)))) idx (Nat.zero_le idx) h

private theorem reps8_all_valid : ∀ idx < 602, isValidRows 8 (reps8.get idx) = true :=
  fun idx h => (range_join (range_join (range_join (validChunk_range reps8_valid_0) (range_join (validChunk_range reps8_valid_1) (validChunk_range reps8_valid_2))) (range_join (validChunk_range reps8_valid_3) (range_join (validChunk_range reps8_valid_4) (validChunk_range reps8_valid_5)))) (range_join (range_join (validChunk_range reps8_valid_6) (range_join (validChunk_range reps8_valid_7) (validChunk_range reps8_valid_8))) (range_join (range_join (validChunk_range reps8_valid_9) (validChunk_range reps8_valid_10)) (range_join (validChunk_range reps8_valid_11) (validChunk_range reps8_valid_12))))) idx (Nat.zero_le idx) h

private theorem reps9_all_valid : ∀ idx < 331, isValidRows 9 (reps9.get idx) = true :=
  fun idx h => (range_join (range_join (validChunk_range reps9_valid_0) (range_join (validChunk_range reps9_valid_1) (validChunk_range reps9_valid_2))) (range_join (range_join (validChunk_range reps9_valid_3) (validChunk_range reps9_valid_4)) (range_join (validChunk_range reps9_valid_5) (validChunk_range reps9_valid_6)))) idx (Nat.zero_le idx) h

private theorem certs_n2_all : ∀ pidx < 1,
    ∃ c : AugCert, checkAugCert 1 0 (reps1.get pidx) reps2 2 c 0 0 0 = true :=
  fun pidx h => (augChunk_range E1CertSmall.check_n2_0) pidx (Nat.zero_le pidx) h

private theorem certs_n3_all : ∀ pidx < 2,
    ∃ c : AugCert, checkAugCert 2 0 (reps2.get pidx) reps3 4 c 0 0 0 = true :=
  fun pidx h => (augChunk_range E1CertSmall.check_n3_0) pidx (Nat.zero_le pidx) h

private theorem certs_n4_all : ∀ pidx < 4,
    ∃ c : AugCert, checkAugCert 3 0 (reps3.get pidx) reps4 10 c 0 0 0 = true :=
  fun pidx h => (augChunk_range E1CertSmall.check_n4_0) pidx (Nat.zero_le pidx) h

private theorem certs_n5_all : ∀ pidx < 10,
    ∃ c : AugCert, checkAugCert 4 0 (reps4.get pidx) reps5 25 c 0 0 0 = true :=
  fun pidx h => (augChunk_range E1CertSmall.check_n5_0) pidx (Nat.zero_le pidx) h

private theorem certs_n6_all : ∀ pidx < 25,
    ∃ c : AugCert, checkAugCert 5 0 (reps5.get pidx) reps6 86 c 0 0 0 = true :=
  fun pidx h => (range_join (augChunk_range E1CertSmall.check_n6_0) (range_join (augChunk_range E1CertSmall.check_n6_1) (augChunk_range E1CertSmall.check_n6_2))) pidx (Nat.zero_le pidx) h

private theorem certs_n7_all : ∀ pidx < 86,
    ∃ c : AugCert, checkAugCert 6 1 (reps6.get pidx) reps7 262 c 0 0 0 = true :=
  fun pidx h => (range_join (range_join (range_join (augChunk_range E1CertN7.check_0) (range_join (augChunk_range E1CertN7.check_1) (augChunk_range E1CertN7.check_2))) (range_join (augChunk_range E1CertN7.check_3) (range_join (augChunk_range E1CertN7.check_4) (augChunk_range E1CertN7.check_5)))) (range_join (range_join (augChunk_range E1CertN7.check_6) (range_join (augChunk_range E1CertN7.check_7) (augChunk_range E1CertN7.check_8))) (range_join (range_join (augChunk_range E1CertN7.check_9) (augChunk_range E1CertN7.check_10)) (range_join (augChunk_range E1CertN7.check_11) (augChunk_range E1CertN7.check_12))))) pidx (Nat.zero_le pidx) h

private theorem certs_E1CertN8A_range : ∀ pidx, 0 ≤ pidx → pidx < 88 →
    ∃ c : AugCert, checkAugCert 7 2 (reps7.get pidx) reps8 602 c 0 0 0 = true :=
  (range_join (range_join (range_join (augChunk_range E1CertN8A.check_0) (range_join (augChunk_range E1CertN8A.check_1) (augChunk_range E1CertN8A.check_2))) (range_join (range_join (augChunk_range E1CertN8A.check_3) (augChunk_range E1CertN8A.check_4)) (range_join (augChunk_range E1CertN8A.check_5) (augChunk_range E1CertN8A.check_6)))) (range_join (range_join (range_join (augChunk_range E1CertN8A.check_7) (augChunk_range E1CertN8A.check_8)) (range_join (augChunk_range E1CertN8A.check_9) (augChunk_range E1CertN8A.check_10))) (range_join (range_join (augChunk_range E1CertN8A.check_11) (augChunk_range E1CertN8A.check_12)) (range_join (augChunk_range E1CertN8A.check_13) (augChunk_range E1CertN8A.check_14)))))

private theorem certs_E1CertN8B_range : ∀ pidx, 88 ≤ pidx → pidx < 175 →
    ∃ c : AugCert, checkAugCert 7 2 (reps7.get pidx) reps8 602 c 0 0 0 = true :=
  (range_join (range_join (range_join (augChunk_range E1CertN8B.check_0) (range_join (augChunk_range E1CertN8B.check_1) (augChunk_range E1CertN8B.check_2))) (range_join (range_join (augChunk_range E1CertN8B.check_3) (augChunk_range E1CertN8B.check_4)) (range_join (augChunk_range E1CertN8B.check_5) (augChunk_range E1CertN8B.check_6)))) (range_join (range_join (augChunk_range E1CertN8B.check_7) (range_join (augChunk_range E1CertN8B.check_8) (augChunk_range E1CertN8B.check_9))) (range_join (range_join (augChunk_range E1CertN8B.check_10) (augChunk_range E1CertN8B.check_11)) (range_join (augChunk_range E1CertN8B.check_12) (augChunk_range E1CertN8B.check_13)))))

private theorem certs_E1CertN8C_range : ∀ pidx, 175 ≤ pidx → pidx < 262 →
    ∃ c : AugCert, checkAugCert 7 2 (reps7.get pidx) reps8 602 c 0 0 0 = true :=
  (range_join (range_join (range_join (augChunk_range E1CertN8C.check_0) (augChunk_range E1CertN8C.check_1)) (range_join (augChunk_range E1CertN8C.check_2) (augChunk_range E1CertN8C.check_3))) (range_join (range_join (augChunk_range E1CertN8C.check_4) (augChunk_range E1CertN8C.check_5)) (range_join (augChunk_range E1CertN8C.check_6) (augChunk_range E1CertN8C.check_7))))

private theorem certs_n8_all : ∀ pidx < 262,
    ∃ c : AugCert, checkAugCert 7 2 (reps7.get pidx) reps8 602 c 0 0 0 = true :=
  fun pidx h => (range_join certs_E1CertN8A_range (range_join certs_E1CertN8B_range certs_E1CertN8C_range)) pidx (Nat.zero_le pidx) h

private theorem certs_E1CertN9A_range : ∀ pidx, 0 ≤ pidx → pidx < 150 →
    ∃ c : AugCert, checkAugCert 8 3 (reps8.get pidx) reps9 331 c 0 0 0 = true :=
  (range_join (range_join (range_join (augChunk_range E1CertN9A.check_0) (range_join (augChunk_range E1CertN9A.check_1) (augChunk_range E1CertN9A.check_2))) (range_join (range_join (augChunk_range E1CertN9A.check_3) (augChunk_range E1CertN9A.check_4)) (range_join (augChunk_range E1CertN9A.check_5) (augChunk_range E1CertN9A.check_6)))) (range_join (range_join (range_join (augChunk_range E1CertN9A.check_7) (augChunk_range E1CertN9A.check_8)) (range_join (augChunk_range E1CertN9A.check_9) (augChunk_range E1CertN9A.check_10))) (range_join (range_join (augChunk_range E1CertN9A.check_11) (augChunk_range E1CertN9A.check_12)) (range_join (augChunk_range E1CertN9A.check_13) (augChunk_range E1CertN9A.check_14)))))

private theorem certs_E1CertN9B_range : ∀ pidx, 150 ≤ pidx → pidx < 300 →
    ∃ c : AugCert, checkAugCert 8 3 (reps8.get pidx) reps9 331 c 0 0 0 = true :=
  (range_join (range_join (range_join (augChunk_range E1CertN9B.check_0) (range_join (augChunk_range E1CertN9B.check_1) (augChunk_range E1CertN9B.check_2))) (range_join (augChunk_range E1CertN9B.check_3) (range_join (augChunk_range E1CertN9B.check_4) (augChunk_range E1CertN9B.check_5)))) (range_join (range_join (augChunk_range E1CertN9B.check_6) (range_join (augChunk_range E1CertN9B.check_7) (augChunk_range E1CertN9B.check_8))) (range_join (range_join (augChunk_range E1CertN9B.check_9) (augChunk_range E1CertN9B.check_10)) (range_join (augChunk_range E1CertN9B.check_11) (augChunk_range E1CertN9B.check_12)))))

private theorem certs_E1CertN9C_range : ∀ pidx, 300 ≤ pidx → pidx < 450 →
    ∃ c : AugCert, checkAugCert 8 3 (reps8.get pidx) reps9 331 c 0 0 0 = true :=
  (range_join (range_join (range_join (augChunk_range E1CertN9C.check_0) (augChunk_range E1CertN9C.check_1)) (range_join (augChunk_range E1CertN9C.check_2) (augChunk_range E1CertN9C.check_3))) (range_join (range_join (augChunk_range E1CertN9C.check_4) (augChunk_range E1CertN9C.check_5)) (range_join (augChunk_range E1CertN9C.check_6) (augChunk_range E1CertN9C.check_7))))

private theorem certs_E1CertN9D_range : ∀ pidx, 450 ≤ pidx → pidx < 602 →
    ∃ c : AugCert, checkAugCert 8 3 (reps8.get pidx) reps9 331 c 0 0 0 = true :=
  (range_join (range_join (range_join (augChunk_range E1CertN9D.check_0) (augChunk_range E1CertN9D.check_1)) (range_join (augChunk_range E1CertN9D.check_2) (augChunk_range E1CertN9D.check_3))) (range_join (range_join (augChunk_range E1CertN9D.check_4) (augChunk_range E1CertN9D.check_5)) (range_join (augChunk_range E1CertN9D.check_6) (augChunk_range E1CertN9D.check_7))))

private theorem certs_n9_all : ∀ pidx < 602,
    ∃ c : AugCert, checkAugCert 8 3 (reps8.get pidx) reps9 331 c 0 0 0 = true :=
  fun pidx h => (range_join (range_join certs_E1CertN9A_range certs_E1CertN9B_range) (range_join certs_E1CertN9C_range certs_E1CertN9D_range)) pidx (Nat.zero_le pidx) h

private theorem class_n8_all : ∀ idx < 602,
    ∃ c : ClassCert, checkClassCert 8 (reps8.get idx) g8StarRows c = true :=
  fun idx h => (range_join (range_join (range_join (classChunk_range E1CertClass.check_class8_0) (range_join (classChunk_range E1CertClass.check_class8_1) (classChunk_range E1CertClass.check_class8_2))) (range_join (classChunk_range E1CertClass.check_class8_3) (range_join (classChunk_range E1CertClass.check_class8_4) (classChunk_range E1CertClass.check_class8_5)))) (range_join (range_join (classChunk_range E1CertClass.check_class8_6) (range_join (classChunk_range E1CertClass.check_class8_7) (classChunk_range E1CertClass.check_class8_8))) (range_join (range_join (classChunk_range E1CertClass.check_class8_9) (classChunk_range E1CertClass.check_class8_10)) (range_join (classChunk_range E1CertClass.check_class8_11) (classChunk_range E1CertClass.check_class8_12))))) idx (Nat.zero_le idx) h

private theorem class_n9_all : ∀ idx < 331,
    ∃ c : ClassCert, checkClassCert 9 (reps9.get idx) g9StarRows c = true :=
  fun idx h => (range_join (range_join (range_join (classChunk_range E1CertClass.check_class9_0) (range_join (classChunk_range E1CertClass.check_class9_1) (classChunk_range E1CertClass.check_class9_2))) (range_join (range_join (classChunk_range E1CertClass.check_class9_3) (classChunk_range E1CertClass.check_class9_4)) (range_join (classChunk_range E1CertClass.check_class9_5) (classChunk_range E1CertClass.check_class9_6)))) (range_join (range_join (classChunk_range E1CertClass.check_class9_7) (range_join (classChunk_range E1CertClass.check_class9_8) (classChunk_range E1CertClass.check_class9_9))) (range_join (range_join (classChunk_range E1CertClass.check_class9_10) (classChunk_range E1CertClass.check_class9_11)) (range_join (classChunk_range E1CertClass.check_class9_12) (classChunk_range E1CertClass.check_class9_13))))) idx (Nat.zero_le idx) h


/-! ## 6. Complete Enumeration Theorems `n = 1..9` and Main Compared Theorems (`C72`–`C73`) -/

section E1Main

private theorem enum_n1 :
    ∀ G : SimpleGraph (Fin 1), K4Free G → K23Free G → W5Free G →
      (∀ v : Fin 1, 0 ≤ vdeg G v) →
      ∃ idx < 1, Nonempty (G ≃g graphOfRows 1 (reps1.get idx)) := by
  intro G _ _ _ _
  refine ⟨0, Nat.zero_lt_one, ⟨{
    toEquiv := Equiv.refl (Fin 1)
    map_rel_iff' := by
      intro a b
      rw [Subsingleton.elim b a]
      exact ⟨fun h => absurd h ((graphOfRows 1 (reps1.get 0)).loopless.irrefl a),
             fun h => absurd h (G.loopless.irrefl a)⟩
  }⟩⟩

private theorem enum_n2 :
    ∀ G : SimpleGraph (Fin 2), K4Free G → K23Free G → W5Free G →
      (∀ v : Fin 2, 0 ≤ vdeg G v) →
      ∃ idx < 2, Nonempty (G ≃g graphOfRows 2 (reps2.get idx)) :=
  enum_step (by omega) reps1_all_valid reps2_all_valid (fun _ _ => Nat.zero_le _) enum_n1 certs_n2_all

private theorem enum_n3 :
    ∀ G : SimpleGraph (Fin 3), K4Free G → K23Free G → W5Free G →
      (∀ v : Fin 3, 0 ≤ vdeg G v) →
      ∃ idx < 4, Nonempty (G ≃g graphOfRows 3 (reps3.get idx)) :=
  enum_step (by omega) reps2_all_valid reps3_all_valid (fun _ _ => Nat.zero_le _) enum_n2 certs_n3_all

private theorem enum_n4 :
    ∀ G : SimpleGraph (Fin 4), K4Free G → K23Free G → W5Free G →
      (∀ v : Fin 4, 0 ≤ vdeg G v) →
      ∃ idx < 10, Nonempty (G ≃g graphOfRows 4 (reps4.get idx)) :=
  enum_step (by omega) reps3_all_valid reps4_all_valid (fun _ _ => Nat.zero_le _) enum_n3 certs_n4_all

private theorem enum_n5 :
    ∀ G : SimpleGraph (Fin 5), K4Free G → K23Free G → W5Free G →
      (∀ v : Fin 5, 0 ≤ vdeg G v) →
      ∃ idx < 25, Nonempty (G ≃g graphOfRows 5 (reps5.get idx)) :=
  enum_step (by omega) reps4_all_valid reps5_all_valid (fun _ _ => Nat.zero_le _) enum_n4 certs_n5_all

private theorem enum_n6 :
    ∀ G : SimpleGraph (Fin 6), K4Free G → K23Free G → W5Free G →
      (∀ v : Fin 6, 0 ≤ vdeg G v) →
      ∃ idx < 86, Nonempty (G ≃g graphOfRows 6 (reps6.get idx)) :=
  enum_step (by omega) reps5_all_valid reps6_all_valid (fun _ _ => Nat.zero_le _) enum_n5 certs_n6_all

private theorem enum_n7 :
    ∀ G : SimpleGraph (Fin 7), K4Free G → K23Free G → W5Free G →
      (∀ v : Fin 7, 1 ≤ vdeg G v) →
      ∃ idx < 262, Nonempty (G ≃g graphOfRows 7 (reps7.get idx)) :=
  enum_step (by omega) reps6_all_valid reps7_all_valid (fun _ _ => Nat.zero_le _) enum_n6 certs_n7_all

private theorem enum_n8 :
    ∀ G : SimpleGraph (Fin 8), K4Free G → K23Free G → W5Free G →
      (∀ v : Fin 8, 2 ≤ vdeg G v) →
      ∃ idx < 602, Nonempty (G ≃g graphOfRows 8 (reps8.get idx)) :=
  enum_step (by omega) reps7_all_valid reps8_all_valid (fun d hd => by omega) enum_n7 certs_n8_all

private theorem enum_n9 :
    ∀ G : SimpleGraph (Fin 9), K4Free G → K23Free G → W5Free G →
      (∀ v : Fin 9, 3 ≤ vdeg G v) →
      ∃ idx < 331, Nonempty (G ≃g graphOfRows 9 (reps9.get idx)) :=
  enum_step (by omega) reps8_all_valid reps9_all_valid (fun d hd => by omega) enum_n8 certs_n9_all

private theorem g8StarRows_eq : graphOfRows 8 g8StarRows = G8Star := by
  ext u v
  rw [graphOfRows_adj g8StarRows_valid]
  change adjBit g8StarRows u.val v.val = true ↔ edgeListAdjBool g8StarEdges u.val v.val = true
  have h : ∀ a b : Fin 8, adjBit g8StarRows a.val b.val = edgeListAdjBool g8StarEdges a.val b.val := by
    decide
  rw [h u v]

private theorem g9StarRows_eq : graphOfRows 9 g9StarRows = G9Star := by
  ext u v
  rw [graphOfRows_adj g9StarRows_valid]
  change adjBit g9StarRows u.val v.val = true ↔ edgeListAdjBool g9StarEdges u.val v.val = true
  have h : ∀ a b : Fin 9, adjBit g9StarRows a.val b.val = edgeListAdjBool g9StarEdges a.val b.val := by
    decide
  rw [h u v]

private theorem planar_udg_chi_f_le_seven_halves_of_eight {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [hdec : DecidableRel G.Adj] {pts : V → ℝ × ℝ}
    (hUDG : IsUnitDistanceEmbedding G pts) (hcard : Fintype.card V = 8) :
    ∃ fc : FractionalColoring G, fc.totalWeight = 7 / 2 := by
  by_cases hlow : ∃ v₀ : V, G.degree v₀ ≤ 2
  · obtain ⟨v₀, hv₀⟩ := hlow
    let G' := G.induce {v : V | v ≠ v₀}
    let : DecidablePred (· ∈ ({v : V | v ≠ v₀} : Set V)) :=
      fun v => inferInstanceAs (Decidable (v ≠ v₀))
    let : DecidableRel G'.Adj := fun a b => hdec a.val b.val
    have hcard7 : Fintype.card ↥({v : V | v ≠ v₀} : Set V) = 7 := by
      have h1 : Fintype.card ↥({v : V | v ≠ v₀} : Set V) = Fintype.card {v : V // v ≠ v₀} :=
        Fintype.card_congr (Equiv.refl _)
      rw [h1, Fintype.card_subtype_compl, hcard]; simp
    have hUDG' : IsUnitDistanceEmbedding G' (fun u => pts u.val) :=
      ⟨fun a b h => Subtype.ext (hUDG.1 h), fun _ _ hadj => hUDG.2 hadj⟩
    obtain ⟨fc7, hfc7⟩ := planar_udg_chi_f_le_seven_halves_of_seven hUDG' hcard7
    obtain ⟨fc8, hfc8⟩ := degree_two_deletion_invariance G v₀ hv₀ fc7
    refine ⟨fc8, ?_⟩
    rw [hfc8, hfc7]
    norm_num
  · push Not at hlow
    let e : Fin 8 ≃ V := (Fintype.equivFinOfCardEq hcard).symm
    let G₈ : SimpleGraph (Fin 8) := SimpleGraph.comap e G
    let pts₈ : Fin 8 → ℝ × ℝ := fun i => pts (e i)
    have hUDG₈ : IsUnitDistanceEmbedding G₈ pts₈ :=
      ⟨hUDG.1.comp e.injective, fun _ _ hadj => hUDG.2 hadj⟩
    have hdeg3 : ∀ i : Fin 8, 3 ≤ vdeg G₈ i := fun i => by
      have hgt2 : 2 < G.degree (e i) := hlow (e i)
      have hcard_eq : vdeg G₈ i = G.degree (e i) := by
        rw [← SimpleGraph.card_neighborFinset_eq_degree]
        unfold vdeg
        refine Finset.card_bij (fun j _ => e j) ?_ ?_ ?_
        · intro j hj
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
          exact (SimpleGraph.mem_neighborFinset G (e i) (e j)).mpr hj
        · intro j₁ _ j₂ _ heq; exact e.injective heq
        · intro w hw
          refine ⟨e.symm w, ?_, e.apply_symm_apply w⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          change G.Adj (e i) (e (e.symm w))
          rw [e.apply_symm_apply]
          exact (SimpleGraph.mem_neighborFinset G (e i) w).mp hw
      omega
    obtain ⟨idx, hidx, ⟨φ⟩⟩ := enum_n8 G₈ (udg_k4_free hUDG₈) (udg_k23_free hUDG₈)
      (udg_w5_free hUDG₈) (fun i => le_trans (by decide : 2 ≤ 3) (hdeg3 i))
    obtain ⟨cert, hcert⟩ := class_n8_all idx hidx
    have hUDG_rep : IsUnitDistanceEmbedding (graphOfRows 8 (reps8.get idx)) (fun v => pts₈ (φ.symm v)) :=
      ⟨hUDG₈.1.comp φ.symm.injective, fun _ _ hadj => hUDG₈.2 (φ.symm.map_rel_iff.mpr hadj)⟩
    have hdeg_rep : ∀ v : Fin 8, 3 ≤ vdeg (graphOfRows 8 (reps8.get idx)) v := fun v => by
      have h1 := vdeg_iso φ (φ.symm v)
      rw [φ.apply_symm_apply] at h1
      rw [h1]
      exact hdeg3 (φ.symm v)
    have hno8 : ¬ ∃ qts : Fin 8 → ℝ × ℝ, IsUnitDistanceEmbedding (graphOfRows 8 g8StarRows) qts := by
      rw [g8StarRows_eq]; exact not_udg_G8Star
    obtain ⟨fc_rep, hfc_rep⟩ := checkClassCert_sound (reps8_all_valid idx hidx) g8StarRows_valid
      hUDG_rep hdeg_rep hno8 hcert
    let hom : G →g graphOfRows 8 (reps8.get idx) := {
      toFun := fun v => φ (e.symm v)
      map_rel' := by
        intro u v hadj
        apply φ.map_rel_iff.mpr
        change G.Adj (e (e.symm u)) (e (e.symm v))
        simpa using hadj
    }
    exact ⟨fc_rep.ofGraphHom hom, by rw [FractionalColoring.ofGraphHom_totalWeight, hfc_rep]⟩

private theorem planar_udg_chi_f_le_seven_halves_of_nine {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [hdec : DecidableRel G.Adj] {pts : V → ℝ × ℝ}
    (hUDG : IsUnitDistanceEmbedding G pts) (hcard : Fintype.card V = 9) :
    ∃ fc : FractionalColoring G, fc.totalWeight = 7 / 2 := by
  by_cases hlow : ∃ v₀ : V, G.degree v₀ ≤ 2
  · obtain ⟨v₀, hv₀⟩ := hlow
    let G' := G.induce {v : V | v ≠ v₀}
    let : DecidablePred (· ∈ ({v : V | v ≠ v₀} : Set V)) :=
      fun v => inferInstanceAs (Decidable (v ≠ v₀))
    let : DecidableRel G'.Adj := fun a b => hdec a.val b.val
    have hcard8 : Fintype.card ↥({v : V | v ≠ v₀} : Set V) = 8 := by
      have h1 : Fintype.card ↥({v : V | v ≠ v₀} : Set V) = Fintype.card {v : V // v ≠ v₀} :=
        Fintype.card_congr (Equiv.refl _)
      rw [h1, Fintype.card_subtype_compl, hcard]; simp
    have hUDG' : IsUnitDistanceEmbedding G' (fun u => pts u.val) :=
      ⟨fun a b h => Subtype.ext (hUDG.1 h), fun _ _ hadj => hUDG.2 hadj⟩
    obtain ⟨fc8, hfc8⟩ := planar_udg_chi_f_le_seven_halves_of_eight hUDG' hcard8
    obtain ⟨fc9, hfc9⟩ := degree_two_deletion_invariance G v₀ hv₀ fc8
    refine ⟨fc9, ?_⟩
    rw [hfc9, hfc8]
    norm_num
  · push Not at hlow
    let e : Fin 9 ≃ V := (Fintype.equivFinOfCardEq hcard).symm
    let G₉ : SimpleGraph (Fin 9) := SimpleGraph.comap e G
    let pts₉ : Fin 9 → ℝ × ℝ := fun i => pts (e i)
    have hUDG₉ : IsUnitDistanceEmbedding G₉ pts₉ :=
      ⟨hUDG.1.comp e.injective, fun _ _ hadj => hUDG.2 hadj⟩
    have hdeg3 : ∀ i : Fin 9, 3 ≤ vdeg G₉ i := fun i => by
      have hgt2 : 2 < G.degree (e i) := hlow (e i)
      have hcard_eq : vdeg G₉ i = G.degree (e i) := by
        rw [← SimpleGraph.card_neighborFinset_eq_degree]
        unfold vdeg
        refine Finset.card_bij (fun j _ => e j) ?_ ?_ ?_
        · intro j hj
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
          exact (SimpleGraph.mem_neighborFinset G (e i) (e j)).mpr hj
        · intro j₁ _ j₂ _ heq; exact e.injective heq
        · intro w hw
          refine ⟨e.symm w, ?_, e.apply_symm_apply w⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          change G.Adj (e i) (e (e.symm w))
          rw [e.apply_symm_apply]
          exact (SimpleGraph.mem_neighborFinset G (e i) w).mp hw
      omega
    obtain ⟨idx, hidx, ⟨φ⟩⟩ := enum_n9 G₉ (udg_k4_free hUDG₉) (udg_k23_free hUDG₉)
      (udg_w5_free hUDG₉) hdeg3
    obtain ⟨cert, hcert⟩ := class_n9_all idx hidx
    have hUDG_rep : IsUnitDistanceEmbedding (graphOfRows 9 (reps9.get idx)) (fun v => pts₉ (φ.symm v)) :=
      ⟨hUDG₉.1.comp φ.symm.injective, fun _ _ hadj => hUDG₉.2 (φ.symm.map_rel_iff.mpr hadj)⟩
    have hdeg_rep : ∀ v : Fin 9, 3 ≤ vdeg (graphOfRows 9 (reps9.get idx)) v := fun v => by
      have h1 := vdeg_iso φ (φ.symm v)
      rw [φ.apply_symm_apply] at h1
      rw [h1]
      exact hdeg3 (φ.symm v)
    have hno9 : ¬ ∃ qts : Fin 9 → ℝ × ℝ, IsUnitDistanceEmbedding (graphOfRows 9 g9StarRows) qts := by
      rw [g9StarRows_eq]; exact not_udg_G9Star
    obtain ⟨fc_rep, hfc_rep⟩ := checkClassCert_sound (reps9_all_valid idx hidx) g9StarRows_valid
      hUDG_rep hdeg_rep hno9 hcert
    let hom : G →g graphOfRows 9 (reps9.get idx) := {
      toFun := fun v => φ (e.symm v)
      map_rel' := by
        intro u v hadj
        apply φ.map_rel_iff.mpr
        change G.Adj (e (e.symm u)) (e (e.symm v))
        simpa using hadj
    }
    exact ⟨fc_rep.ofGraphHom hom, by rw [FractionalColoring.ofGraphHom_totalWeight, hfc_rep]⟩

/-- **Exact Independence Number of the Golomb Graph `G₁₀` (`α(G₁₀) = 4`):**
Every independent set of `GolombG10Spec` has cardinality at most `4` (proved via the 4-clique
partition `{0, 1, 2}`, `{3, 4}`, `{5, 6}`, `{7, 8, 9}`), and `{2, 4, 6, 7}` attains `4`. -/
theorem golomb10_indepNum_eq_4 :
    (∀ I : Finset (Fin 10), IsIndepSet GolombG10Spec I → I.card ≤ 4) ∧
    (∃ I : Finset (Fin 10), IsIndepSet GolombG10Spec I ∧ I.card = 4) := by
  rw [GolombG10Spec_eq]
  refine ⟨?_, ⟨{2, 4, 6, 7}, golomb_indep_four, by decide⟩⟩
  intro I hI
  let c1 : Finset (Fin 10) := {0, 1, 2}
  let c2 : Finset (Fin 10) := {3, 4}
  let c3 : Finset (Fin 10) := {5, 6}
  let c4 : Finset (Fin 10) := {7, 8, 9}
  have hclique : ∀ C : Finset (Fin 10),
      (∀ u ∈ C, ∀ v ∈ C, u ≠ v → GolombG10.Adj u v) → (I ∩ C).card ≤ 1 := by
    intro C hC
    refine Finset.card_le_one.mpr fun u hu v hv => ?_
    by_contra hne
    exact hI (Finset.mem_inter.mp hu).1 (Finset.mem_inter.mp hv).1
      (hC u (Finset.mem_inter.mp hu).2 v (Finset.mem_inter.mp hv).2 hne)
  have h1 : (I ∩ c1).card ≤ 1 := hclique c1 (by dsimp only [c1]; decide)
  have h2 : (I ∩ c2).card ≤ 1 := hclique c2 (by dsimp only [c2]; decide)
  have h3 : (I ∩ c3).card ≤ 1 := hclique c3 (by dsimp only [c3]; decide)
  have h4 : (I ∩ c4).card ≤ 1 := hclique c4 (by dsimp only [c4]; decide)
  have hsub : I ⊆ ((I ∩ c1) ∪ (I ∩ c2)) ∪ ((I ∩ c3) ∪ (I ∩ c4)) := by
    intro v hv
    have hcov : v ∈ c1 ∨ v ∈ c2 ∨ v ∈ c3 ∨ v ∈ c4 := by
      dsimp only [c1, c2, c3, c4]
      fin_cases v <;> decide
    rcases hcov with h | h | h | h
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hv, h⟩))
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hv, h⟩))
    · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hv, h⟩))
    · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hv, h⟩))
  have hle1 : I.card ≤ (((I ∩ c1) ∪ (I ∩ c2)) ∪ ((I ∩ c3) ∪ (I ∩ c4))).card :=
    Finset.card_le_card hsub
  have hle2 : (((I ∩ c1) ∪ (I ∩ c2)) ∪ ((I ∩ c3) ∪ (I ∩ c4))).card ≤
      ((I ∩ c1) ∪ (I ∩ c2)).card + ((I ∩ c3) ∪ (I ∩ c4)).card :=
    Finset.card_union_le _ _
  have hle3 : ((I ∩ c1) ∪ (I ∩ c2)).card ≤ (I ∩ c1).card + (I ∩ c2).card :=
    Finset.card_union_le _ _
  have hle4 : ((I ∩ c3) ∪ (I ∩ c4)).card ≤ (I ∩ c3).card + (I ∩ c4).card :=
    Finset.card_union_le _ _
  omega

/-- **Complete Small-Order Planar UDG Upper Bound (`n ≤ 9`, closing `E1`):**
Every finite planar unit-distance graph `G` in `ℝ × ℝ` on `Fintype.card V ≤ 9` vertices admits a
rational `FractionalColoring G` of total weight `7 / 2`. Together with `C41` and the elementary
addition of isolated points outside Lean, this gives `Φ(8) = Φ(9) = 7 / 2` and `n* ≥ 10`. -/
theorem planar_udg_chi_f_le_seven_halves_of_le_nine {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {pts : V → ℝ × ℝ}
    (hUDG : IsUnitDistanceEmbedding G pts) (hcard : Fintype.card V ≤ 9) :
    ∃ fc : FractionalColoring G, fc.totalWeight = 7 / 2 := by
  by_cases h6 : Fintype.card V ≤ 6
  · obtain ⟨fc3, hfc3⟩ := planar_udg_chi_f_le_three_of_le_six hUDG h6
    have hle : fc3.totalWeight ≤ 7 / 2 := by rw [hfc3]; norm_num
    exact ⟨padFractionalColoring fc3 (7 / 2) hle, padFractionalColoring_totalWeight fc3 (7 / 2) hle⟩
  · by_cases h7 : Fintype.card V = 7
    · exact planar_udg_chi_f_le_seven_halves_of_seven hUDG h7
    · by_cases h8 : Fintype.card V = 8
      · exact planar_udg_chi_f_le_seven_halves_of_eight hUDG h8
      · have h9 : Fintype.card V = 9 := by omega
        exact planar_udg_chi_f_le_seven_halves_of_nine hUDG h9

end E1Main

end HadwigerNelson
