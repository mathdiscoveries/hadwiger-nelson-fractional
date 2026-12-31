/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import HadwigerNelson.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.Finite.Basic

public import Mathlib.Tactic.Linarith

/-!
# Finite-Field Unit-Distance Planes `UD(𝔽_p²)` for `p ∈ {3, 11, 23, 31}` and Weil Threshold

Pure-kernel Lean 4 (`0 sorry`, `0 native_decide`, standard axioms only) theorems extending
`FiniteFieldUD19` across all small primes `p ≡ 3 (mod 4)`:

1. **`UD(𝔽₃²)` (`9` vertices, `4`-regular):** Exact `χ_f(UD(𝔽₃²)) = 3`.
2. **`UD(𝔽₁₁²)` (`121` vertices, `12`-regular):** Pure-integer `SO₂(𝔽₁₁)` Cauchy–Schwarz
   shell proof `α(UD(𝔽₁₁²)) ≤ 34`, `χ_f(UD(𝔽₁₁²)) ≥ 121 / 34 > 7 / 2`, plus explicit
   28-vertex independent set witness certifying `α ≥ 28`.
3. **`UD(𝔽₂₃²)` (`529` vertices, `24`-regular):** Pure-integer `SO₂(𝔽₂₃)` Cauchy–Schwarz
   shell proof `α(UD(𝔽₂₃²)) ≤ 131`, `χ_f(UD(𝔽₂₃²)) ≥ 529 / 131 > 4`.
4. **`UD(𝔽₃₁²)` (`961` vertices, `32`-regular):** Pure-integer `SO₂(𝔽₃₁)` Cauchy–Schwarz
   shell proof `α(UD(𝔽₃₁²)) ≤ 240`, `χ_f(UD(𝔽₃₁²)) ≥ 961 / 240 > 4`.
5. **Weil–Hoffman threshold (`p ≥ 34`, hence all primes `p ≡ 3 (mod 4)` with `p ≥ 43`):**
   `1 + (p + 1) / (2 √p) > 4` unconditionally over `ℝ`.

Generated and checked by AI systems.
-/

@[expose] public section

namespace HadwigerNelson

open Finset

/-! ## Unit-Distance Graph `UD(𝔽₃²)` (`9` vertices, `4`-regular, exact `χ_f = 3`) -/

section FiniteFieldUD3

local instance instFactPrime3_FFP : Fact (Nat.Prime 3) := ⟨by decide⟩

/-- Squared Euclidean norm `x^2 + y^2` in `𝔽₃²`. -/
def norm3 (u : ZMod 3 × ZMod 3) : ZMod 3 := u.1 ^ 2 + u.2 ^ 2

theorem norm3_neg (u : ZMod 3 × ZMod 3) : norm3 (-u) = norm3 u := by simp [norm3]

/-- The 9-vertex unit-distance graph `UD(𝔽₃²)` on `ZMod 3 × ZMod 3`. -/
def UD3 : SimpleGraph (ZMod 3 × ZMod 3) where
  Adj u v := norm3 (u - v) = 1
  symm := ⟨fun u v h => by
    have : v - u = -(u - v) := by abel
    rw [this, norm3_neg]; exact h⟩
  loopless := ⟨fun u h => by
    simp only [sub_self, norm3, Prod.fst_zero, Prod.snd_zero] at h
    exact absurd h (by decide)⟩

instance instDecidableRelUD3 : DecidableRel UD3.Adj :=
  fun u v => inferInstanceAs (Decidable (norm3 (u - v) = 1))

def ud3TransAut (t : ZMod 3 × ZMod 3) : UD3 ≃g UD3 where
  toFun u := u + t
  invFun u := u - t
  left_inv u := by ext <;> simp
  right_inv u := by ext <;> simp
  map_rel_iff' := by
    intro u v
    change norm3 ((u + t) - (v + t)) = 1 ↔ norm3 (u - v) = 1
    have : (u + t) - (v + t) = u - v := by abel
    rw [this]

theorem ud3_vertex_transitive (u v : ZMod 3 × ZMod 3) : ∃ φ : UD3 ≃g UD3, φ u = v :=
  ⟨ud3TransAut (v - u), by change u + (v - u) = v; abel⟩

theorem ud3_regular (u : ZMod 3 × ZMod 3) : (UD3.neighborFinset u).card = 4 := by
  revert u; decide

theorem ud3_alpha_le_3 (I : Finset (ZMod 3 × ZMod 3)) (hI : IsIndepSet UD3 I) : I.card ≤ 3 := by
  -- Each horizontal row `{(0, y), (1, y), (2, y)}` is a triangle in `UD(𝔽₃²)`, so `|I ∩ row y| ≤ 1`.
  have hrow : ∀ y : ZMod 3, (I.filter fun p : ZMod 3 × ZMod 3 => p.2 = y).card ≤ 1 := by
    intro y
    refine Finset.card_le_one.mpr ?_
    intro a ha b hb
    rw [mem_filter] at ha hb
    by_contra hne
    have hadj : UD3.Adj a b := by
      change (a.1 - b.1) ^ 2 + (a.2 - b.2) ^ 2 = 1
      rw [ha.2, hb.2, sub_self]
      have hxne : a.1 ≠ b.1 := fun hx => hne (Prod.ext hx (ha.2.trans hb.2.symm))
      have hdiff : a.1 - b.1 ≠ 0 := sub_ne_zero.mpr hxne
      revert hdiff; generalize a.1 - b.1 = d; revert d; decide
    exact hI ha.1 hb.1 hadj
  have hpart : I.card = ∑ y : ZMod 3, (I.filter fun p : ZMod 3 × ZMod 3 => p.2 = y).card :=
    Finset.card_eq_sum_card_fiberwise (f := Prod.snd) (s := I) (t := Finset.univ) (fun _ _ => mem_univ _)
  rw [hpart]
  calc ∑ y : ZMod 3, (I.filter fun p : ZMod 3 × ZMod 3 => p.2 = y).card
      ≤ ∑ _y : ZMod 3, 1 := Finset.sum_le_sum fun y _ => hrow y
    _ = 3 := by decide

/-- Exact fractional chromatic number **`χ_f(UD(𝔽₃²)) = 3`**. -/
theorem ud3_chi_f_exact : HasFractionalChromaticNumber UD3 3 := by
  let col : UD3.Coloring (Fin 3) := SimpleGraph.Coloring.mk
    (fun p => ⟨(p.1 + p.2).val, ZMod.val_lt _⟩)
    (fun {u v} huv => by
      change norm3 (u - v) = 1 at huv
      revert huv; revert u v; decide)
  refine hasFractionalChromaticNumber_of_primal_dual
    (FractionalColoring.ofColoring col) ?_
    (FractionalClique.ofUniformAlpha 3 (by decide) ud3_alpha_le_3) ?_
  · rw [FractionalColoring.ofColoring_totalWeight]; norm_num
  · rw [FractionalClique.ofUniformAlpha_totalWeight]
    have hcard : Fintype.card (ZMod 3 × ZMod 3) = 9 := by simp [Fintype.card_prod, ZMod.card]
    rw [hcard]; norm_num

end FiniteFieldUD3

/-! ## Unit-Distance Graph `UD(𝔽_11²)` (`121` vertices, `12`-regular, `α ≤ 34`) -/

section FiniteFieldUD11

local instance instFactPrime11_FFP : Fact (Nat.Prime 11) := ⟨by decide⟩

/-- Squared Euclidean norm `x^2 + y^2` in `𝔽_11²`. -/
def norm11 (u : ZMod 11 × ZMod 11) : ZMod 11 :=
  u.1 ^ 2 + u.2 ^ 2

/-- Complex multiplication in `𝔽_11[i] ≅ 𝔽_11²`. -/
def cmul11 (u v : ZMod 11 × ZMod 11) : ZMod 11 × ZMod 11 :=
  (u.1 * v.1 - u.2 * v.2, u.1 * v.2 + u.2 * v.1)

theorem ud11_neg_one_not_sq (a : ZMod 11) : a ^ 2 ≠ -1 := by
  revert a; decide

theorem norm11_neg (u : ZMod 11 × ZMod 11) : norm11 (-u) = norm11 u := by
  simp [norm11]

theorem norm11_cmul (u v : ZMod 11 × ZMod 11) : norm11 (cmul11 u v) = norm11 u * norm11 v := by
  simp only [norm11, cmul11]; ring

theorem cmul11_add (u v w : ZMod 11 × ZMod 11) :
    cmul11 u (v + w) = cmul11 u v + cmul11 u w := by
  ext <;> simp only [cmul11, Prod.fst_add, Prod.snd_add] <;> ring

theorem cmul11_one (u : ZMod 11 × ZMod 11) : cmul11 u (1, 0) = u := by
  ext <;> simp [cmul11]

theorem norm11_eq_zero_iff (u : ZMod 11 × ZMod 11) : norm11 u = 0 ↔ u = 0 := by
  constructor
  · intro h
    rcases u with ⟨x, y⟩
    simp only [norm11] at h
    by_cases hy : y = 0
    · subst hy
      have hx2 : x ^ 2 = 0 := by simpa using h
      have hx : x = 0 := sq_eq_zero_iff.mp hx2
      simp [hx]
    · exfalso
      have hdiv : (x * y⁻¹) ^ 2 = -1 := by
        have hy2 : y ^ 2 ≠ 0 := pow_ne_zero 2 hy
        have h1 : x ^ 2 = -(y ^ 2) := eq_neg_of_add_eq_zero_left h
        calc (x * y⁻¹) ^ 2 = x ^ 2 * (y ^ 2)⁻¹ := by ring
          _ = -(y ^ 2) * (y ^ 2)⁻¹ := by rw [h1]
          _ = -(y ^ 2 * (y ^ 2)⁻¹) := by ring
          _ = -1 := by rw [mul_inv_cancel₀ hy2]
      exact ud11_neg_one_not_sq (x * y⁻¹) hdiv
  · rintro rfl; simp [norm11]

def cinv11 (u : ZMod 11 × ZMod 11) : ZMod 11 × ZMod 11 :=
  (u.1 * (norm11 u)⁻¹, -u.2 * (norm11 u)⁻¹)

theorem norm11_cinv11 (u : ZMod 11 × ZMod 11) (hu : norm11 u ≠ 0) :
    norm11 (cinv11 u) = (norm11 u)⁻¹ := by
  simp only [norm11, cinv11]
  have h1 : (u.1 ^ 2 + u.2 ^ 2) * (norm11 u)⁻¹ = 1 := mul_inv_cancel₀ hu
  calc (u.1 * (norm11 u)⁻¹) ^ 2 + (-u.2 * (norm11 u)⁻¹) ^ 2
      = ((u.1 ^ 2 + u.2 ^ 2) * (norm11 u)⁻¹) * (norm11 u)⁻¹ := by ring
    _ = (norm11 u)⁻¹ := by rw [h1, one_mul]

theorem cmul11_cinv11_left (u v : ZMod 11 × ZMod 11) (hu : norm11 u ≠ 0) :
    cmul11 (cinv11 u) (cmul11 u v) = v := by
  have h1 : (u.1 ^ 2 + u.2 ^ 2) * (norm11 u)⁻¹ = 1 := mul_inv_cancel₀ hu
  ext
  · simp only [cmul11, cinv11]
    calc u.1 * (norm11 u)⁻¹ * (u.1 * v.1 - u.2 * v.2) -
          -u.2 * (norm11 u)⁻¹ * (u.1 * v.2 + u.2 * v.1)
        = ((u.1 ^ 2 + u.2 ^ 2) * (norm11 u)⁻¹) * v.1 := by ring
      _ = v.1 := by rw [h1, one_mul]
  · simp only [cmul11, cinv11]
    calc u.1 * (norm11 u)⁻¹ * (u.1 * v.2 + u.2 * v.1) +
          -u.2 * (norm11 u)⁻¹ * (u.1 * v.1 - u.2 * v.2)
        = ((u.1 ^ 2 + u.2 ^ 2) * (norm11 u)⁻¹) * v.2 := by ring
      _ = v.2 := by rw [h1, one_mul]

theorem cmul11_cinv11_right (u v : ZMod 11 × ZMod 11) (hu : norm11 u ≠ 0) :
    cmul11 u (cmul11 (cinv11 u) v) = v := by
  have h1 : (u.1 ^ 2 + u.2 ^ 2) * (norm11 u)⁻¹ = 1 := mul_inv_cancel₀ hu
  ext
  · simp only [cmul11, cinv11]
    calc u.1 * (u.1 * (norm11 u)⁻¹ * v.1 - -u.2 * (norm11 u)⁻¹ * v.2) -
          u.2 * (u.1 * (norm11 u)⁻¹ * v.2 + -u.2 * (norm11 u)⁻¹ * v.1)
        = ((u.1 ^ 2 + u.2 ^ 2) * (norm11 u)⁻¹) * v.1 := by ring
      _ = v.1 := by rw [h1, one_mul]
  · simp only [cmul11, cinv11]
    calc u.1 * (u.1 * (norm11 u)⁻¹ * v.2 + -u.2 * (norm11 u)⁻¹ * v.1) +
          u.2 * (u.1 * (norm11 u)⁻¹ * v.1 - -u.2 * (norm11 u)⁻¹ * v.2)
        = ((u.1 ^ 2 + u.2 ^ 2) * (norm11 u)⁻¹) * v.2 := by ring
      _ = v.2 := by rw [h1, one_mul]

/-- The `121`-vertex unit-distance graph `UD(𝔽_11²)` on `ZMod 11 × ZMod 11`. -/
def UD11 : SimpleGraph (ZMod 11 × ZMod 11) where
  Adj u v := norm11 (u - v) = 1
  symm := ⟨fun u v h => by
    have : v - u = -(u - v) := by abel
    rw [this, norm11_neg]; exact h⟩
  loopless := ⟨fun u h => by
    simp only [sub_self, norm11, Prod.fst_zero, Prod.snd_zero] at h
    exact absurd h (by decide)⟩

instance instDecidableRelUD11 : DecidableRel UD11.Adj :=
  fun u v => inferInstanceAs (Decidable (norm11 (u - v) = 1))

def ud11TransAut (t : ZMod 11 × ZMod 11) : UD11 ≃g UD11 where
  toFun u := u + t
  invFun u := u - t
  left_inv u := by ext <;> simp
  right_inv u := by ext <;> simp
  map_rel_iff' := by
    intro u v
    change norm11 ((u + t) - (v + t)) = 1 ↔ norm11 (u - v) = 1
    have : (u + t) - (v + t) = u - v := by abel
    rw [this]

theorem ud11_vertex_transitive (u v : ZMod 11 × ZMod 11) :
    ∃ φ : UD11 ≃g UD11, φ u = v :=
  ⟨ud11TransAut (v - u), by change u + (v - u) = v; abel⟩

def normShellRep11 (r : ZMod 11) : ZMod 11 × ZMod 11 :=
  match r.val with
  | 1 => (0, 1)
  | 2 => (1, 1)
  | 3 => (0, 5)
  | 4 => (0, 2)
  | 5 => (0, 4)
  | 6 => (1, 4)
  | 7 => (2, 5)
  | 8 => (2, 2)
  | 9 => (0, 3)
  | 10 => (1, 3)
  | _ => (0, 0)

theorem norm11_normShellRep11 (r : ZMod 11) (hr : r ≠ 0) : norm11 (normShellRep11 r) = r := by
  revert hr; revert r; decide

theorem ud11_shell_card (r : ZMod 11) (hr : r ≠ 0) :
    (Finset.univ.filter fun u : ZMod 11 × ZMod 11 => norm11 u = r).card = 12 := by
  have hbij : ∀ s : ZMod 11, s ≠ 0 →
      (Finset.univ.filter fun u : ZMod 11 × ZMod 11 => norm11 u = s).card =
      (Finset.univ.filter fun u : ZMod 11 × ZMod 11 => norm11 u = 1).card := by
    intro s hs
    let q := normShellRep11 s
    have hq : norm11 q = s := norm11_normShellRep11 s hs
    have hq0 : norm11 q ≠ 0 := hq.symm ▸ hs
    refine Finset.card_bij (fun u _ => cmul11 (cinv11 q) u) ?_ ?_ ?_
    · intro u hu
      rw [mem_filter] at hu ⊢
      refine ⟨mem_univ _, ?_⟩
      rw [norm11_cmul, norm11_cinv11 q hq0, hq, hu.2, inv_mul_cancel₀ hs]
    · intro u₁ _ u₂ _ heq
      have := congrArg (cmul11 q) heq
      rwa [cmul11_cinv11_right q u₁ hq0, cmul11_cinv11_right q u₂ hq0] at this
    · intro u hu
      rw [mem_filter] at hu
      refine ⟨cmul11 q u, mem_filter.mpr ⟨mem_univ _, ?_⟩, cmul11_cinv11_left q u hq0⟩
      rw [norm11_cmul, hq, hu.2, mul_one]
  have hzero : (Finset.univ.filter fun u : ZMod 11 × ZMod 11 => norm11 u = 0).card = 1 := by
    have heq : (Finset.univ.filter fun u : ZMod 11 × ZMod 11 => norm11 u = 0) =
        {(0 : ZMod 11 × ZMod 11)} := by
      ext u; simp [norm11_eq_zero_iff]
    rw [heq, card_singleton]
  have hpart :
      ∑ s : ZMod 11, (Finset.univ.filter fun u : ZMod 11 × ZMod 11 => norm11 u = s).card =
        Fintype.card (ZMod 11 × ZMod 11) := by
    rw [← Finset.card_eq_sum_card_fiberwise (f := norm11) (s := Finset.univ) (t := Finset.univ)
      (fun _ _ => mem_univ _), Finset.card_univ]
  have hcard : Fintype.card (ZMod 11 × ZMod 11) = 121 := by
    simp [Fintype.card_prod, ZMod.card]
  rw [hcard, ← Finset.add_sum_erase _ _ (mem_univ (0 : ZMod 11)), hzero] at hpart
  have hsum_eq :
      ∑ s ∈ Finset.univ.erase (0 : ZMod 11),
        (Finset.univ.filter fun u : ZMod 11 × ZMod 11 => norm11 u = s).card =
      10 * (Finset.univ.filter fun u : ZMod 11 × ZMod 11 => norm11 u = 1).card := by
    rw [Finset.sum_congr rfl fun s hs => hbij s (mem_erase.mp hs).1, Finset.sum_const, smul_eq_mul]
    have hpm1 : (Finset.univ.erase (0 : ZMod 11)).card = 10 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card]
    rw [hpm1]
  rw [hsum_eq] at hpart
  have h1 : (Finset.univ.filter fun u : ZMod 11 × ZMod 11 => norm11 u = 1).card = 12 := by omega
  rw [hbij r hr, h1]

theorem ud11_regular (u : ZMod 11 × ZMod 11) : (UD11.neighborFinset u).card = 12 := by
  have hbij : (UD11.neighborFinset u).card =
      (Finset.univ.filter fun q : ZMod 11 × ZMod 11 => norm11 q = 1).card := by
    refine Finset.card_bij (fun v _ => u - v) ?_ ?_ ?_
    · intro v hv
      rw [SimpleGraph.mem_neighborFinset] at hv
      exact mem_filter.mpr ⟨mem_univ _, hv⟩
    · intro v₁ _ v₂ _ heq
      have h := congrArg (fun x => u - x) heq
      simpa using h
    · intro q hq
      rw [mem_filter] at hq
      refine ⟨u - q, ?_, by abel⟩
      rw [SimpleGraph.mem_neighborFinset]
      change norm11 (u - (u - q)) = 1
      have h : u - (u - q) = q := by abel
      rw [h, hq.2]
  rw [hbij]
  exact ud11_shell_card 1 (by decide)

def g11Table (r : Nat) : Int :=
  match r with
  | 0 => 19776
  | 1 => 2579
  | 2 => -511
  | 3 => -450
  | 4 => -81
  | 5 => 223
  | 6 => -111
  | 7 => -112
  | 8 => -248
  | 9 => 240
  | 10 => 238
  | _ => 0

def g11Shell (r : ZMod 11) : Int := g11Table r.val

def g11 (u : ZMod 11 × ZMod 11) : Int := g11Shell (norm11 u)

theorem sum_zmod11_eq_range (F : ZMod 11 → Int) :
    ∑ a : ZMod 11, F a = ((List.range 11).map fun n : Nat => F (n : ZMod 11)).sum := by
  have hbij : ∑ a : ZMod 11, F a = ∑ x : Fin 11, F (x.val : ZMod 11) := by
    refine (Fintype.sum_bijective (fun x : Fin 11 => (x.val : ZMod 11)) ?_ _ _ (fun _ => rfl)).symm
    refine ⟨?_, ?_⟩
    · intro x y h
      apply Fin.ext
      have := congrArg ZMod.val h
      rwa [ZMod.val_natCast_of_lt x.isLt, ZMod.val_natCast_of_lt y.isLt] at this
    · intro a
      exact ⟨⟨a.val, a.val_lt⟩, ZMod.natCast_zmod_val a⟩
  rw [hbij, Fin.sum_univ_def]
  have hval : (List.finRange 11).map (fun x : Fin 11 => (x.val : ZMod 11)) =
      (List.range 11).map (fun n : Nat => (n : ZMod 11)) := by decide
  have h1 : (List.finRange 11).map (fun x : Fin 11 => F (x.val : ZMod 11)) =
      ((List.finRange 11).map (fun x : Fin 11 => (x.val : ZMod 11))).map F := by
    rw [List.map_map]; rfl
  rw [h1, hval, List.map_map]
  rfl

theorem sum_g11 : ∑ u : ZMod 11 × ZMod 11, g11 u = 40980 := by
  have hfib :
      ∑ u : ZMod 11 × ZMod 11, g11 u =
        ∑ r : ZMod 11, ∑ u ∈ Finset.univ.filter (fun q => norm11 q = r), g11 u := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := norm11) (fun _ _ => mem_univ _)]
  rw [hfib]
  have hterm : ∀ r : ZMod 11,
      ∑ u ∈ Finset.univ.filter (fun q : ZMod 11 × ZMod 11 => norm11 q = r), g11 u =
      if r = 0 then g11Shell 0 else 12 * g11Shell r := by
    intro r
    by_cases hr : r = 0
    · subst hr
      have heq : (Finset.univ.filter fun q : ZMod 11 × ZMod 11 => norm11 q = 0) = {0} := by
        ext q; simp [norm11_eq_zero_iff]
      simp only [↓reduceIte, heq, Finset.sum_singleton, g11, (norm11_eq_zero_iff 0).mpr rfl]
    · simp only [hr, ↓reduceIte]
      have hconst :
          ∑ u ∈ Finset.univ.filter (fun q : ZMod 11 × ZMod 11 => norm11 q = r), g11 u =
          ∑ _u ∈ Finset.univ.filter (fun q : ZMod 11 × ZMod 11 => norm11 q = r), g11Shell r :=
        Finset.sum_congr rfl fun u hu => by simp [g11, (mem_filter.mp hu).2]
      rw [hconst, Finset.sum_const, ud11_shell_card r hr, nsmul_eq_mul]
      simp only [Nat.cast_ofNat]
  rw [Finset.sum_congr rfl (fun r _ => hterm r), sum_zmod11_eq_range]
  decide

def conv11 (z : ZMod 11 × ZMod 11) : Int :=
  ∑ u : ZMod 11 × ZMod 11, g11 u * g11 (u + z)

theorem conv11_zero : conv11 0 = 479551356 := by
  unfold conv11
  simp only [add_zero]
  have hfib :
      ∑ u : ZMod 11 × ZMod 11, g11 u * g11 u =
        ∑ r : ZMod 11, ∑ u ∈ Finset.univ.filter (fun q => norm11 q = r), g11 u * g11 u := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := norm11) (fun _ _ => mem_univ _)]
  rw [hfib]
  have hterm : ∀ r : ZMod 11,
      ∑ u ∈ Finset.univ.filter (fun q : ZMod 11 × ZMod 11 => norm11 q = r), g11 u * g11 u =
      if r = 0 then g11Shell 0 * g11Shell 0 else 12 * (g11Shell r * g11Shell r) := by
    intro r
    by_cases hr : r = 0
    · subst hr
      have heq : (Finset.univ.filter fun q : ZMod 11 × ZMod 11 => norm11 q = 0) = {0} := by
        ext q; simp [norm11_eq_zero_iff]
      simp only [↓reduceIte, heq, Finset.sum_singleton, g11, (norm11_eq_zero_iff 0).mpr rfl]
    · simp only [hr, ↓reduceIte]
      have hconst :
          ∑ u ∈ Finset.univ.filter (fun q : ZMod 11 × ZMod 11 => norm11 q = r), g11 u * g11 u =
          ∑ _u ∈ Finset.univ.filter (fun q : ZMod 11 × ZMod 11 => norm11 q = r),
            g11Shell r * g11Shell r :=
        Finset.sum_congr rfl fun u hu => by simp [g11, (mem_filter.mp hu).2]
      rw [hconst, Finset.sum_const, ud11_shell_card r hr, nsmul_eq_mul]
      simp only [Nat.cast_ofNat]
  rw [Finset.sum_congr rfl (fun r _ => hterm r), sum_zmod11_eq_range]
  decide

def conv11Nat (r : Nat) : Int :=
  ((List.range 11).map fun a =>
    let a1 := (a + 1) % 11
    let s0 := (a * a) % 11
    let t0 := (a1 * a1) % 11
    g11Table ((r * s0) % 11) * g11Table ((r * t0) % 11) +
    2 * ((List.range 5).map fun j =>
      let b := j + 1
      let b2 := (b * b) % 11
      g11Table ((r * (s0 + b2)) % 11) * g11Table ((r * (t0 + b2)) % 11)).sum).sum

theorem sum_zmod11_sq_fold (f : ZMod 11 → Int) :
    ∑ b : ZMod 11, f (b ^ 2) =
      f 0 + 2 * ((List.range 5).map fun j => f (((j + 1 : ℕ) : ZMod 11) ^ 2)).sum := by
  rw [sum_zmod11_eq_range (fun b => f (b ^ 2))]
  have h6 : (((6 : ℕ) : ZMod 11) ^ 2) = ((5 : ℕ) : ZMod 11) ^ 2 := by decide
  have h7 : (((7 : ℕ) : ZMod 11) ^ 2) = ((4 : ℕ) : ZMod 11) ^ 2 := by decide
  have h8 : (((8 : ℕ) : ZMod 11) ^ 2) = ((3 : ℕ) : ZMod 11) ^ 2 := by decide
  have h9 : (((9 : ℕ) : ZMod 11) ^ 2) = ((2 : ℕ) : ZMod 11) ^ 2 := by decide
  have h10 : (((10 : ℕ) : ZMod 11) ^ 2) = ((1 : ℕ) : ZMod 11) ^ 2 := by decide
  have h0 : (((0 : ℕ) : ZMod 11) ^ 2) = 0 := by decide
  simp only [List.range_succ, List.range_zero, List.map_append, List.map_cons, List.map_nil,
    List.sum_append, List.sum_cons, List.sum_nil, add_zero, zero_add]
  rw [h0, h6, h7, h8, h9, h10]
  ring

theorem conv11_eq_conv11Nat (z : ZMod 11 × ZMod 11) (hz : norm11 z ≠ 0) :
    conv11 z = conv11Nat (norm11 z).val := by
  unfold conv11
  have hreidx :
      ∑ u : ZMod 11 × ZMod 11, g11 u * g11 (u + z) =
      ∑ v : ZMod 11 × ZMod 11, g11 (cmul11 z v) * g11 (cmul11 z v + z) := by
    refine (Fintype.sum_bijective (cmul11 z) ?_ _ _ (fun _ => rfl)).symm
    refine ⟨?_, ?_⟩
    · intro v₁ v₂ h
      have := congrArg (cmul11 (cinv11 z)) h
      rwa [cmul11_cinv11_left z v₁ hz, cmul11_cinv11_left z v₂ hz] at this
    · intro u
      exact ⟨cmul11 (cinv11 z) u, cmul11_cinv11_right z u hz⟩
  rw [hreidx]
  have hsimpl :
      ∑ v : ZMod 11 × ZMod 11, g11 (cmul11 z v) * g11 (cmul11 z v + z) =
      ∑ a : ZMod 11, ∑ b : ZMod 11,
        g11Shell (norm11 z * (a ^ 2 + b ^ 2)) * g11Shell (norm11 z * ((a + 1) ^ 2 + b ^ 2)) := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    have hadd : cmul11 z (a, b) + z = cmul11 z (a + 1, b) := by
      have h1 : cmul11 z (a + 1, b) = cmul11 z ((a, b) + (1, 0)) := by
        congr 1; ext <;> simp
      rw [h1, cmul11_add, cmul11_one]
    rw [hadd, g11, g11, norm11_cmul, norm11_cmul]
    simp [norm11]
  rw [hsimpl]
  set r := norm11 z
  let rn : Nat := r.val
  have hr_cast : (rn : ZMod 11) = r := ZMod.natCast_zmod_val r
  have hfold : ∀ a : ZMod 11,
      ∑ b : ZMod 11,
        g11Shell (r * (a ^ 2 + b ^ 2)) * g11Shell (r * ((a + 1) ^ 2 + b ^ 2)) =
      g11Shell (r * a ^ 2) * g11Shell (r * (a + 1) ^ 2) +
      2 * ((List.range 5).map fun j =>
        g11Shell (r * (a ^ 2 + ((j + 1 : ℕ) : ZMod 11) ^ 2)) *
        g11Shell (r * ((a + 1) ^ 2 + ((j + 1 : ℕ) : ZMod 11) ^ 2))).sum := by
    intro a
    have h := sum_zmod11_sq_fold
      (fun t => g11Shell (r * (a ^ 2 + t)) * g11Shell (r * ((a + 1) ^ 2 + t)))
    simpa only [add_zero] using h
  rw [Finset.sum_congr rfl (fun a _ => hfold a), sum_zmod11_eq_range]
  change _ = conv11Nat rn
  unfold conv11Nat
  congr 1
  refine List.map_congr_left fun a _ => ?_
  have hshell_nat : ∀ m : Nat, g11Shell (m : ZMod 11) = g11Table (m % 11) := by
    intro m; simp [g11Shell, ZMod.val_natCast]
  have hterm1 : g11Shell (r * (a : ZMod 11) ^ 2) = g11Table ((rn * ((a * a) % 11)) % 11) := by
    rw [← hr_cast, sq]
    have heq : (rn : ZMod 11) * ((a : ZMod 11) * (a : ZMod 11)) =
        ((rn * ((a * a) % 11) : ℕ) : ZMod 11) := by
      rw [Nat.cast_mul, ZMod.natCast_mod, Nat.cast_mul]
    rw [heq, hshell_nat]
  have hterm2 : g11Shell (r * ((a : ZMod 11) + 1) ^ 2) =
      g11Table ((rn * (((a + 1) % 11) * ((a + 1) % 11) % 11)) % 11) := by
    rw [← hr_cast, sq]
    have heq : (rn : ZMod 11) * (((a : ZMod 11) + 1) * ((a : ZMod 11) + 1)) =
        ((rn * (((a + 1) % 11) * ((a + 1) % 11) % 11) : ℕ) : ZMod 11) := by
      rw [Nat.cast_mul, ZMod.natCast_mod, Nat.cast_mul, ZMod.natCast_mod, Nat.cast_add, Nat.cast_one]
    rw [heq, hshell_nat]
  rw [hterm1, hterm2]
  congr 1; congr 1; congr 1
  refine List.map_congr_left fun j _ => ?_
  have hb1 : g11Shell (r * ((a : ZMod 11) ^ 2 + ((j + 1 : ℕ) : ZMod 11) ^ 2)) =
      g11Table ((rn * ((a * a) % 11 + ((j + 1) * (j + 1)) % 11)) % 11) := by
    rw [← hr_cast, sq, sq]
    have heq : (rn : ZMod 11) * ((a : ZMod 11) * (a : ZMod 11) +
          ((j + 1 : ℕ) : ZMod 11) * ((j + 1 : ℕ) : ZMod 11)) =
        ((rn * ((a * a) % 11 + ((j + 1) * (j + 1)) % 11) : ℕ) : ZMod 11) := by
      simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_one, ZMod.natCast_mod]
    rw [heq, hshell_nat]
  have hb2 : g11Shell (r * (((a : ZMod 11) + 1) ^ 2 + ((j + 1 : ℕ) : ZMod 11) ^ 2)) =
      g11Table ((rn * ((((a + 1) % 11) * ((a + 1) % 11)) % 11 + ((j + 1) * (j + 1)) % 11)) % 11) := by
    rw [← hr_cast, sq, sq]
    have heq : (rn : ZMod 11) * (((a : ZMod 11) + 1) * ((a : ZMod 11) + 1) +
          ((j + 1 : ℕ) : ZMod 11) * ((j + 1 : ℕ) : ZMod 11)) =
        ((rn * ((((a + 1) % 11) * ((a + 1) % 11)) % 11 + ((j + 1) * (j + 1)) % 11) : ℕ) : ZMod 11) := by
      simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_one, ZMod.natCast_mod]
    rw [heq, hshell_nat]
  rw [hb1, hb2]

theorem conv11Nat_le_22888 : ∀ r ∈ List.range' 2 9, conv11Nat r ≤ 22888 := by
  decide

theorem conv11_le_22888 (z : ZMod 11 × ZMod 11) (h0 : norm11 z ≠ 0) (h1 : norm11 z ≠ 1) :
    conv11 z ≤ 22888 := by
  rw [conv11_eq_conv11Nat z h0]
  have hlt : (norm11 z).val < 11 := ZMod.val_lt _
  have hne0 : (norm11 z).val ≠ 0 := fun hv => h0 (by
    rw [← ZMod.natCast_zmod_val (norm11 z), hv]; rfl)
  have hne1 : (norm11 z).val ≠ 1 := fun hv => h1 (by
    rw [← ZMod.natCast_zmod_val (norm11 z), hv]; rfl)
  have hmem : (norm11 z).val ∈ List.range' 2 9 := by
    rw [List.mem_range']
    refine ⟨(norm11 z).val - 2, by omega, by omega⟩
  exact conv11Nat_le_22888 _ hmem

theorem ud11_alpha_le_34 (I : Finset (ZMod 11 × ZMod 11)) (hI : IsIndepSet UD11 I) :
    I.card ≤ 34 := by
  by_cases hk0 : I.card = 0
  · omega
  let h : (ZMod 11 × ZMod 11) → ℤ := fun x => ∑ u ∈ I, g11 (x - u)
  have hsum_h : ∑ x : ZMod 11 × ZMod 11, h x = (I.card : ℤ) * 40980 := by
    calc ∑ x : ZMod 11 × ZMod 11, ∑ u ∈ I, g11 (x - u)
        = ∑ u ∈ I, ∑ x : ZMod 11 × ZMod 11, g11 (x - u) := Finset.sum_comm
      _ = ∑ _u ∈ I, (40980 : ℤ) := by
          refine Finset.sum_congr rfl fun u _ => ?_
          have hshift : ∑ x : ZMod 11 × ZMod 11, g11 (x - u) =
              ∑ x : ZMod 11 × ZMod 11, g11 x := by
            refine Fintype.sum_bijective (fun x => x - u) ?_ _ _ (fun _ => rfl)
            exact ⟨sub_left_injective, fun y => ⟨y + u, by ext <;> simp⟩⟩
          rw [hshift, sum_g11]
      _ = (I.card : ℤ) * 40980 := by simp
  have hcs : (∑ x : ZMod 11 × ZMod 11, h x) ^ 2 ≤
      121 * ∑ x : ZMod 11 × ZMod 11, (h x) ^ 2 := by
    have hnonneg : (0 : ℤ) ≤
        ∑ x : ZMod 11 × ZMod 11, ∑ y : ZMod 11 × ZMod 11, (h x - h y) ^ 2 :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hexpand :
        ∑ x : ZMod 11 × ZMod 11, ∑ y : ZMod 11 × ZMod 11, (h x - h y) ^ 2 =
        2 * (121 * ∑ x : ZMod 11 × ZMod 11, (h x) ^ 2 -
          (∑ x : ZMod 11 × ZMod 11, h x) ^ 2) := by
      have hcard : (Fintype.card (ZMod 11 × ZMod 11) : ℤ) = 121 := by
        simp [Fintype.card_prod, ZMod.card]
      have h1 : ∀ x y : ZMod 11 × ZMod 11,
          (h x - h y) ^ 2 = (h x) ^ 2 + (h y) ^ 2 - 2 * (h x * h y) := fun x y => by ring
      simp_rw [h1, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
        Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.sum_mul, hcard]
      rw [← Finset.mul_sum]
      ring
    linarith
  have hquad : ∑ x : ZMod 11 × ZMod 11, (h x) ^ 2 =
      ∑ u ∈ I, ∑ v ∈ I, conv11 (u - v) := by
    have hsq : ∀ x : ZMod 11 × ZMod 11,
        (h x) ^ 2 = ∑ u ∈ I, ∑ v ∈ I, g11 (x - u) * g11 (x - v) := by
      intro x
      simp only [h, sq, Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_comm
    simp_rw [hsq]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ => ?_
    unfold conv11
    have hshift : ∑ x : ZMod 11 × ZMod 11, g11 (x - u) * g11 (x - v) =
        ∑ w : ZMod 11 × ZMod 11, g11 w * g11 (w + (u - v)) := by
      refine Fintype.sum_bijective (fun x => x - u)
        ⟨sub_left_injective, fun y => ⟨y + u, by ext <;> simp⟩⟩ _ _ ?_
      intro x
      have heq : x - v = (x - u) + (u - v) := by ext <;> simp
      rw [heq]
    exact hshift
  have hub : ∑ u ∈ I, ∑ v ∈ I, conv11 (u - v) ≤
      (I.card : ℤ) * 479551356 + (I.card : ℤ) * ((I.card : ℤ) - 1) * 22888 := by
    have hsplit : ∀ u ∈ I,
        ∑ v ∈ I, conv11 (u - v) ≤ 479551356 + ((I.card : ℤ) - 1) * 22888 := by
      intro u hu
      rw [← Finset.add_sum_erase I (fun v => conv11 (u - v)) hu, sub_self, conv11_zero]
      have hoff : ∑ v ∈ I.erase u, conv11 (u - v) ≤ ((I.erase u).card : ℤ) * 22888 := by
        calc ∑ v ∈ I.erase u, conv11 (u - v)
            ≤ ∑ _v ∈ I.erase u, (22888 : ℤ) := by
              refine Finset.sum_le_sum fun v hv => ?_
              have hne : v ≠ u := (mem_erase.mp hv).1
              have hvI : v ∈ I := (mem_erase.mp hv).2
              have h0 : norm11 (u - v) ≠ 0 := by
                intro h
                exact hne (sub_eq_zero.mp ((norm11_eq_zero_iff (u - v)).mp h)).symm
              have h1 : norm11 (u - v) ≠ 1 := fun h => hI hu hvI h
              exact conv11_le_22888 (u - v) h0 h1
          _ = ((I.erase u).card : ℤ) * 22888 := by simp
      have hcard_er : ((I.erase u).card : ℤ) = (I.card : ℤ) - 1 := by
        rw [Finset.card_erase_of_mem hu]
        have hpos : 1 ≤ I.card := Finset.card_pos.mpr ⟨u, hu⟩
        omega
      linarith
    calc ∑ u ∈ I, ∑ v ∈ I, conv11 (u - v)
        ≤ ∑ _u ∈ I, (479551356 + ((I.card : ℤ) - 1) * 22888) := Finset.sum_le_sum hsplit
      _ = (I.card : ℤ) * 479551356 + (I.card : ℤ) * ((I.card : ℤ) - 1) * 22888 := by
          simp; ring
  have hcomb : ((I.card : ℤ) * 40980) ^ 2 ≤
      121 * ((I.card : ℤ) * 479551356 + (I.card : ℤ) * ((I.card : ℤ) - 1) * 22888) := by
    rw [← hsum_h, ← hquad] at *
    linarith
  have hk_pos : (0 : ℤ) < (I.card : ℤ) := by omega
  have hle : (I.card : ℤ) ≤ 34 := by
    by_contra hgt
    have hge : (35 : ℤ) ≤ (I.card : ℤ) := by omega
    nlinarith [mul_le_mul_of_nonneg_left hge (le_of_lt hk_pos)]
  omega

theorem ud11_chi_f_ge_121_34 (fc : FractionalColoring UD11) :
    (121 : ℚ) / 34 ≤ fc.totalWeight := by
  have hd := fractional_weak_duality fc (FractionalClique.ofUniformAlpha 34 (by decide) ud11_alpha_le_34)
  rw [FractionalClique.ofUniformAlpha_totalWeight] at hd
  have hcard : Fintype.card (ZMod 11 × ZMod 11) = 121 := by
    simp [Fintype.card_prod, ZMod.card]
  rw [hcard] at hd
  exact_mod_cast hd

theorem ud11_exceeds_seven_halves : (7 : ℚ) / 2 < 121 / 34 := by norm_num

/-- Explicit 28-vertex independent set in `UD(𝔽₁₁²)` certifying `α(UD(𝔽₁₁²)) ≥ 28`. -/
def ud11Witness28 : Finset (ZMod 11 × ZMod 11) :=
  {(0, 0), (0, 2), (0, 6), (1, 4), (1, 10), (2, 3), (2, 9), (3, 2), (3, 4), (4, 1), (4, 7), (5, 0), (5, 2), (5, 6), (6, 4), (7, 3), (7, 5), (7, 8), (7, 10), (8, 2), (8, 4), (8, 9), (9, 0), (9, 3), (9, 6), (9, 8), (10, 1), (10, 7)}

theorem ud11_witness_28_indep : IsIndepSet UD11 ud11Witness28 ∧ ud11Witness28.card = 28 := by
  decide

end FiniteFieldUD11

/-! ## Unit-Distance Graph `UD(𝔽_23²)` (`529` vertices, `24`-regular, `α ≤ 131`) -/

section FiniteFieldUD23

local instance instFactPrime23_FFP : Fact (Nat.Prime 23) := ⟨by decide⟩

/-- Squared Euclidean norm `x^2 + y^2` in `𝔽_23²`. -/
def norm23 (u : ZMod 23 × ZMod 23) : ZMod 23 :=
  u.1 ^ 2 + u.2 ^ 2

/-- Complex multiplication in `𝔽_23[i] ≅ 𝔽_23²`. -/
def cmul23 (u v : ZMod 23 × ZMod 23) : ZMod 23 × ZMod 23 :=
  (u.1 * v.1 - u.2 * v.2, u.1 * v.2 + u.2 * v.1)

theorem ud23_neg_one_not_sq (a : ZMod 23) : a ^ 2 ≠ -1 := by
  revert a; decide

theorem norm23_neg (u : ZMod 23 × ZMod 23) : norm23 (-u) = norm23 u := by
  simp [norm23]

theorem norm23_cmul (u v : ZMod 23 × ZMod 23) : norm23 (cmul23 u v) = norm23 u * norm23 v := by
  simp only [norm23, cmul23]; ring

theorem cmul23_add (u v w : ZMod 23 × ZMod 23) :
    cmul23 u (v + w) = cmul23 u v + cmul23 u w := by
  ext <;> simp only [cmul23, Prod.fst_add, Prod.snd_add] <;> ring

theorem cmul23_one (u : ZMod 23 × ZMod 23) : cmul23 u (1, 0) = u := by
  ext <;> simp [cmul23]

theorem norm23_eq_zero_iff (u : ZMod 23 × ZMod 23) : norm23 u = 0 ↔ u = 0 := by
  constructor
  · intro h
    rcases u with ⟨x, y⟩
    simp only [norm23] at h
    by_cases hy : y = 0
    · subst hy
      have hx2 : x ^ 2 = 0 := by simpa using h
      have hx : x = 0 := sq_eq_zero_iff.mp hx2
      simp [hx]
    · exfalso
      have hdiv : (x * y⁻¹) ^ 2 = -1 := by
        have hy2 : y ^ 2 ≠ 0 := pow_ne_zero 2 hy
        have h1 : x ^ 2 = -(y ^ 2) := eq_neg_of_add_eq_zero_left h
        calc (x * y⁻¹) ^ 2 = x ^ 2 * (y ^ 2)⁻¹ := by ring
          _ = -(y ^ 2) * (y ^ 2)⁻¹ := by rw [h1]
          _ = -(y ^ 2 * (y ^ 2)⁻¹) := by ring
          _ = -1 := by rw [mul_inv_cancel₀ hy2]
      exact ud23_neg_one_not_sq (x * y⁻¹) hdiv
  · rintro rfl; simp [norm23]

def cinv23 (u : ZMod 23 × ZMod 23) : ZMod 23 × ZMod 23 :=
  (u.1 * (norm23 u)⁻¹, -u.2 * (norm23 u)⁻¹)

theorem norm23_cinv23 (u : ZMod 23 × ZMod 23) (hu : norm23 u ≠ 0) :
    norm23 (cinv23 u) = (norm23 u)⁻¹ := by
  simp only [norm23, cinv23]
  have h1 : (u.1 ^ 2 + u.2 ^ 2) * (norm23 u)⁻¹ = 1 := mul_inv_cancel₀ hu
  calc (u.1 * (norm23 u)⁻¹) ^ 2 + (-u.2 * (norm23 u)⁻¹) ^ 2
      = ((u.1 ^ 2 + u.2 ^ 2) * (norm23 u)⁻¹) * (norm23 u)⁻¹ := by ring
    _ = (norm23 u)⁻¹ := by rw [h1, one_mul]

theorem cmul23_cinv23_left (u v : ZMod 23 × ZMod 23) (hu : norm23 u ≠ 0) :
    cmul23 (cinv23 u) (cmul23 u v) = v := by
  have h1 : (u.1 ^ 2 + u.2 ^ 2) * (norm23 u)⁻¹ = 1 := mul_inv_cancel₀ hu
  ext
  · simp only [cmul23, cinv23]
    calc u.1 * (norm23 u)⁻¹ * (u.1 * v.1 - u.2 * v.2) -
          -u.2 * (norm23 u)⁻¹ * (u.1 * v.2 + u.2 * v.1)
        = ((u.1 ^ 2 + u.2 ^ 2) * (norm23 u)⁻¹) * v.1 := by ring
      _ = v.1 := by rw [h1, one_mul]
  · simp only [cmul23, cinv23]
    calc u.1 * (norm23 u)⁻¹ * (u.1 * v.2 + u.2 * v.1) +
          -u.2 * (norm23 u)⁻¹ * (u.1 * v.1 - u.2 * v.2)
        = ((u.1 ^ 2 + u.2 ^ 2) * (norm23 u)⁻¹) * v.2 := by ring
      _ = v.2 := by rw [h1, one_mul]

theorem cmul23_cinv23_right (u v : ZMod 23 × ZMod 23) (hu : norm23 u ≠ 0) :
    cmul23 u (cmul23 (cinv23 u) v) = v := by
  have h1 : (u.1 ^ 2 + u.2 ^ 2) * (norm23 u)⁻¹ = 1 := mul_inv_cancel₀ hu
  ext
  · simp only [cmul23, cinv23]
    calc u.1 * (u.1 * (norm23 u)⁻¹ * v.1 - -u.2 * (norm23 u)⁻¹ * v.2) -
          u.2 * (u.1 * (norm23 u)⁻¹ * v.2 + -u.2 * (norm23 u)⁻¹ * v.1)
        = ((u.1 ^ 2 + u.2 ^ 2) * (norm23 u)⁻¹) * v.1 := by ring
      _ = v.1 := by rw [h1, one_mul]
  · simp only [cmul23, cinv23]
    calc u.1 * (u.1 * (norm23 u)⁻¹ * v.2 + -u.2 * (norm23 u)⁻¹ * v.1) +
          u.2 * (u.1 * (norm23 u)⁻¹ * v.1 - -u.2 * (norm23 u)⁻¹ * v.2)
        = ((u.1 ^ 2 + u.2 ^ 2) * (norm23 u)⁻¹) * v.2 := by ring
      _ = v.2 := by rw [h1, one_mul]

/-- The `529`-vertex unit-distance graph `UD(𝔽_23²)` on `ZMod 23 × ZMod 23`. -/
def UD23 : SimpleGraph (ZMod 23 × ZMod 23) where
  Adj u v := norm23 (u - v) = 1
  symm := ⟨fun u v h => by
    have : v - u = -(u - v) := by abel
    rw [this, norm23_neg]; exact h⟩
  loopless := ⟨fun u h => by
    simp only [sub_self, norm23, Prod.fst_zero, Prod.snd_zero] at h
    exact absurd h (by decide)⟩

instance instDecidableRelUD23 : DecidableRel UD23.Adj :=
  fun u v => inferInstanceAs (Decidable (norm23 (u - v) = 1))

def ud23TransAut (t : ZMod 23 × ZMod 23) : UD23 ≃g UD23 where
  toFun u := u + t
  invFun u := u - t
  left_inv u := by ext <;> simp
  right_inv u := by ext <;> simp
  map_rel_iff' := by
    intro u v
    change norm23 ((u + t) - (v + t)) = 1 ↔ norm23 (u - v) = 1
    have : (u + t) - (v + t) = u - v := by abel
    rw [this]

theorem ud23_vertex_transitive (u v : ZMod 23 × ZMod 23) :
    ∃ φ : UD23 ≃g UD23, φ u = v :=
  ⟨ud23TransAut (v - u), by change u + (v - u) = v; abel⟩

def normShellRep23 (r : ZMod 23) : ZMod 23 × ZMod 23 :=
  match r.val with
  | 1 => (0, 1)
  | 2 => (0, 5)
  | 3 => (0, 7)
  | 4 => (0, 2)
  | 5 => (1, 2)
  | 6 => (0, 11)
  | 7 => (1, 11)
  | 8 => (0, 10)
  | 9 => (0, 3)
  | 10 => (1, 3)
  | 11 => (3, 5)
  | 12 => (0, 9)
  | 13 => (0, 6)
  | 14 => (1, 6)
  | 15 => (3, 11)
  | 16 => (0, 4)
  | 17 => (1, 4)
  | 18 => (0, 8)
  | 19 => (1, 8)
  | 20 => (2, 4)
  | 21 => (3, 9)
  | 22 => (2, 8)
  | _ => (0, 0)

theorem norm23_normShellRep23 (r : ZMod 23) (hr : r ≠ 0) : norm23 (normShellRep23 r) = r := by
  revert hr; revert r; decide

theorem ud23_shell_card (r : ZMod 23) (hr : r ≠ 0) :
    (Finset.univ.filter fun u : ZMod 23 × ZMod 23 => norm23 u = r).card = 24 := by
  have hbij : ∀ s : ZMod 23, s ≠ 0 →
      (Finset.univ.filter fun u : ZMod 23 × ZMod 23 => norm23 u = s).card =
      (Finset.univ.filter fun u : ZMod 23 × ZMod 23 => norm23 u = 1).card := by
    intro s hs
    let q := normShellRep23 s
    have hq : norm23 q = s := norm23_normShellRep23 s hs
    have hq0 : norm23 q ≠ 0 := hq.symm ▸ hs
    refine Finset.card_bij (fun u _ => cmul23 (cinv23 q) u) ?_ ?_ ?_
    · intro u hu
      rw [mem_filter] at hu ⊢
      refine ⟨mem_univ _, ?_⟩
      rw [norm23_cmul, norm23_cinv23 q hq0, hq, hu.2, inv_mul_cancel₀ hs]
    · intro u₁ _ u₂ _ heq
      have := congrArg (cmul23 q) heq
      rwa [cmul23_cinv23_right q u₁ hq0, cmul23_cinv23_right q u₂ hq0] at this
    · intro u hu
      rw [mem_filter] at hu
      refine ⟨cmul23 q u, mem_filter.mpr ⟨mem_univ _, ?_⟩, cmul23_cinv23_left q u hq0⟩
      rw [norm23_cmul, hq, hu.2, mul_one]
  have hzero : (Finset.univ.filter fun u : ZMod 23 × ZMod 23 => norm23 u = 0).card = 1 := by
    have heq : (Finset.univ.filter fun u : ZMod 23 × ZMod 23 => norm23 u = 0) =
        {(0 : ZMod 23 × ZMod 23)} := by
      ext u; simp [norm23_eq_zero_iff]
    rw [heq, card_singleton]
  have hpart :
      ∑ s : ZMod 23, (Finset.univ.filter fun u : ZMod 23 × ZMod 23 => norm23 u = s).card =
        Fintype.card (ZMod 23 × ZMod 23) := by
    rw [← Finset.card_eq_sum_card_fiberwise (f := norm23) (s := Finset.univ) (t := Finset.univ)
      (fun _ _ => mem_univ _), Finset.card_univ]
  have hcard : Fintype.card (ZMod 23 × ZMod 23) = 529 := by
    simp [Fintype.card_prod, ZMod.card]
  rw [hcard, ← Finset.add_sum_erase _ _ (mem_univ (0 : ZMod 23)), hzero] at hpart
  have hsum_eq :
      ∑ s ∈ Finset.univ.erase (0 : ZMod 23),
        (Finset.univ.filter fun u : ZMod 23 × ZMod 23 => norm23 u = s).card =
      22 * (Finset.univ.filter fun u : ZMod 23 × ZMod 23 => norm23 u = 1).card := by
    rw [Finset.sum_congr rfl fun s hs => hbij s (mem_erase.mp hs).1, Finset.sum_const, smul_eq_mul]
    have hpm1 : (Finset.univ.erase (0 : ZMod 23)).card = 22 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card]
    rw [hpm1]
  rw [hsum_eq] at hpart
  have h1 : (Finset.univ.filter fun u : ZMod 23 × ZMod 23 => norm23 u = 1).card = 24 := by omega
  rw [hbij r hr, h1]

theorem ud23_regular (u : ZMod 23 × ZMod 23) : (UD23.neighborFinset u).card = 24 := by
  have hbij : (UD23.neighborFinset u).card =
      (Finset.univ.filter fun q : ZMod 23 × ZMod 23 => norm23 q = 1).card := by
    refine Finset.card_bij (fun v _ => u - v) ?_ ?_ ?_
    · intro v hv
      rw [SimpleGraph.mem_neighborFinset] at hv
      exact mem_filter.mpr ⟨mem_univ _, hv⟩
    · intro v₁ _ v₂ _ heq
      have h := congrArg (fun x => u - x) heq
      simpa using h
    · intro q hq
      rw [mem_filter] at hq
      refine ⟨u - q, ?_, by abel⟩
      rw [SimpleGraph.mem_neighborFinset]
      change norm23 (u - (u - q)) = 1
      have h : u - (u - q) = q := by abel
      rw [h, hq.2]
  rw [hbij]
  exact ud23_shell_card 1 (by decide)

def g23Table (r : Nat) : Int :=
  match r with
  | 0 => 131445
  | 1 => 10011
  | 2 => -497
  | 3 => -1081
  | 4 => 80
  | 5 => -1139
  | 6 => 286
  | 7 => -347
  | 8 => 531
  | 9 => -857
  | 10 => -570
  | 11 => 907
  | 12 => 147
  | 13 => 334
  | 14 => 499
  | 15 => 552
  | 16 => 657
  | 17 => -455
  | 18 => -725
  | 19 => 257
  | 20 => -793
  | 21 => -322
  | 22 => -1173
  | _ => 0

def g23Shell (r : ZMod 23) : Int := g23Table r.val

def g23 (u : ZMod 23 × ZMod 23) : Int := g23Shell (norm23 u)

theorem sum_zmod23_eq_range (F : ZMod 23 → Int) :
    ∑ a : ZMod 23, F a = ((List.range 23).map fun n : Nat => F (n : ZMod 23)).sum := by
  have hbij : ∑ a : ZMod 23, F a = ∑ x : Fin 23, F (x.val : ZMod 23) := by
    refine (Fintype.sum_bijective (fun x : Fin 23 => (x.val : ZMod 23)) ?_ _ _ (fun _ => rfl)).symm
    refine ⟨?_, ?_⟩
    · intro x y h
      apply Fin.ext
      have := congrArg ZMod.val h
      rwa [ZMod.val_natCast_of_lt x.isLt, ZMod.val_natCast_of_lt y.isLt] at this
    · intro a
      exact ⟨⟨a.val, a.val_lt⟩, ZMod.natCast_zmod_val a⟩
  rw [hbij, Fin.sum_univ_def]
  have hval : (List.finRange 23).map (fun x : Fin 23 => (x.val : ZMod 23)) =
      (List.range 23).map (fun n : Nat => (n : ZMod 23)) := by decide
  have h1 : (List.finRange 23).map (fun x : Fin 23 => F (x.val : ZMod 23)) =
      ((List.finRange 23).map (fun x : Fin 23 => (x.val : ZMod 23))).map F := by
    rw [List.map_map]; rfl
  rw [h1, hval, List.map_map]
  rfl

theorem sum_g23 : ∑ u : ZMod 23 × ZMod 23, g23 u = 282693 := by
  have hfib :
      ∑ u : ZMod 23 × ZMod 23, g23 u =
        ∑ r : ZMod 23, ∑ u ∈ Finset.univ.filter (fun q => norm23 q = r), g23 u := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := norm23) (fun _ _ => mem_univ _)]
  rw [hfib]
  have hterm : ∀ r : ZMod 23,
      ∑ u ∈ Finset.univ.filter (fun q : ZMod 23 × ZMod 23 => norm23 q = r), g23 u =
      if r = 0 then g23Shell 0 else 24 * g23Shell r := by
    intro r
    by_cases hr : r = 0
    · subst hr
      have heq : (Finset.univ.filter fun q : ZMod 23 × ZMod 23 => norm23 q = 0) = {0} := by
        ext q; simp [norm23_eq_zero_iff]
      simp only [↓reduceIte, heq, Finset.sum_singleton, g23, (norm23_eq_zero_iff 0).mpr rfl]
    · simp only [hr, ↓reduceIte]
      have hconst :
          ∑ u ∈ Finset.univ.filter (fun q : ZMod 23 × ZMod 23 => norm23 q = r), g23 u =
          ∑ _u ∈ Finset.univ.filter (fun q : ZMod 23 × ZMod 23 => norm23 q = r), g23Shell r :=
        Finset.sum_congr rfl fun u hu => by simp [g23, (mem_filter.mp hu).2]
      rw [hconst, Finset.sum_const, ud23_shell_card r hr, nsmul_eq_mul]
      simp only [Nat.cast_ofNat]
  rw [Finset.sum_congr rfl (fun r _ => hterm r), sum_zmod23_eq_range]
  decide

def conv23 (z : ZMod 23 × ZMod 23) : Int :=
  ∑ u : ZMod 23 × ZMod 23, g23 u * g23 (u + z)

theorem conv23_zero : conv23 0 = 19901738169 := by
  unfold conv23
  simp only [add_zero]
  have hfib :
      ∑ u : ZMod 23 × ZMod 23, g23 u * g23 u =
        ∑ r : ZMod 23, ∑ u ∈ Finset.univ.filter (fun q => norm23 q = r), g23 u * g23 u := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := norm23) (fun _ _ => mem_univ _)]
  rw [hfib]
  have hterm : ∀ r : ZMod 23,
      ∑ u ∈ Finset.univ.filter (fun q : ZMod 23 × ZMod 23 => norm23 q = r), g23 u * g23 u =
      if r = 0 then g23Shell 0 * g23Shell 0 else 24 * (g23Shell r * g23Shell r) := by
    intro r
    by_cases hr : r = 0
    · subst hr
      have heq : (Finset.univ.filter fun q : ZMod 23 × ZMod 23 => norm23 q = 0) = {0} := by
        ext q; simp [norm23_eq_zero_iff]
      simp only [↓reduceIte, heq, Finset.sum_singleton, g23, (norm23_eq_zero_iff 0).mpr rfl]
    · simp only [hr, ↓reduceIte]
      have hconst :
          ∑ u ∈ Finset.univ.filter (fun q : ZMod 23 × ZMod 23 => norm23 q = r), g23 u * g23 u =
          ∑ _u ∈ Finset.univ.filter (fun q : ZMod 23 × ZMod 23 => norm23 q = r),
            g23Shell r * g23Shell r :=
        Finset.sum_congr rfl fun u hu => by simp [g23, (mem_filter.mp hu).2]
      rw [hconst, Finset.sum_const, ud23_shell_card r hr, nsmul_eq_mul]
      simp only [Nat.cast_ofNat]
  rw [Finset.sum_congr rfl (fun r _ => hterm r), sum_zmod23_eq_range]
  decide

def conv23Nat (r : Nat) : Int :=
  ((List.range 23).map fun a =>
    let a1 := (a + 1) % 23
    let s0 := (a * a) % 23
    let t0 := (a1 * a1) % 23
    g23Table ((r * s0) % 23) * g23Table ((r * t0) % 23) +
    2 * ((List.range 11).map fun j =>
      let b := j + 1
      let b2 := (b * b) % 23
      g23Table ((r * (s0 + b2)) % 23) * g23Table ((r * (t0 + b2)) % 23)).sum).sum

theorem sum_zmod23_sq_fold (f : ZMod 23 → Int) :
    ∑ b : ZMod 23, f (b ^ 2) =
      f 0 + 2 * ((List.range 11).map fun j => f (((j + 1 : ℕ) : ZMod 23) ^ 2)).sum := by
  rw [sum_zmod23_eq_range (fun b => f (b ^ 2))]
  have h12 : (((12 : ℕ) : ZMod 23) ^ 2) = ((11 : ℕ) : ZMod 23) ^ 2 := by decide
  have h13 : (((13 : ℕ) : ZMod 23) ^ 2) = ((10 : ℕ) : ZMod 23) ^ 2 := by decide
  have h14 : (((14 : ℕ) : ZMod 23) ^ 2) = ((9 : ℕ) : ZMod 23) ^ 2 := by decide
  have h15 : (((15 : ℕ) : ZMod 23) ^ 2) = ((8 : ℕ) : ZMod 23) ^ 2 := by decide
  have h16 : (((16 : ℕ) : ZMod 23) ^ 2) = ((7 : ℕ) : ZMod 23) ^ 2 := by decide
  have h17 : (((17 : ℕ) : ZMod 23) ^ 2) = ((6 : ℕ) : ZMod 23) ^ 2 := by decide
  have h18 : (((18 : ℕ) : ZMod 23) ^ 2) = ((5 : ℕ) : ZMod 23) ^ 2 := by decide
  have h19 : (((19 : ℕ) : ZMod 23) ^ 2) = ((4 : ℕ) : ZMod 23) ^ 2 := by decide
  have h20 : (((20 : ℕ) : ZMod 23) ^ 2) = ((3 : ℕ) : ZMod 23) ^ 2 := by decide
  have h21 : (((21 : ℕ) : ZMod 23) ^ 2) = ((2 : ℕ) : ZMod 23) ^ 2 := by decide
  have h22 : (((22 : ℕ) : ZMod 23) ^ 2) = ((1 : ℕ) : ZMod 23) ^ 2 := by decide
  have h0 : (((0 : ℕ) : ZMod 23) ^ 2) = 0 := by decide
  simp only [List.range_succ, List.range_zero, List.map_append, List.map_cons, List.map_nil,
    List.sum_append, List.sum_cons, List.sum_nil, add_zero, zero_add]
  rw [h0, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22]
  ring

theorem conv23_eq_conv23Nat (z : ZMod 23 × ZMod 23) (hz : norm23 z ≠ 0) :
    conv23 z = conv23Nat (norm23 z).val := by
  unfold conv23
  have hreidx :
      ∑ u : ZMod 23 × ZMod 23, g23 u * g23 (u + z) =
      ∑ v : ZMod 23 × ZMod 23, g23 (cmul23 z v) * g23 (cmul23 z v + z) := by
    refine (Fintype.sum_bijective (cmul23 z) ?_ _ _ (fun _ => rfl)).symm
    refine ⟨?_, ?_⟩
    · intro v₁ v₂ h
      have := congrArg (cmul23 (cinv23 z)) h
      rwa [cmul23_cinv23_left z v₁ hz, cmul23_cinv23_left z v₂ hz] at this
    · intro u
      exact ⟨cmul23 (cinv23 z) u, cmul23_cinv23_right z u hz⟩
  rw [hreidx]
  have hsimpl :
      ∑ v : ZMod 23 × ZMod 23, g23 (cmul23 z v) * g23 (cmul23 z v + z) =
      ∑ a : ZMod 23, ∑ b : ZMod 23,
        g23Shell (norm23 z * (a ^ 2 + b ^ 2)) * g23Shell (norm23 z * ((a + 1) ^ 2 + b ^ 2)) := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    have hadd : cmul23 z (a, b) + z = cmul23 z (a + 1, b) := by
      have h1 : cmul23 z (a + 1, b) = cmul23 z ((a, b) + (1, 0)) := by
        congr 1; ext <;> simp
      rw [h1, cmul23_add, cmul23_one]
    rw [hadd, g23, g23, norm23_cmul, norm23_cmul]
    simp [norm23]
  rw [hsimpl]
  set r := norm23 z
  let rn : Nat := r.val
  have hr_cast : (rn : ZMod 23) = r := ZMod.natCast_zmod_val r
  have hfold : ∀ a : ZMod 23,
      ∑ b : ZMod 23,
        g23Shell (r * (a ^ 2 + b ^ 2)) * g23Shell (r * ((a + 1) ^ 2 + b ^ 2)) =
      g23Shell (r * a ^ 2) * g23Shell (r * (a + 1) ^ 2) +
      2 * ((List.range 11).map fun j =>
        g23Shell (r * (a ^ 2 + ((j + 1 : ℕ) : ZMod 23) ^ 2)) *
        g23Shell (r * ((a + 1) ^ 2 + ((j + 1 : ℕ) : ZMod 23) ^ 2))).sum := by
    intro a
    have h := sum_zmod23_sq_fold
      (fun t => g23Shell (r * (a ^ 2 + t)) * g23Shell (r * ((a + 1) ^ 2 + t)))
    simpa only [add_zero] using h
  rw [Finset.sum_congr rfl (fun a _ => hfold a), sum_zmod23_eq_range]
  change _ = conv23Nat rn
  unfold conv23Nat
  congr 1
  refine List.map_congr_left fun a _ => ?_
  have hshell_nat : ∀ m : Nat, g23Shell (m : ZMod 23) = g23Table (m % 23) := by
    intro m; simp [g23Shell, ZMod.val_natCast]
  have hterm1 : g23Shell (r * (a : ZMod 23) ^ 2) = g23Table ((rn * ((a * a) % 23)) % 23) := by
    rw [← hr_cast, sq]
    have heq : (rn : ZMod 23) * ((a : ZMod 23) * (a : ZMod 23)) =
        ((rn * ((a * a) % 23) : ℕ) : ZMod 23) := by
      rw [Nat.cast_mul, ZMod.natCast_mod, Nat.cast_mul]
    rw [heq, hshell_nat]
  have hterm2 : g23Shell (r * ((a : ZMod 23) + 1) ^ 2) =
      g23Table ((rn * (((a + 1) % 23) * ((a + 1) % 23) % 23)) % 23) := by
    rw [← hr_cast, sq]
    have heq : (rn : ZMod 23) * (((a : ZMod 23) + 1) * ((a : ZMod 23) + 1)) =
        ((rn * (((a + 1) % 23) * ((a + 1) % 23) % 23) : ℕ) : ZMod 23) := by
      rw [Nat.cast_mul, ZMod.natCast_mod, Nat.cast_mul, ZMod.natCast_mod, Nat.cast_add, Nat.cast_one]
    rw [heq, hshell_nat]
  rw [hterm1, hterm2]
  congr 1; congr 1; congr 1
  refine List.map_congr_left fun j _ => ?_
  have hb1 : g23Shell (r * ((a : ZMod 23) ^ 2 + ((j + 1 : ℕ) : ZMod 23) ^ 2)) =
      g23Table ((rn * ((a * a) % 23 + ((j + 1) * (j + 1)) % 23)) % 23) := by
    rw [← hr_cast, sq, sq]
    have heq : (rn : ZMod 23) * ((a : ZMod 23) * (a : ZMod 23) +
          ((j + 1 : ℕ) : ZMod 23) * ((j + 1 : ℕ) : ZMod 23)) =
        ((rn * ((a * a) % 23 + ((j + 1) * (j + 1)) % 23) : ℕ) : ZMod 23) := by
      simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_one, ZMod.natCast_mod]
    rw [heq, hshell_nat]
  have hb2 : g23Shell (r * (((a : ZMod 23) + 1) ^ 2 + ((j + 1 : ℕ) : ZMod 23) ^ 2)) =
      g23Table ((rn * ((((a + 1) % 23) * ((a + 1) % 23)) % 23 + ((j + 1) * (j + 1)) % 23)) % 23) := by
    rw [← hr_cast, sq, sq]
    have heq : (rn : ZMod 23) * (((a : ZMod 23) + 1) * ((a : ZMod 23) + 1) +
          ((j + 1 : ℕ) : ZMod 23) * ((j + 1 : ℕ) : ZMod 23)) =
        ((rn * ((((a + 1) % 23) * ((a + 1) % 23)) % 23 + ((j + 1) * (j + 1)) % 23) : ℕ) : ZMod 23) := by
      simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_one, ZMod.natCast_mod]
    rw [heq, hshell_nat]
  rw [hb1, hb2]

theorem conv23Nat_chunk_0 : ∀ r ∈ List.range' 2 3, conv23Nat r ≤ 185813 := by
  decide
theorem conv23Nat_chunk_1 : ∀ r ∈ List.range' 5 3, conv23Nat r ≤ 185813 := by
  decide
theorem conv23Nat_chunk_2 : ∀ r ∈ List.range' 8 3, conv23Nat r ≤ 185813 := by
  decide
theorem conv23Nat_chunk_3 : ∀ r ∈ List.range' 11 3, conv23Nat r ≤ 185813 := by
  decide
theorem conv23Nat_chunk_4 : ∀ r ∈ List.range' 14 3, conv23Nat r ≤ 185813 := by
  decide
theorem conv23Nat_chunk_5 : ∀ r ∈ List.range' 17 3, conv23Nat r ≤ 185813 := by
  decide
theorem conv23Nat_chunk_6 : ∀ r ∈ List.range' 20 3, conv23Nat r ≤ 185813 := by
  decide
theorem conv23Nat_le_185813 (r : Nat) (hr1 : 2 ≤ r) (hr2 : r < 23) : conv23Nat r ≤ 185813 :=
  if hc0 : r < 5 then conv23Nat_chunk_0 r (List.mem_range'.mpr ⟨r - 2, by omega, by omega⟩)
  else if hc1 : r < 8 then conv23Nat_chunk_1 r (List.mem_range'.mpr ⟨r - 5, by omega, by omega⟩)
  else if hc2 : r < 11 then conv23Nat_chunk_2 r (List.mem_range'.mpr ⟨r - 8, by omega, by omega⟩)
  else if hc3 : r < 14 then conv23Nat_chunk_3 r (List.mem_range'.mpr ⟨r - 11, by omega, by omega⟩)
  else if hc4 : r < 17 then conv23Nat_chunk_4 r (List.mem_range'.mpr ⟨r - 14, by omega, by omega⟩)
  else if hc5 : r < 20 then conv23Nat_chunk_5 r (List.mem_range'.mpr ⟨r - 17, by omega, by omega⟩)
  else conv23Nat_chunk_6 r (List.mem_range'.mpr ⟨r - 20, by omega, by omega⟩)

theorem conv23_le_185813 (z : ZMod 23 × ZMod 23) (h0 : norm23 z ≠ 0) (h1 : norm23 z ≠ 1) :
    conv23 z ≤ 185813 := by
  rw [conv23_eq_conv23Nat z h0]
  have hlt : (norm23 z).val < 23 := ZMod.val_lt _
  have hne0 : (norm23 z).val ≠ 0 := fun hv => h0 (by
    rw [← ZMod.natCast_zmod_val (norm23 z), hv]; rfl)
  have hne1 : (norm23 z).val ≠ 1 := fun hv => h1 (by
    rw [← ZMod.natCast_zmod_val (norm23 z), hv]; rfl)
  exact conv23Nat_le_185813 (norm23 z).val (by omega) hlt

theorem ud23_alpha_le_131 (I : Finset (ZMod 23 × ZMod 23)) (hI : IsIndepSet UD23 I) :
    I.card ≤ 131 := by
  by_cases hk0 : I.card = 0
  · omega
  let h : (ZMod 23 × ZMod 23) → ℤ := fun x => ∑ u ∈ I, g23 (x - u)
  have hsum_h : ∑ x : ZMod 23 × ZMod 23, h x = (I.card : ℤ) * 282693 := by
    calc ∑ x : ZMod 23 × ZMod 23, ∑ u ∈ I, g23 (x - u)
        = ∑ u ∈ I, ∑ x : ZMod 23 × ZMod 23, g23 (x - u) := Finset.sum_comm
      _ = ∑ _u ∈ I, (282693 : ℤ) := by
          refine Finset.sum_congr rfl fun u _ => ?_
          have hshift : ∑ x : ZMod 23 × ZMod 23, g23 (x - u) =
              ∑ x : ZMod 23 × ZMod 23, g23 x := by
            refine Fintype.sum_bijective (fun x => x - u) ?_ _ _ (fun _ => rfl)
            exact ⟨sub_left_injective, fun y => ⟨y + u, by ext <;> simp⟩⟩
          rw [hshift, sum_g23]
      _ = (I.card : ℤ) * 282693 := by simp
  have hcs : (∑ x : ZMod 23 × ZMod 23, h x) ^ 2 ≤
      529 * ∑ x : ZMod 23 × ZMod 23, (h x) ^ 2 := by
    have hnonneg : (0 : ℤ) ≤
        ∑ x : ZMod 23 × ZMod 23, ∑ y : ZMod 23 × ZMod 23, (h x - h y) ^ 2 :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hexpand :
        ∑ x : ZMod 23 × ZMod 23, ∑ y : ZMod 23 × ZMod 23, (h x - h y) ^ 2 =
        2 * (529 * ∑ x : ZMod 23 × ZMod 23, (h x) ^ 2 -
          (∑ x : ZMod 23 × ZMod 23, h x) ^ 2) := by
      have hcard : (Fintype.card (ZMod 23 × ZMod 23) : ℤ) = 529 := by
        simp [Fintype.card_prod, ZMod.card]
      have h1 : ∀ x y : ZMod 23 × ZMod 23,
          (h x - h y) ^ 2 = (h x) ^ 2 + (h y) ^ 2 - 2 * (h x * h y) := fun x y => by ring
      simp_rw [h1, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
        Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.sum_mul, hcard]
      rw [← Finset.mul_sum]
      ring
    linarith
  have hquad : ∑ x : ZMod 23 × ZMod 23, (h x) ^ 2 =
      ∑ u ∈ I, ∑ v ∈ I, conv23 (u - v) := by
    have hsq : ∀ x : ZMod 23 × ZMod 23,
        (h x) ^ 2 = ∑ u ∈ I, ∑ v ∈ I, g23 (x - u) * g23 (x - v) := by
      intro x
      simp only [h, sq, Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_comm
    simp_rw [hsq]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ => ?_
    unfold conv23
    have hshift : ∑ x : ZMod 23 × ZMod 23, g23 (x - u) * g23 (x - v) =
        ∑ w : ZMod 23 × ZMod 23, g23 w * g23 (w + (u - v)) := by
      refine Fintype.sum_bijective (fun x => x - u)
        ⟨sub_left_injective, fun y => ⟨y + u, by ext <;> simp⟩⟩ _ _ ?_
      intro x
      have heq : x - v = (x - u) + (u - v) := by ext <;> simp
      rw [heq]
    exact hshift
  have hub : ∑ u ∈ I, ∑ v ∈ I, conv23 (u - v) ≤
      (I.card : ℤ) * 19901738169 + (I.card : ℤ) * ((I.card : ℤ) - 1) * 185813 := by
    have hsplit : ∀ u ∈ I,
        ∑ v ∈ I, conv23 (u - v) ≤ 19901738169 + ((I.card : ℤ) - 1) * 185813 := by
      intro u hu
      rw [← Finset.add_sum_erase I (fun v => conv23 (u - v)) hu, sub_self, conv23_zero]
      have hoff : ∑ v ∈ I.erase u, conv23 (u - v) ≤ ((I.erase u).card : ℤ) * 185813 := by
        calc ∑ v ∈ I.erase u, conv23 (u - v)
            ≤ ∑ _v ∈ I.erase u, (185813 : ℤ) := by
              refine Finset.sum_le_sum fun v hv => ?_
              have hne : v ≠ u := (mem_erase.mp hv).1
              have hvI : v ∈ I := (mem_erase.mp hv).2
              have h0 : norm23 (u - v) ≠ 0 := by
                intro h
                exact hne (sub_eq_zero.mp ((norm23_eq_zero_iff (u - v)).mp h)).symm
              have h1 : norm23 (u - v) ≠ 1 := fun h => hI hu hvI h
              exact conv23_le_185813 (u - v) h0 h1
          _ = ((I.erase u).card : ℤ) * 185813 := by simp
      have hcard_er : ((I.erase u).card : ℤ) = (I.card : ℤ) - 1 := by
        rw [Finset.card_erase_of_mem hu]
        have hpos : 1 ≤ I.card := Finset.card_pos.mpr ⟨u, hu⟩
        omega
      linarith
    calc ∑ u ∈ I, ∑ v ∈ I, conv23 (u - v)
        ≤ ∑ _u ∈ I, (19901738169 + ((I.card : ℤ) - 1) * 185813) := Finset.sum_le_sum hsplit
      _ = (I.card : ℤ) * 19901738169 + (I.card : ℤ) * ((I.card : ℤ) - 1) * 185813 := by
          simp; ring
  have hcomb : ((I.card : ℤ) * 282693) ^ 2 ≤
      529 * ((I.card : ℤ) * 19901738169 + (I.card : ℤ) * ((I.card : ℤ) - 1) * 185813) := by
    rw [← hsum_h, ← hquad] at *
    linarith
  have hk_pos : (0 : ℤ) < (I.card : ℤ) := by omega
  have hle : (I.card : ℤ) ≤ 131 := by
    by_contra hgt
    have hge : (132 : ℤ) ≤ (I.card : ℤ) := by omega
    nlinarith [mul_le_mul_of_nonneg_left hge (le_of_lt hk_pos)]
  omega

theorem ud23_chi_f_ge_529_131 (fc : FractionalColoring UD23) :
    (529 : ℚ) / 131 ≤ fc.totalWeight := by
  have hd := fractional_weak_duality fc (FractionalClique.ofUniformAlpha 131 (by decide) ud23_alpha_le_131)
  rw [FractionalClique.ofUniformAlpha_totalWeight] at hd
  have hcard : Fintype.card (ZMod 23 × ZMod 23) = 529 := by
    simp [Fintype.card_prod, ZMod.card]
  rw [hcard] at hd
  exact_mod_cast hd

theorem ud23_exceeds_four : (4 : ℚ) < 529 / 131 := by norm_num

end FiniteFieldUD23

/-! ## Unit-Distance Graph `UD(𝔽_31²)` (`961` vertices, `32`-regular, `α ≤ 240`) -/

section FiniteFieldUD31

local instance instFactPrime31_FFP : Fact (Nat.Prime 31) := ⟨by decide⟩

/-- Squared Euclidean norm `x^2 + y^2` in `𝔽_31²`. -/
def norm31 (u : ZMod 31 × ZMod 31) : ZMod 31 :=
  u.1 ^ 2 + u.2 ^ 2

/-- Complex multiplication in `𝔽_31[i] ≅ 𝔽_31²`. -/
def cmul31 (u v : ZMod 31 × ZMod 31) : ZMod 31 × ZMod 31 :=
  (u.1 * v.1 - u.2 * v.2, u.1 * v.2 + u.2 * v.1)

theorem ud31_neg_one_not_sq (a : ZMod 31) : a ^ 2 ≠ -1 := by
  revert a; decide

theorem norm31_neg (u : ZMod 31 × ZMod 31) : norm31 (-u) = norm31 u := by
  simp [norm31]

theorem norm31_cmul (u v : ZMod 31 × ZMod 31) : norm31 (cmul31 u v) = norm31 u * norm31 v := by
  simp only [norm31, cmul31]; ring

theorem cmul31_add (u v w : ZMod 31 × ZMod 31) :
    cmul31 u (v + w) = cmul31 u v + cmul31 u w := by
  ext <;> simp only [cmul31, Prod.fst_add, Prod.snd_add] <;> ring

theorem cmul31_one (u : ZMod 31 × ZMod 31) : cmul31 u (1, 0) = u := by
  ext <;> simp [cmul31]

theorem norm31_eq_zero_iff (u : ZMod 31 × ZMod 31) : norm31 u = 0 ↔ u = 0 := by
  constructor
  · intro h
    rcases u with ⟨x, y⟩
    simp only [norm31] at h
    by_cases hy : y = 0
    · subst hy
      have hx2 : x ^ 2 = 0 := by simpa using h
      have hx : x = 0 := sq_eq_zero_iff.mp hx2
      simp [hx]
    · exfalso
      have hdiv : (x * y⁻¹) ^ 2 = -1 := by
        have hy2 : y ^ 2 ≠ 0 := pow_ne_zero 2 hy
        have h1 : x ^ 2 = -(y ^ 2) := eq_neg_of_add_eq_zero_left h
        calc (x * y⁻¹) ^ 2 = x ^ 2 * (y ^ 2)⁻¹ := by ring
          _ = -(y ^ 2) * (y ^ 2)⁻¹ := by rw [h1]
          _ = -(y ^ 2 * (y ^ 2)⁻¹) := by ring
          _ = -1 := by rw [mul_inv_cancel₀ hy2]
      exact ud31_neg_one_not_sq (x * y⁻¹) hdiv
  · rintro rfl; simp [norm31]

def cinv31 (u : ZMod 31 × ZMod 31) : ZMod 31 × ZMod 31 :=
  (u.1 * (norm31 u)⁻¹, -u.2 * (norm31 u)⁻¹)

theorem norm31_cinv31 (u : ZMod 31 × ZMod 31) (hu : norm31 u ≠ 0) :
    norm31 (cinv31 u) = (norm31 u)⁻¹ := by
  simp only [norm31, cinv31]
  have h1 : (u.1 ^ 2 + u.2 ^ 2) * (norm31 u)⁻¹ = 1 := mul_inv_cancel₀ hu
  calc (u.1 * (norm31 u)⁻¹) ^ 2 + (-u.2 * (norm31 u)⁻¹) ^ 2
      = ((u.1 ^ 2 + u.2 ^ 2) * (norm31 u)⁻¹) * (norm31 u)⁻¹ := by ring
    _ = (norm31 u)⁻¹ := by rw [h1, one_mul]

theorem cmul31_cinv31_left (u v : ZMod 31 × ZMod 31) (hu : norm31 u ≠ 0) :
    cmul31 (cinv31 u) (cmul31 u v) = v := by
  have h1 : (u.1 ^ 2 + u.2 ^ 2) * (norm31 u)⁻¹ = 1 := mul_inv_cancel₀ hu
  ext
  · simp only [cmul31, cinv31]
    calc u.1 * (norm31 u)⁻¹ * (u.1 * v.1 - u.2 * v.2) -
          -u.2 * (norm31 u)⁻¹ * (u.1 * v.2 + u.2 * v.1)
        = ((u.1 ^ 2 + u.2 ^ 2) * (norm31 u)⁻¹) * v.1 := by ring
      _ = v.1 := by rw [h1, one_mul]
  · simp only [cmul31, cinv31]
    calc u.1 * (norm31 u)⁻¹ * (u.1 * v.2 + u.2 * v.1) +
          -u.2 * (norm31 u)⁻¹ * (u.1 * v.1 - u.2 * v.2)
        = ((u.1 ^ 2 + u.2 ^ 2) * (norm31 u)⁻¹) * v.2 := by ring
      _ = v.2 := by rw [h1, one_mul]

theorem cmul31_cinv31_right (u v : ZMod 31 × ZMod 31) (hu : norm31 u ≠ 0) :
    cmul31 u (cmul31 (cinv31 u) v) = v := by
  have h1 : (u.1 ^ 2 + u.2 ^ 2) * (norm31 u)⁻¹ = 1 := mul_inv_cancel₀ hu
  ext
  · simp only [cmul31, cinv31]
    calc u.1 * (u.1 * (norm31 u)⁻¹ * v.1 - -u.2 * (norm31 u)⁻¹ * v.2) -
          u.2 * (u.1 * (norm31 u)⁻¹ * v.2 + -u.2 * (norm31 u)⁻¹ * v.1)
        = ((u.1 ^ 2 + u.2 ^ 2) * (norm31 u)⁻¹) * v.1 := by ring
      _ = v.1 := by rw [h1, one_mul]
  · simp only [cmul31, cinv31]
    calc u.1 * (u.1 * (norm31 u)⁻¹ * v.2 + -u.2 * (norm31 u)⁻¹ * v.1) +
          u.2 * (u.1 * (norm31 u)⁻¹ * v.1 - -u.2 * (norm31 u)⁻¹ * v.2)
        = ((u.1 ^ 2 + u.2 ^ 2) * (norm31 u)⁻¹) * v.2 := by ring
      _ = v.2 := by rw [h1, one_mul]

/-- The `961`-vertex unit-distance graph `UD(𝔽_31²)` on `ZMod 31 × ZMod 31`. -/
def UD31 : SimpleGraph (ZMod 31 × ZMod 31) where
  Adj u v := norm31 (u - v) = 1
  symm := ⟨fun u v h => by
    have : v - u = -(u - v) := by abel
    rw [this, norm31_neg]; exact h⟩
  loopless := ⟨fun u h => by
    simp only [sub_self, norm31, Prod.fst_zero, Prod.snd_zero] at h
    exact absurd h (by decide)⟩

instance instDecidableRelUD31 : DecidableRel UD31.Adj :=
  fun u v => inferInstanceAs (Decidable (norm31 (u - v) = 1))

def ud31TransAut (t : ZMod 31 × ZMod 31) : UD31 ≃g UD31 where
  toFun u := u + t
  invFun u := u - t
  left_inv u := by ext <;> simp
  right_inv u := by ext <;> simp
  map_rel_iff' := by
    intro u v
    change norm31 ((u + t) - (v + t)) = 1 ↔ norm31 (u - v) = 1
    have : (u + t) - (v + t) = u - v := by abel
    rw [this]

theorem ud31_vertex_transitive (u v : ZMod 31 × ZMod 31) :
    ∃ φ : UD31 ≃g UD31, φ u = v :=
  ⟨ud31TransAut (v - u), by change u + (v - u) = v; abel⟩

def normShellRep31 (r : ZMod 31) : ZMod 31 × ZMod 31 :=
  match r.val with
  | 1 => (0, 1)
  | 2 => (0, 8)
  | 3 => (1, 8)
  | 4 => (0, 2)
  | 5 => (0, 6)
  | 6 => (1, 6)
  | 7 => (0, 10)
  | 8 => (0, 15)
  | 9 => (0, 3)
  | 10 => (0, 14)
  | 11 => (1, 14)
  | 12 => (2, 15)
  | 13 => (2, 3)
  | 14 => (0, 13)
  | 15 => (1, 13)
  | 16 => (0, 4)
  | 17 => (1, 4)
  | 18 => (0, 7)
  | 19 => (0, 9)
  | 20 => (0, 12)
  | 21 => (1, 12)
  | 22 => (2, 7)
  | 23 => (2, 9)
  | 24 => (2, 12)
  | 25 => (0, 5)
  | 26 => (1, 5)
  | 27 => (3, 7)
  | 28 => (0, 11)
  | 29 => (1, 11)
  | 30 => (4, 13)
  | _ => (0, 0)

theorem norm31_normShellRep31 (r : ZMod 31) (hr : r ≠ 0) : norm31 (normShellRep31 r) = r := by
  revert hr; revert r; decide

theorem ud31_shell_card (r : ZMod 31) (hr : r ≠ 0) :
    (Finset.univ.filter fun u : ZMod 31 × ZMod 31 => norm31 u = r).card = 32 := by
  have hbij : ∀ s : ZMod 31, s ≠ 0 →
      (Finset.univ.filter fun u : ZMod 31 × ZMod 31 => norm31 u = s).card =
      (Finset.univ.filter fun u : ZMod 31 × ZMod 31 => norm31 u = 1).card := by
    intro s hs
    let q := normShellRep31 s
    have hq : norm31 q = s := norm31_normShellRep31 s hs
    have hq0 : norm31 q ≠ 0 := hq.symm ▸ hs
    refine Finset.card_bij (fun u _ => cmul31 (cinv31 q) u) ?_ ?_ ?_
    · intro u hu
      rw [mem_filter] at hu ⊢
      refine ⟨mem_univ _, ?_⟩
      rw [norm31_cmul, norm31_cinv31 q hq0, hq, hu.2, inv_mul_cancel₀ hs]
    · intro u₁ _ u₂ _ heq
      have := congrArg (cmul31 q) heq
      rwa [cmul31_cinv31_right q u₁ hq0, cmul31_cinv31_right q u₂ hq0] at this
    · intro u hu
      rw [mem_filter] at hu
      refine ⟨cmul31 q u, mem_filter.mpr ⟨mem_univ _, ?_⟩, cmul31_cinv31_left q u hq0⟩
      rw [norm31_cmul, hq, hu.2, mul_one]
  have hzero : (Finset.univ.filter fun u : ZMod 31 × ZMod 31 => norm31 u = 0).card = 1 := by
    have heq : (Finset.univ.filter fun u : ZMod 31 × ZMod 31 => norm31 u = 0) =
        {(0 : ZMod 31 × ZMod 31)} := by
      ext u; simp [norm31_eq_zero_iff]
    rw [heq, card_singleton]
  have hpart :
      ∑ s : ZMod 31, (Finset.univ.filter fun u : ZMod 31 × ZMod 31 => norm31 u = s).card =
        Fintype.card (ZMod 31 × ZMod 31) := by
    rw [← Finset.card_eq_sum_card_fiberwise (f := norm31) (s := Finset.univ) (t := Finset.univ)
      (fun _ _ => mem_univ _), Finset.card_univ]
  have hcard : Fintype.card (ZMod 31 × ZMod 31) = 961 := by
    simp [Fintype.card_prod, ZMod.card]
  rw [hcard, ← Finset.add_sum_erase _ _ (mem_univ (0 : ZMod 31)), hzero] at hpart
  have hsum_eq :
      ∑ s ∈ Finset.univ.erase (0 : ZMod 31),
        (Finset.univ.filter fun u : ZMod 31 × ZMod 31 => norm31 u = s).card =
      30 * (Finset.univ.filter fun u : ZMod 31 × ZMod 31 => norm31 u = 1).card := by
    rw [Finset.sum_congr rfl fun s hs => hbij s (mem_erase.mp hs).1, Finset.sum_const, smul_eq_mul]
    have hpm1 : (Finset.univ.erase (0 : ZMod 31)).card = 30 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card]
    rw [hpm1]
  rw [hsum_eq] at hpart
  have h1 : (Finset.univ.filter fun u : ZMod 31 × ZMod 31 => norm31 u = 1).card = 32 := by omega
  rw [hbij r hr, h1]

theorem ud31_regular (u : ZMod 31 × ZMod 31) : (UD31.neighborFinset u).card = 32 := by
  have hbij : (UD31.neighborFinset u).card =
      (Finset.univ.filter fun q : ZMod 31 × ZMod 31 => norm31 q = 1).card := by
    refine Finset.card_bij (fun v _ => u - v) ?_ ?_ ?_
    · intro v hv
      rw [SimpleGraph.mem_neighborFinset] at hv
      exact mem_filter.mpr ⟨mem_univ _, hv⟩
    · intro v₁ _ v₂ _ heq
      have h := congrArg (fun x => u - x) heq
      simpa using h
    · intro q hq
      rw [mem_filter] at hq
      refine ⟨u - q, ?_, by abel⟩
      rw [SimpleGraph.mem_neighborFinset]
      change norm31 (u - (u - q)) = 1
      have h : u - (u - q) = q := by abel
      rw [h, hq.2]
  rw [hbij]
  exact ud31_shell_card 1 (by decide)

def g31Table (r : Nat) : Int :=
  match r with
  | 0 => 61823
  | 1 => 3596
  | 2 => -149
  | 3 => 185
  | 4 => -182
  | 5 => 161
  | 6 => -175
  | 7 => -322
  | 8 => 215
  | 9 => 60
  | 10 => -252
  | 11 => -233
  | 12 => -99
  | 13 => -248
  | 14 => -70
  | 15 => 138
  | 16 => -175
  | 17 => 113
  | 18 => 82
  | 19 => -266
  | 20 => 105
  | 21 => 152
  | 22 => -60
  | 23 => 56
  | 24 => -111
  | 25 => -190
  | 26 => 268
  | 27 => 93
  | 28 => -162
  | 29 => -355
  | 30 => -23
  | _ => 0

def g31Shell (r : ZMod 31) : Int := g31Table r.val

def g31 (u : ZMod 31 × ZMod 31) : Int := g31Shell (norm31 u)

theorem sum_zmod31_eq_range (F : ZMod 31 → Int) :
    ∑ a : ZMod 31, F a = ((List.range 31).map fun n : Nat => F (n : ZMod 31)).sum := by
  have hbij : ∑ a : ZMod 31, F a = ∑ x : Fin 31, F (x.val : ZMod 31) := by
    refine (Fintype.sum_bijective (fun x : Fin 31 => (x.val : ZMod 31)) ?_ _ _ (fun _ => rfl)).symm
    refine ⟨?_, ?_⟩
    · intro x y h
      apply Fin.ext
      have := congrArg ZMod.val h
      rwa [ZMod.val_natCast_of_lt x.isLt, ZMod.val_natCast_of_lt y.isLt] at this
    · intro a
      exact ⟨⟨a.val, a.val_lt⟩, ZMod.natCast_zmod_val a⟩
  rw [hbij, Fin.sum_univ_def]
  have hval : (List.finRange 31).map (fun x : Fin 31 => (x.val : ZMod 31)) =
      (List.range 31).map (fun n : Nat => (n : ZMod 31)) := by decide
  have h1 : (List.finRange 31).map (fun x : Fin 31 => F (x.val : ZMod 31)) =
      ((List.finRange 31).map (fun x : Fin 31 => (x.val : ZMod 31))).map F := by
    rw [List.map_map]; rfl
  rw [h1, hval, List.map_map]
  rfl

theorem sum_g31 : ∑ u : ZMod 31 × ZMod 31, g31 u = 130687 := by
  have hfib :
      ∑ u : ZMod 31 × ZMod 31, g31 u =
        ∑ r : ZMod 31, ∑ u ∈ Finset.univ.filter (fun q => norm31 q = r), g31 u := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := norm31) (fun _ _ => mem_univ _)]
  rw [hfib]
  have hterm : ∀ r : ZMod 31,
      ∑ u ∈ Finset.univ.filter (fun q : ZMod 31 × ZMod 31 => norm31 q = r), g31 u =
      if r = 0 then g31Shell 0 else 32 * g31Shell r := by
    intro r
    by_cases hr : r = 0
    · subst hr
      have heq : (Finset.univ.filter fun q : ZMod 31 × ZMod 31 => norm31 q = 0) = {0} := by
        ext q; simp [norm31_eq_zero_iff]
      simp only [↓reduceIte, heq, Finset.sum_singleton, g31, (norm31_eq_zero_iff 0).mpr rfl]
    · simp only [hr, ↓reduceIte]
      have hconst :
          ∑ u ∈ Finset.univ.filter (fun q : ZMod 31 × ZMod 31 => norm31 q = r), g31 u =
          ∑ _u ∈ Finset.univ.filter (fun q : ZMod 31 × ZMod 31 => norm31 q = r), g31Shell r :=
        Finset.sum_congr rfl fun u hu => by simp [g31, (mem_filter.mp hu).2]
      rw [hconst, Finset.sum_const, ud31_shell_card r hr, nsmul_eq_mul]
      simp only [Nat.cast_ofNat]
  rw [Finset.sum_congr rfl (fun r _ => hterm r), sum_zmod31_eq_range]
  decide

def conv31 (z : ZMod 31 × ZMod 31) : Int :=
  ∑ u : ZMod 31 × ZMod 31, g31 u * g31 (u + z)

theorem conv31_zero : conv31 0 = 4266476737 := by
  unfold conv31
  simp only [add_zero]
  have hfib :
      ∑ u : ZMod 31 × ZMod 31, g31 u * g31 u =
        ∑ r : ZMod 31, ∑ u ∈ Finset.univ.filter (fun q => norm31 q = r), g31 u * g31 u := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := norm31) (fun _ _ => mem_univ _)]
  rw [hfib]
  have hterm : ∀ r : ZMod 31,
      ∑ u ∈ Finset.univ.filter (fun q : ZMod 31 × ZMod 31 => norm31 q = r), g31 u * g31 u =
      if r = 0 then g31Shell 0 * g31Shell 0 else 32 * (g31Shell r * g31Shell r) := by
    intro r
    by_cases hr : r = 0
    · subst hr
      have heq : (Finset.univ.filter fun q : ZMod 31 × ZMod 31 => norm31 q = 0) = {0} := by
        ext q; simp [norm31_eq_zero_iff]
      simp only [↓reduceIte, heq, Finset.sum_singleton, g31, (norm31_eq_zero_iff 0).mpr rfl]
    · simp only [hr, ↓reduceIte]
      have hconst :
          ∑ u ∈ Finset.univ.filter (fun q : ZMod 31 × ZMod 31 => norm31 q = r), g31 u * g31 u =
          ∑ _u ∈ Finset.univ.filter (fun q : ZMod 31 × ZMod 31 => norm31 q = r),
            g31Shell r * g31Shell r :=
        Finset.sum_congr rfl fun u hu => by simp [g31, (mem_filter.mp hu).2]
      rw [hconst, Finset.sum_const, ud31_shell_card r hr, nsmul_eq_mul]
      simp only [Nat.cast_ofNat]
  rw [Finset.sum_congr rfl (fun r _ => hterm r), sum_zmod31_eq_range]
  decide

def conv31Nat (r : Nat) : Int :=
  ((List.range 31).map fun a =>
    let a1 := (a + 1) % 31
    let s0 := (a * a) % 31
    let t0 := (a1 * a1) % 31
    g31Table ((r * s0) % 31) * g31Table ((r * t0) % 31) +
    2 * ((List.range 15).map fun j =>
      let b := j + 1
      let b2 := (b * b) % 31
      g31Table ((r * (s0 + b2)) % 31) * g31Table ((r * (t0 + b2)) % 31)).sum).sum

theorem sum_zmod31_sq_fold (f : ZMod 31 → Int) :
    ∑ b : ZMod 31, f (b ^ 2) =
      f 0 + 2 * ((List.range 15).map fun j => f (((j + 1 : ℕ) : ZMod 31) ^ 2)).sum := by
  rw [sum_zmod31_eq_range (fun b => f (b ^ 2))]
  have h16 : (((16 : ℕ) : ZMod 31) ^ 2) = ((15 : ℕ) : ZMod 31) ^ 2 := by decide
  have h17 : (((17 : ℕ) : ZMod 31) ^ 2) = ((14 : ℕ) : ZMod 31) ^ 2 := by decide
  have h18 : (((18 : ℕ) : ZMod 31) ^ 2) = ((13 : ℕ) : ZMod 31) ^ 2 := by decide
  have h19 : (((19 : ℕ) : ZMod 31) ^ 2) = ((12 : ℕ) : ZMod 31) ^ 2 := by decide
  have h20 : (((20 : ℕ) : ZMod 31) ^ 2) = ((11 : ℕ) : ZMod 31) ^ 2 := by decide
  have h21 : (((21 : ℕ) : ZMod 31) ^ 2) = ((10 : ℕ) : ZMod 31) ^ 2 := by decide
  have h22 : (((22 : ℕ) : ZMod 31) ^ 2) = ((9 : ℕ) : ZMod 31) ^ 2 := by decide
  have h23 : (((23 : ℕ) : ZMod 31) ^ 2) = ((8 : ℕ) : ZMod 31) ^ 2 := by decide
  have h24 : (((24 : ℕ) : ZMod 31) ^ 2) = ((7 : ℕ) : ZMod 31) ^ 2 := by decide
  have h25 : (((25 : ℕ) : ZMod 31) ^ 2) = ((6 : ℕ) : ZMod 31) ^ 2 := by decide
  have h26 : (((26 : ℕ) : ZMod 31) ^ 2) = ((5 : ℕ) : ZMod 31) ^ 2 := by decide
  have h27 : (((27 : ℕ) : ZMod 31) ^ 2) = ((4 : ℕ) : ZMod 31) ^ 2 := by decide
  have h28 : (((28 : ℕ) : ZMod 31) ^ 2) = ((3 : ℕ) : ZMod 31) ^ 2 := by decide
  have h29 : (((29 : ℕ) : ZMod 31) ^ 2) = ((2 : ℕ) : ZMod 31) ^ 2 := by decide
  have h30 : (((30 : ℕ) : ZMod 31) ^ 2) = ((1 : ℕ) : ZMod 31) ^ 2 := by decide
  have h0 : (((0 : ℕ) : ZMod 31) ^ 2) = 0 := by decide
  simp only [List.range_succ, List.range_zero, List.map_append, List.map_cons, List.map_nil,
    List.sum_append, List.sum_cons, List.sum_nil, add_zero, zero_add]
  rw [h0, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30]
  ring

theorem conv31_eq_conv31Nat (z : ZMod 31 × ZMod 31) (hz : norm31 z ≠ 0) :
    conv31 z = conv31Nat (norm31 z).val := by
  unfold conv31
  have hreidx :
      ∑ u : ZMod 31 × ZMod 31, g31 u * g31 (u + z) =
      ∑ v : ZMod 31 × ZMod 31, g31 (cmul31 z v) * g31 (cmul31 z v + z) := by
    refine (Fintype.sum_bijective (cmul31 z) ?_ _ _ (fun _ => rfl)).symm
    refine ⟨?_, ?_⟩
    · intro v₁ v₂ h
      have := congrArg (cmul31 (cinv31 z)) h
      rwa [cmul31_cinv31_left z v₁ hz, cmul31_cinv31_left z v₂ hz] at this
    · intro u
      exact ⟨cmul31 (cinv31 z) u, cmul31_cinv31_right z u hz⟩
  rw [hreidx]
  have hsimpl :
      ∑ v : ZMod 31 × ZMod 31, g31 (cmul31 z v) * g31 (cmul31 z v + z) =
      ∑ a : ZMod 31, ∑ b : ZMod 31,
        g31Shell (norm31 z * (a ^ 2 + b ^ 2)) * g31Shell (norm31 z * ((a + 1) ^ 2 + b ^ 2)) := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    have hadd : cmul31 z (a, b) + z = cmul31 z (a + 1, b) := by
      have h1 : cmul31 z (a + 1, b) = cmul31 z ((a, b) + (1, 0)) := by
        congr 1; ext <;> simp
      rw [h1, cmul31_add, cmul31_one]
    rw [hadd, g31, g31, norm31_cmul, norm31_cmul]
    simp [norm31]
  rw [hsimpl]
  set r := norm31 z
  let rn : Nat := r.val
  have hr_cast : (rn : ZMod 31) = r := ZMod.natCast_zmod_val r
  have hfold : ∀ a : ZMod 31,
      ∑ b : ZMod 31,
        g31Shell (r * (a ^ 2 + b ^ 2)) * g31Shell (r * ((a + 1) ^ 2 + b ^ 2)) =
      g31Shell (r * a ^ 2) * g31Shell (r * (a + 1) ^ 2) +
      2 * ((List.range 15).map fun j =>
        g31Shell (r * (a ^ 2 + ((j + 1 : ℕ) : ZMod 31) ^ 2)) *
        g31Shell (r * ((a + 1) ^ 2 + ((j + 1 : ℕ) : ZMod 31) ^ 2))).sum := by
    intro a
    have h := sum_zmod31_sq_fold
      (fun t => g31Shell (r * (a ^ 2 + t)) * g31Shell (r * ((a + 1) ^ 2 + t)))
    simpa only [add_zero] using h
  rw [Finset.sum_congr rfl (fun a _ => hfold a), sum_zmod31_eq_range]
  change _ = conv31Nat rn
  unfold conv31Nat
  congr 1
  refine List.map_congr_left fun a _ => ?_
  have hshell_nat : ∀ m : Nat, g31Shell (m : ZMod 31) = g31Table (m % 31) := by
    intro m; simp [g31Shell, ZMod.val_natCast]
  have hterm1 : g31Shell (r * (a : ZMod 31) ^ 2) = g31Table ((rn * ((a * a) % 31)) % 31) := by
    rw [← hr_cast, sq]
    have heq : (rn : ZMod 31) * ((a : ZMod 31) * (a : ZMod 31)) =
        ((rn * ((a * a) % 31) : ℕ) : ZMod 31) := by
      rw [Nat.cast_mul, ZMod.natCast_mod, Nat.cast_mul]
    rw [heq, hshell_nat]
  have hterm2 : g31Shell (r * ((a : ZMod 31) + 1) ^ 2) =
      g31Table ((rn * (((a + 1) % 31) * ((a + 1) % 31) % 31)) % 31) := by
    rw [← hr_cast, sq]
    have heq : (rn : ZMod 31) * (((a : ZMod 31) + 1) * ((a : ZMod 31) + 1)) =
        ((rn * (((a + 1) % 31) * ((a + 1) % 31) % 31) : ℕ) : ZMod 31) := by
      rw [Nat.cast_mul, ZMod.natCast_mod, Nat.cast_mul, ZMod.natCast_mod, Nat.cast_add, Nat.cast_one]
    rw [heq, hshell_nat]
  rw [hterm1, hterm2]
  congr 1; congr 1; congr 1
  refine List.map_congr_left fun j _ => ?_
  have hb1 : g31Shell (r * ((a : ZMod 31) ^ 2 + ((j + 1 : ℕ) : ZMod 31) ^ 2)) =
      g31Table ((rn * ((a * a) % 31 + ((j + 1) * (j + 1)) % 31)) % 31) := by
    rw [← hr_cast, sq, sq]
    have heq : (rn : ZMod 31) * ((a : ZMod 31) * (a : ZMod 31) +
          ((j + 1 : ℕ) : ZMod 31) * ((j + 1 : ℕ) : ZMod 31)) =
        ((rn * ((a * a) % 31 + ((j + 1) * (j + 1)) % 31) : ℕ) : ZMod 31) := by
      simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_one, ZMod.natCast_mod]
    rw [heq, hshell_nat]
  have hb2 : g31Shell (r * (((a : ZMod 31) + 1) ^ 2 + ((j + 1 : ℕ) : ZMod 31) ^ 2)) =
      g31Table ((rn * ((((a + 1) % 31) * ((a + 1) % 31)) % 31 + ((j + 1) * (j + 1)) % 31)) % 31) := by
    rw [← hr_cast, sq, sq]
    have heq : (rn : ZMod 31) * (((a : ZMod 31) + 1) * ((a : ZMod 31) + 1) +
          ((j + 1 : ℕ) : ZMod 31) * ((j + 1 : ℕ) : ZMod 31)) =
        ((rn * ((((a + 1) % 31) * ((a + 1) % 31)) % 31 + ((j + 1) * (j + 1)) % 31) : ℕ) : ZMod 31) := by
      simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_one, ZMod.natCast_mod]
    rw [heq, hshell_nat]
  rw [hb1, hb2]

theorem conv31Nat_chunk_0 : ∀ r ∈ List.range' 2 3, conv31Nat r ≤ 68942 := by
  decide
theorem conv31Nat_chunk_1 : ∀ r ∈ List.range' 5 3, conv31Nat r ≤ 68942 := by
  decide
theorem conv31Nat_chunk_2 : ∀ r ∈ List.range' 8 3, conv31Nat r ≤ 68942 := by
  decide
theorem conv31Nat_chunk_3 : ∀ r ∈ List.range' 11 3, conv31Nat r ≤ 68942 := by
  decide
theorem conv31Nat_chunk_4 : ∀ r ∈ List.range' 14 3, conv31Nat r ≤ 68942 := by
  decide
theorem conv31Nat_chunk_5 : ∀ r ∈ List.range' 17 3, conv31Nat r ≤ 68942 := by
  decide
theorem conv31Nat_chunk_6 : ∀ r ∈ List.range' 20 3, conv31Nat r ≤ 68942 := by
  decide
theorem conv31Nat_chunk_7 : ∀ r ∈ List.range' 23 3, conv31Nat r ≤ 68942 := by
  decide
theorem conv31Nat_chunk_8 : ∀ r ∈ List.range' 26 3, conv31Nat r ≤ 68942 := by
  decide
theorem conv31Nat_chunk_9 : ∀ r ∈ List.range' 29 2, conv31Nat r ≤ 68942 := by
  decide
theorem conv31Nat_le_68942 (r : Nat) (hr1 : 2 ≤ r) (hr2 : r < 31) : conv31Nat r ≤ 68942 :=
  if hc0 : r < 5 then conv31Nat_chunk_0 r (List.mem_range'.mpr ⟨r - 2, by omega, by omega⟩)
  else if hc1 : r < 8 then conv31Nat_chunk_1 r (List.mem_range'.mpr ⟨r - 5, by omega, by omega⟩)
  else if hc2 : r < 11 then conv31Nat_chunk_2 r (List.mem_range'.mpr ⟨r - 8, by omega, by omega⟩)
  else if hc3 : r < 14 then conv31Nat_chunk_3 r (List.mem_range'.mpr ⟨r - 11, by omega, by omega⟩)
  else if hc4 : r < 17 then conv31Nat_chunk_4 r (List.mem_range'.mpr ⟨r - 14, by omega, by omega⟩)
  else if hc5 : r < 20 then conv31Nat_chunk_5 r (List.mem_range'.mpr ⟨r - 17, by omega, by omega⟩)
  else if hc6 : r < 23 then conv31Nat_chunk_6 r (List.mem_range'.mpr ⟨r - 20, by omega, by omega⟩)
  else if hc7 : r < 26 then conv31Nat_chunk_7 r (List.mem_range'.mpr ⟨r - 23, by omega, by omega⟩)
  else if hc8 : r < 29 then conv31Nat_chunk_8 r (List.mem_range'.mpr ⟨r - 26, by omega, by omega⟩)
  else conv31Nat_chunk_9 r (List.mem_range'.mpr ⟨r - 29, by omega, by omega⟩)

theorem conv31_le_68942 (z : ZMod 31 × ZMod 31) (h0 : norm31 z ≠ 0) (h1 : norm31 z ≠ 1) :
    conv31 z ≤ 68942 := by
  rw [conv31_eq_conv31Nat z h0]
  have hlt : (norm31 z).val < 31 := ZMod.val_lt _
  have hne0 : (norm31 z).val ≠ 0 := fun hv => h0 (by
    rw [← ZMod.natCast_zmod_val (norm31 z), hv]; rfl)
  have hne1 : (norm31 z).val ≠ 1 := fun hv => h1 (by
    rw [← ZMod.natCast_zmod_val (norm31 z), hv]; rfl)
  exact conv31Nat_le_68942 (norm31 z).val (by omega) hlt

theorem ud31_alpha_le_240 (I : Finset (ZMod 31 × ZMod 31)) (hI : IsIndepSet UD31 I) :
    I.card ≤ 240 := by
  by_cases hk0 : I.card = 0
  · omega
  let h : (ZMod 31 × ZMod 31) → ℤ := fun x => ∑ u ∈ I, g31 (x - u)
  have hsum_h : ∑ x : ZMod 31 × ZMod 31, h x = (I.card : ℤ) * 130687 := by
    calc ∑ x : ZMod 31 × ZMod 31, ∑ u ∈ I, g31 (x - u)
        = ∑ u ∈ I, ∑ x : ZMod 31 × ZMod 31, g31 (x - u) := Finset.sum_comm
      _ = ∑ _u ∈ I, (130687 : ℤ) := by
          refine Finset.sum_congr rfl fun u _ => ?_
          have hshift : ∑ x : ZMod 31 × ZMod 31, g31 (x - u) =
              ∑ x : ZMod 31 × ZMod 31, g31 x := by
            refine Fintype.sum_bijective (fun x => x - u) ?_ _ _ (fun _ => rfl)
            exact ⟨sub_left_injective, fun y => ⟨y + u, by ext <;> simp⟩⟩
          rw [hshift, sum_g31]
      _ = (I.card : ℤ) * 130687 := by simp
  have hcs : (∑ x : ZMod 31 × ZMod 31, h x) ^ 2 ≤
      961 * ∑ x : ZMod 31 × ZMod 31, (h x) ^ 2 := by
    have hnonneg : (0 : ℤ) ≤
        ∑ x : ZMod 31 × ZMod 31, ∑ y : ZMod 31 × ZMod 31, (h x - h y) ^ 2 :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hexpand :
        ∑ x : ZMod 31 × ZMod 31, ∑ y : ZMod 31 × ZMod 31, (h x - h y) ^ 2 =
        2 * (961 * ∑ x : ZMod 31 × ZMod 31, (h x) ^ 2 -
          (∑ x : ZMod 31 × ZMod 31, h x) ^ 2) := by
      have hcard : (Fintype.card (ZMod 31 × ZMod 31) : ℤ) = 961 := by
        simp [Fintype.card_prod, ZMod.card]
      have h1 : ∀ x y : ZMod 31 × ZMod 31,
          (h x - h y) ^ 2 = (h x) ^ 2 + (h y) ^ 2 - 2 * (h x * h y) := fun x y => by ring
      simp_rw [h1, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
        Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.sum_mul, hcard]
      rw [← Finset.mul_sum]
      ring
    linarith
  have hquad : ∑ x : ZMod 31 × ZMod 31, (h x) ^ 2 =
      ∑ u ∈ I, ∑ v ∈ I, conv31 (u - v) := by
    have hsq : ∀ x : ZMod 31 × ZMod 31,
        (h x) ^ 2 = ∑ u ∈ I, ∑ v ∈ I, g31 (x - u) * g31 (x - v) := by
      intro x
      simp only [h, sq, Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_comm
    simp_rw [hsq]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ => ?_
    unfold conv31
    have hshift : ∑ x : ZMod 31 × ZMod 31, g31 (x - u) * g31 (x - v) =
        ∑ w : ZMod 31 × ZMod 31, g31 w * g31 (w + (u - v)) := by
      refine Fintype.sum_bijective (fun x => x - u)
        ⟨sub_left_injective, fun y => ⟨y + u, by ext <;> simp⟩⟩ _ _ ?_
      intro x
      have heq : x - v = (x - u) + (u - v) := by ext <;> simp
      rw [heq]
    exact hshift
  have hub : ∑ u ∈ I, ∑ v ∈ I, conv31 (u - v) ≤
      (I.card : ℤ) * 4266476737 + (I.card : ℤ) * ((I.card : ℤ) - 1) * 68942 := by
    have hsplit : ∀ u ∈ I,
        ∑ v ∈ I, conv31 (u - v) ≤ 4266476737 + ((I.card : ℤ) - 1) * 68942 := by
      intro u hu
      rw [← Finset.add_sum_erase I (fun v => conv31 (u - v)) hu, sub_self, conv31_zero]
      have hoff : ∑ v ∈ I.erase u, conv31 (u - v) ≤ ((I.erase u).card : ℤ) * 68942 := by
        calc ∑ v ∈ I.erase u, conv31 (u - v)
            ≤ ∑ _v ∈ I.erase u, (68942 : ℤ) := by
              refine Finset.sum_le_sum fun v hv => ?_
              have hne : v ≠ u := (mem_erase.mp hv).1
              have hvI : v ∈ I := (mem_erase.mp hv).2
              have h0 : norm31 (u - v) ≠ 0 := by
                intro h
                exact hne (sub_eq_zero.mp ((norm31_eq_zero_iff (u - v)).mp h)).symm
              have h1 : norm31 (u - v) ≠ 1 := fun h => hI hu hvI h
              exact conv31_le_68942 (u - v) h0 h1
          _ = ((I.erase u).card : ℤ) * 68942 := by simp
      have hcard_er : ((I.erase u).card : ℤ) = (I.card : ℤ) - 1 := by
        rw [Finset.card_erase_of_mem hu]
        have hpos : 1 ≤ I.card := Finset.card_pos.mpr ⟨u, hu⟩
        omega
      linarith
    calc ∑ u ∈ I, ∑ v ∈ I, conv31 (u - v)
        ≤ ∑ _u ∈ I, (4266476737 + ((I.card : ℤ) - 1) * 68942) := Finset.sum_le_sum hsplit
      _ = (I.card : ℤ) * 4266476737 + (I.card : ℤ) * ((I.card : ℤ) - 1) * 68942 := by
          simp; ring
  have hcomb : ((I.card : ℤ) * 130687) ^ 2 ≤
      961 * ((I.card : ℤ) * 4266476737 + (I.card : ℤ) * ((I.card : ℤ) - 1) * 68942) := by
    rw [← hsum_h, ← hquad] at *
    linarith
  have hk_pos : (0 : ℤ) < (I.card : ℤ) := by omega
  have hle : (I.card : ℤ) ≤ 240 := by
    by_contra hgt
    have hge : (241 : ℤ) ≤ (I.card : ℤ) := by omega
    nlinarith [mul_le_mul_of_nonneg_left hge (le_of_lt hk_pos)]
  omega

theorem ud31_chi_f_ge_961_240 (fc : FractionalColoring UD31) :
    (961 : ℚ) / 240 ≤ fc.totalWeight := by
  have hd := fractional_weak_duality fc (FractionalClique.ofUniformAlpha 240 (by decide) ud31_alpha_le_240)
  rw [FractionalClique.ofUniformAlpha_totalWeight] at hd
  have hcard : Fintype.card (ZMod 31 × ZMod 31) = 961 := by
    simp [Fintype.card_prod, ZMod.card]
  rw [hcard] at hd
  exact_mod_cast hd

theorem ud31_exceeds_four : (4 : ℚ) < 961 / 240 := by norm_num

end FiniteFieldUD31

/-! ## Weil–Hoffman Asymptotic Threshold (`p ≥ 34`, hence all primes `p ≡ 3 (mod 4)` with `p ≥ 43`) -/

section WeilThreshold

/-- Integer equivalence for the Weil–Hoffman threshold: `(p + 1)^2 > 36 p` for every `p ≥ 34`. -/
theorem weil_hoffman_int_threshold (p : ℕ) (hp : 34 ≤ p) : 36 * p < (p + 1) ^ 2 := by
  nlinarith

/-- Real Weil–Hoffman ratio bound threshold: for every `p ≥ 34`, `1 + (p + 1) / (2 √p) > 4`. -/
theorem weil_hoffman_exceeds_four (p : ℕ) (hp : 34 ≤ p) :
    (4 : ℝ) < 1 + ((p : ℝ) + 1) / (2 * Real.sqrt (p : ℝ)) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
  have hsqrt_pos : (0 : ℝ) < Real.sqrt (p : ℝ) := Real.sqrt_pos.mpr hp_pos
  have hdenom_pos : (0 : ℝ) < 2 * Real.sqrt (p : ℝ) := by positivity
  have hsq : Real.sqrt (p : ℝ) ^ 2 = (p : ℝ) := Real.sq_sqrt (le_of_lt hp_pos)
  have hlt : 6 * Real.sqrt (p : ℝ) < (p : ℝ) + 1 := by
    have hnat : (36 : ℝ) * (p : ℝ) < ((p : ℝ) + 1) ^ 2 := by
      exact_mod_cast weil_hoffman_int_threshold p hp
    nlinarith
  have hdiv : (3 : ℝ) < ((p : ℝ) + 1) / (2 * Real.sqrt (p : ℝ)) := by
    rw [lt_div_iff₀ hdenom_pos]
    linarith
  linarith

end WeilThreshold

end HadwigerNelson
