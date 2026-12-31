/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import HadwigerNelson.Basic
public import HadwigerNelson.FiniteFieldUD19
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.NumberTheory.Padics.Hensel
public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.NumberTheory.Padics.PadicNumbers
public import Mathlib.NumberTheory.Padics.RingHoms

public import Mathlib.RingTheory.Int.Basic

/-!
# Algebraic Number Fields, Global Valuation-Coset Subfield Tower, & Geometric UDG Realizations

Pure-kernel Lean 4 formalization of **Theorem 1.1**, **Theorem 1.2(1)–(2)**, and the exact
algebraic unit-distance realizations over `ℚ(√3)`, `ℚ(√11)`, `ℚ(√33)`, and
`K = ℚ(√3, √11)` lifted unconditionally to `ℝ × ℝ`:

1. **Exact Number Fields & Real Embeddings**:
   - `QuadExt (D : ℤ)` (`ℚ[X]/(X² - D)`, `CommRing`, `toReal`, and `toReal_injective` for
     nonnegative non-square `D`, i.e. `0 ≤ (D : ℝ)` and `∀ q : ℚ, q² ≠ D`),
   - `BiquadK` (`ℚ(√3, √11)`, `CommRing`, embeddings of `QuadExt 3`, `QuadExt 11`, `QuadExt 33`,
     and unconditional **`BiquadK.toReal_injective`** into `ℝ`),
   - Scaled integer coordinate ring `BiquadZ` (`toBiquadK`, `sqDistZ`, `isInducedUDG_of_biquadZ`).
2. **Theorem 1.1 & Theorem 1.2(1) — Global Infinite-Plane Valuation-Coset Homomorphisms**:
   - `q_plane_two_colorable` (`χ(ℚ²) ≤ 2`),
   - `q_sqrt33_plane_two_colorable` (`χ(ℚ(√33)²) ≤ 2`, via Hensel `√33 ∈ ℤ₂`),
   - `q_sqrt3_plane_three_colorable` (`χ(ℚ(√3)²) ≤ 3`, via `𝔭₃ = (√3)`),
   - `q_sqrt_d_plane_hom_ud7`, `q_sqrt_d_udg_chi_f_le_seven_halves` & `q_sqrt11_udg_chi_f_le_seven_halves` (split `𝔭₇`-adic coset
     homomorphism from the coefficient plane over `ℚ[X]/(X² - d)` into `UD(𝔽₇²)` whenever
     `7 ∣ t² - d` and `7 ∤ t` — permitting square and negative `d`, and interpreting as the real
     quadratic plane `ℚ(√d)²` for positive nonsquare `d`, including `d = 11` — proving
     a weight-`7/2` fractional coloring for each finite graph placed injectively in this coefficient plane with formal squared distance 1 on every edge; prior art credited to `kooshi/hadwiger-nelson` `FS56-T5` & S. Galán Oct 2026),
   - `k_plane_four_colorable` (`χ(ℚ(√3, √11)²) ≤ 4`, via the dyadic valuation ring
     `𝒪_π = ℤ₂[1, ω₁, π, πω₁]` of the ramified extension `ℚ₂(ω₁, i)` whose unramified quadratic
     subextension `ℚ₂(ω₁)` supplies the residue field `𝒪_π / (π) ≅ 𝔽₄`).
3. **Theorem 1.2(2) — Exact Odd Girth `5` and Certified Bounds `[5/2, 7/2]` for the Supremum of `χ_f` over Finite Unit-Distance Graphs in `ℚ(√11)²`**:
   - `no_unit_triangle_in_Q_sqrt11` (triangle-freeness of `UD(ℚ(√11)²)`),
   - `unit_C5_in_Q_sqrt11` & `unit_C5_in_real` (explicit denominator-10 induced unit `C₅`),
   - `cycle5_chi_f_exact` (`HasFractionalChromaticNumber cycle5Graph (5 / 2)`).
4. **Exact Geometric Benchmark Realizations in `BiquadK ↪ ℝ²`**:
   - `K3Graph` (`χ_f = 3`), `MoserSpindle` (`M₇`, `χ_f = 7/2`), `GolombG10` (`G₁₀`, `α = 4`,
     `χ_f = 10/3`), `GeomM2_10` (`M^(2)₁₀`, `17` edges, `χ_f = 7/2`), and `MRVZG27` (`27`
     vertices, `49` edges, ordinary `χ(G₂₇) = χ_f(G₂₇) = 3`).
-/

@[expose] public section

namespace HadwigerNelson

open Finset

/-! ## 1. Elementary Irrationality Lemmas (`√3, √11, √33 ∉ ℚ`) -/

section Irrationality

theorem nat_sq_ne_prime_mul_sq (p : ℕ) (hp : Nat.Prime p) :
    ∀ b a : ℕ, b ≠ 0 → a ^ 2 ≠ p * b ^ 2 := by
  intro b
  induction b using Nat.strong_induction_on with
  | h b ih =>
    intro a hb heq
    have hpa2 : p ∣ a ^ 2 := ⟨b ^ 2, heq⟩
    have hpa : p ∣ a := hp.dvd_of_dvd_pow hpa2
    obtain ⟨k, rfl⟩ := hpa
    have h2 : p * k ^ 2 = b ^ 2 := by
      have hp0 : 0 < p := hp.pos
      have hmul : p * (p * k ^ 2) = p * b ^ 2 := by linarith
      exact Nat.eq_of_mul_eq_mul_left hp0 hmul
    have hpb2 : p ∣ b ^ 2 := ⟨k ^ 2, h2.symm⟩
    have hpb : p ∣ b := hp.dvd_of_dvd_pow hpb2
    obtain ⟨m, rfl⟩ := hpb
    have hm0 : m ≠ 0 := fun h => hb (by simp [h])
    have hmlt : m < p * m := lt_mul_of_one_lt_left (Nat.pos_of_ne_zero hm0) hp.one_lt
    have h3 : k ^ 2 = p * m ^ 2 := by
      have hp0 : 0 < p := hp.pos
      have hmul : p * k ^ 2 = p * (p * m ^ 2) := by linarith
      exact Nat.eq_of_mul_eq_mul_left hp0 hmul
    exact ih m hmlt k hm0 h3

theorem nat_sq_ne_33_mul_sq : ∀ b a : ℕ, b ≠ 0 → a ^ 2 ≠ 33 * b ^ 2 := by
  intro b
  induction b using Nat.strong_induction_on with
  | h b ih =>
    intro a hb heq
    have hp3 : Nat.Prime 3 := by decide
    have h3a2 : 3 ∣ a ^ 2 := ⟨11 * b ^ 2, by omega⟩
    have h3a : 3 ∣ a := hp3.dvd_of_dvd_pow h3a2
    obtain ⟨k, rfl⟩ := h3a
    have h2 : 3 * k ^ 2 = 11 * b ^ 2 := by linarith
    have h3b2 : 3 ∣ 11 * b ^ 2 := ⟨k ^ 2, h2.symm⟩
    have h3b : 3 ∣ b := by
      rcases hp3.dvd_mul.mp h3b2 with h311 | hb2
      · exfalso; exact absurd h311 (by decide)
      · exact hp3.dvd_of_dvd_pow hb2
    obtain ⟨m, rfl⟩ := h3b
    have hm0 : m ≠ 0 := fun h => hb (by simp [h])
    have hmlt : m < 3 * m := by omega
    have h3 : k ^ 2 = 33 * m ^ 2 := by linarith
    exact ih m hmlt k hm0 h3

theorem rat_sq_ne_of_nat (D : ℕ) (hnat : ∀ b a : ℕ, b ≠ 0 → a ^ 2 ≠ D * b ^ 2) (q : ℚ) :
    q ^ 2 ≠ (D : ℚ) := by
  intro hq
  have hden0 : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
  have hmul : (q.num : ℚ) ^ 2 = (D : ℚ) * (q.den : ℚ) ^ 2 := by
    have hnum : (q.num : ℚ) = q * (q.den : ℚ) := by
      calc (q.num : ℚ) = (q.num : ℚ) / (q.den : ℚ) * (q.den : ℚ) := (div_mul_cancel₀ _ hden0).symm
        _ = q * (q.den : ℚ) := by rw [Rat.num_div_den]
    rw [hnum, mul_pow, hq]
  have hint : q.num ^ 2 = (D : ℤ) * (q.den : ℤ) ^ 2 := by exact_mod_cast hmul
  have habs : (q.num.natAbs : ℤ) ^ 2 = (D : ℤ) * (q.den : ℤ) ^ 2 := by
    rw [Int.natAbs_sq, hint]
  have hnat_eq : q.num.natAbs ^ 2 = D * q.den ^ 2 := by exact_mod_cast habs
  exact hnat q.den q.num.natAbs q.den_nz hnat_eq

theorem rat_sq_ne_3 (q : ℚ) : q ^ 2 ≠ 3 :=
  rat_sq_ne_of_nat 3 (nat_sq_ne_prime_mul_sq 3 (by decide)) q

theorem rat_sq_ne_11 (q : ℚ) : q ^ 2 ≠ 11 :=
  rat_sq_ne_of_nat 11 (nat_sq_ne_prime_mul_sq 11 (by decide)) q

theorem rat_sq_ne_33 (q : ℚ) : q ^ 2 ≠ 33 :=
  rat_sq_ne_of_nat 33 nat_sq_ne_33_mul_sq q

end Irrationality

/-! ## 2. Quadratic Extensions `QuadExt D` and Biquadratic Field `BiquadK = ℚ(√3, √11)` -/

section NumberFields

/-- The quadratic algebra `ℚ[X]/(X² − D)` with elements represented by `a + bX`. -/
@[ext]
structure QuadExt (D : ℤ) where
  a : ℚ
  b : ℚ
  deriving DecidableEq

namespace QuadExt

variable {D : ℤ}

instance : Zero (QuadExt D) := ⟨⟨0, 0⟩⟩
instance : One (QuadExt D) := ⟨⟨1, 0⟩⟩
instance : Add (QuadExt D) := ⟨fun x y => ⟨x.a + y.a, x.b + y.b⟩⟩
instance : Neg (QuadExt D) := ⟨fun x => ⟨-x.a, -x.b⟩⟩
instance : Sub (QuadExt D) := ⟨fun x y => ⟨x.a - y.a, x.b - y.b⟩⟩
instance : Mul (QuadExt D) := ⟨fun x y => ⟨x.a * y.a + (D : ℚ) * x.b * y.b, x.a * y.b + x.b * y.a⟩⟩

@[simp] theorem zero_a : (0 : QuadExt D).a = 0 := rfl
@[simp] theorem zero_b : (0 : QuadExt D).b = 0 := rfl
@[simp] theorem one_a : (1 : QuadExt D).a = 1 := rfl
@[simp] theorem one_b : (1 : QuadExt D).b = 0 := rfl
@[simp] theorem add_a (x y : QuadExt D) : (x + y).a = x.a + y.a := rfl
@[simp] theorem add_b (x y : QuadExt D) : (x + y).b = x.b + y.b := rfl
@[simp] theorem neg_a (x : QuadExt D) : (-x).a = -x.a := rfl
@[simp] theorem neg_b (x : QuadExt D) : (-x).b = -x.b := rfl
@[simp] theorem sub_a (x y : QuadExt D) : (x - y).a = x.a - y.a := rfl
@[simp] theorem sub_b (x y : QuadExt D) : (x - y).b = x.b - y.b := rfl
@[simp] theorem mul_a (x y : QuadExt D) : (x * y).a = x.a * y.a + (D : ℚ) * x.b * y.b := rfl
@[simp] theorem mul_b (x y : QuadExt D) : (x * y).b = x.a * y.b + x.b * y.a := rfl

instance : CommRing (QuadExt D) where
  add_assoc _ _ _ := by ext <;> simp <;> ring
  zero_add _ := by ext <;> simp
  add_zero _ := by ext <;> simp
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel _ := by ext <;> simp
  sub_eq_add_neg _ _ := by ext <;> simp [sub_eq_add_neg]
  add_comm _ _ := by ext <;> simp <;> ring
  mul_assoc _ _ _ := by ext <;> simp <;> ring
  zero_mul _ := by ext <;> simp
  mul_zero _ := by ext <;> simp
  one_mul _ := by ext <;> simp
  mul_one _ := by ext <;> simp
  left_distrib _ _ _ := by ext <;> simp <;> ring
  right_distrib _ _ _ := by ext <;> simp <;> ring
  mul_comm _ _ := by ext <;> simp <;> ring

/-- For `D ≥ 0`, evaluation at `√D` defines a ring homomorphism `QuadExt D →+* ℝ`, injective for nonsquare `D`. -/
noncomputable def toReal {D : ℤ} (hD : 0 ≤ (D : ℝ)) : QuadExt D →+* ℝ where
  toFun x := (x.a : ℝ) + (x.b : ℝ) * Real.sqrt (D : ℝ)
  map_one' := by simp
  map_mul' x y := by
    have hsq : Real.sqrt (D : ℝ) ^ 2 = (D : ℝ) := Real.sq_sqrt hD
    simp only [mul_a, mul_b, Rat.cast_add, Rat.cast_mul, Rat.cast_intCast]
    calc ((x.a : ℝ) * (y.a : ℝ) + (D : ℝ) * (x.b : ℝ) * (y.b : ℝ)) +
          ((x.a : ℝ) * (y.b : ℝ) + (x.b : ℝ) * (y.a : ℝ)) * Real.sqrt (D : ℝ)
        = (x.a : ℝ) * (y.a : ℝ) + (x.b : ℝ) * (y.b : ℝ) * Real.sqrt (D : ℝ) ^ 2 +
          ((x.a : ℝ) * (y.b : ℝ) + (x.b : ℝ) * (y.a : ℝ)) * Real.sqrt (D : ℝ) := by rw [hsq]; ring
      _ = ((x.a : ℝ) + (x.b : ℝ) * Real.sqrt (D : ℝ)) *
          ((y.a : ℝ) + (y.b : ℝ) * Real.sqrt (D : ℝ)) := by ring
  map_zero' := by simp
  map_add' x y := by simp only [add_a, add_b, Rat.cast_add]; ring

theorem toReal_injective {D : ℤ} (hD : 0 ≤ (D : ℝ)) (hnsq : ∀ q : ℚ, q ^ 2 ≠ (D : ℚ)) :
    Function.Injective (toReal hD) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  simp only [toReal, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk] at hx
  by_cases hb : x.b = 0
  · have ha : (x.a : ℝ) = 0 := by simpa [hb] using hx
    have ha' : x.a = 0 := by exact_mod_cast ha
    ext <;> simp [ha', hb]
  · exfalso
    have hbr : (x.b : ℝ) ≠ 0 := by exact_mod_cast hb
    have hsqrt : Real.sqrt (D : ℝ) = (-(x.a / x.b) : ℚ) := by
      push_cast
      have h1 : (x.b : ℝ) * Real.sqrt (D : ℝ) = -(x.a : ℝ) := by linarith
      field_simp [hbr]
      linarith
    have hsq : ((-(x.a / x.b) : ℚ) : ℝ) ^ 2 = ((D : ℚ) : ℝ) := by
      rw [← hsqrt, Real.sq_sqrt hD]; simp
    have hq : (-(x.a / x.b)) ^ 2 = (D : ℚ) := by exact_mod_cast hsq
    exact hnsq (-(x.a / x.b)) hq

end QuadExt

/-- Exact biquadratic ring `K = ℚ(√3, √11)`, representing `a + b√3 + c√11 + d√33`. -/
@[ext]
structure BiquadK where
  a : ℚ
  b : ℚ
  c : ℚ
  d : ℚ
  deriving DecidableEq

namespace BiquadK

instance : Zero BiquadK := ⟨⟨0, 0, 0, 0⟩⟩
instance : One BiquadK := ⟨⟨1, 0, 0, 0⟩⟩
instance : Add BiquadK := ⟨fun x y => ⟨x.a + y.a, x.b + y.b, x.c + y.c, x.d + y.d⟩⟩
instance : Neg BiquadK := ⟨fun x => ⟨-x.a, -x.b, -x.c, -x.d⟩⟩
instance : Sub BiquadK := ⟨fun x y => ⟨x.a - y.a, x.b - y.b, x.c - y.c, x.d - y.d⟩⟩
instance : Mul BiquadK :=
  ⟨fun x y =>
    ⟨x.a * y.a + 3 * x.b * y.b + 11 * x.c * y.c + 33 * x.d * y.d,
     x.a * y.b + x.b * y.a + 11 * (x.c * y.d + x.d * y.c),
     x.a * y.c + x.c * y.a + 3 * (x.b * y.d + x.d * y.b),
     x.a * y.d + x.d * y.a + x.b * y.c + x.c * y.b⟩⟩

@[simp] theorem zero_a : (0 : BiquadK).a = 0 := rfl
@[simp] theorem zero_b : (0 : BiquadK).b = 0 := rfl
@[simp] theorem zero_c : (0 : BiquadK).c = 0 := rfl
@[simp] theorem zero_d : (0 : BiquadK).d = 0 := rfl
@[simp] theorem one_a : (1 : BiquadK).a = 1 := rfl
@[simp] theorem one_b : (1 : BiquadK).b = 0 := rfl
@[simp] theorem one_c : (1 : BiquadK).c = 0 := rfl
@[simp] theorem one_d : (1 : BiquadK).d = 0 := rfl
@[simp] theorem add_a (x y : BiquadK) : (x + y).a = x.a + y.a := rfl
@[simp] theorem add_b (x y : BiquadK) : (x + y).b = x.b + y.b := rfl
@[simp] theorem add_c (x y : BiquadK) : (x + y).c = x.c + y.c := rfl
@[simp] theorem add_d (x y : BiquadK) : (x + y).d = x.d + y.d := rfl
@[simp] theorem neg_a (x : BiquadK) : (-x).a = -x.a := rfl
@[simp] theorem neg_b (x : BiquadK) : (-x).b = -x.b := rfl
@[simp] theorem neg_c (x : BiquadK) : (-x).c = -x.c := rfl
@[simp] theorem neg_d (x : BiquadK) : (-x).d = -x.d := rfl
@[simp] theorem sub_a (x y : BiquadK) : (x - y).a = x.a - y.a := rfl
@[simp] theorem sub_b (x y : BiquadK) : (x - y).b = x.b - y.b := rfl
@[simp] theorem sub_c (x y : BiquadK) : (x - y).c = x.c - y.c := rfl
@[simp] theorem sub_d (x y : BiquadK) : (x - y).d = x.d - y.d := rfl
@[simp] theorem mul_a (x y : BiquadK) :
    (x * y).a = x.a * y.a + 3 * x.b * y.b + 11 * x.c * y.c + 33 * x.d * y.d := rfl
@[simp] theorem mul_b (x y : BiquadK) :
    (x * y).b = x.a * y.b + x.b * y.a + 11 * (x.c * y.d + x.d * y.c) := rfl
@[simp] theorem mul_c (x y : BiquadK) :
    (x * y).c = x.a * y.c + x.c * y.a + 3 * (x.b * y.d + x.d * y.b) := rfl
@[simp] theorem mul_d (x y : BiquadK) :
    (x * y).d = x.a * y.d + x.d * y.a + x.b * y.c + x.c * y.b := rfl

instance : CommRing BiquadK where
  add_assoc _ _ _ := by ext <;> simp <;> ring
  zero_add _ := by ext <;> simp
  add_zero _ := by ext <;> simp
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel _ := by ext <;> simp
  sub_eq_add_neg _ _ := by ext <;> simp [sub_eq_add_neg]
  add_comm _ _ := by ext <;> simp <;> ring
  mul_assoc _ _ _ := by ext <;> simp <;> ring
  zero_mul _ := by ext <;> simp
  mul_zero _ := by ext <;> simp
  one_mul _ := by ext <;> simp
  mul_one _ := by ext <;> simp
  left_distrib _ _ _ := by ext <;> simp <;> ring
  right_distrib _ _ _ := by ext <;> simp <;> ring
  mul_comm _ _ := by ext <;> simp <;> ring

def ofQuad3 : QuadExt 3 →+* BiquadK where
  toFun x := ⟨x.a, x.b, 0, 0⟩
  map_one' := rfl
  map_mul' _ _ := by ext <;> simp
  map_zero' := rfl
  map_add' _ _ := by ext <;> simp

def ofQuad11 : QuadExt 11 →+* BiquadK where
  toFun x := ⟨x.a, 0, x.b, 0⟩
  map_one' := rfl
  map_mul' _ _ := by ext <;> simp
  map_zero' := rfl
  map_add' _ _ := by ext <;> simp

def ofQuad33 : QuadExt 33 →+* BiquadK where
  toFun x := ⟨x.a, 0, 0, x.b⟩
  map_one' := rfl
  map_mul' _ _ := by ext <;> simp
  map_zero' := rfl
  map_add' _ _ := by ext <;> simp

/-- Real embedding `BiquadK →+* ℝ` sending `a + b√3 + c√11 + d√33` into `ℝ`. -/
noncomputable def toReal : BiquadK →+* ℝ where
  toFun x := (x.a : ℝ) + (x.b : ℝ) * Real.sqrt 3 + (x.c : ℝ) * Real.sqrt 11 +
    (x.d : ℝ) * (Real.sqrt 3 * Real.sqrt 11)
  map_one' := by simp
  map_mul' x y := by
    have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have h11 : Real.sqrt 11 ^ 2 = 11 := Real.sq_sqrt (by norm_num)
    simp only [mul_a, mul_b, mul_c, mul_d, Rat.cast_add, Rat.cast_mul, Rat.cast_ofNat]
    calc _ = (x.a : ℝ) * (y.a : ℝ) + Real.sqrt 3 ^ 2 * (x.b : ℝ) * (y.b : ℝ) +
          Real.sqrt 11 ^ 2 * (x.c : ℝ) * (y.c : ℝ) +
          Real.sqrt 3 ^ 2 * Real.sqrt 11 ^ 2 * (x.d : ℝ) * (y.d : ℝ) +
          ((x.a : ℝ) * (y.b : ℝ) + (x.b : ℝ) * (y.a : ℝ) +
            Real.sqrt 11 ^ 2 * ((x.c : ℝ) * (y.d : ℝ) + (x.d : ℝ) * (y.c : ℝ))) * Real.sqrt 3 +
          ((x.a : ℝ) * (y.c : ℝ) + (x.c : ℝ) * (y.a : ℝ) +
            Real.sqrt 3 ^ 2 * ((x.b : ℝ) * (y.d : ℝ) + (x.d : ℝ) * (y.b : ℝ))) * Real.sqrt 11 +
          ((x.a : ℝ) * (y.d : ℝ) + (x.d : ℝ) * (y.a : ℝ) +
            (x.b : ℝ) * (y.c : ℝ) + (x.c : ℝ) * (y.b : ℝ)) * (Real.sqrt 3 * Real.sqrt 11) := by
            rw [h3, h11]; ring
      _ = _ := by ring
  map_zero' := by simp
  map_add' x y := by simp only [add_a, add_b, add_c, add_d, Rat.cast_add]; ring

/-- Unconditional injectivity of `BiquadK.toReal : ℚ(√3, √11) →+* ℝ`, proving `{1, √3, √11, √33}`
is linearly independent over `ℚ` in `ℝ` and lifting every `BiquadK` unit-distance embedding to `ℝ²`. -/
theorem toReal_injective : Function.Injective toReal := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  simp only [toReal, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk] at hx
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h11 : Real.sqrt 11 ^ 2 = 11 := Real.sq_sqrt (by norm_num)
  have hrel : (x.a : ℝ) + (x.b : ℝ) * Real.sqrt 3 =
      -((x.c : ℝ) + (x.d : ℝ) * Real.sqrt 3) * Real.sqrt 11 := by
    linarith
  have hsq : ((x.a : ℝ) + (x.b : ℝ) * Real.sqrt 3) ^ 2 =
      (((x.c : ℝ) + (x.d : ℝ) * Real.sqrt 3) ^ 2) * 11 := by
    rw [hrel]
    calc (-((x.c : ℝ) + (x.d : ℝ) * Real.sqrt 3) * Real.sqrt 11) ^ 2
        = ((x.c : ℝ) + (x.d : ℝ) * Real.sqrt 3) ^ 2 * Real.sqrt 11 ^ 2 := by ring
      _ = ((x.c : ℝ) + (x.d : ℝ) * Real.sqrt 3) ^ 2 * 11 := by rw [h11]
  have hq3_eq : QuadExt.toReal (D := 3) (by norm_num)
      ⟨x.a ^ 2 + 3 * x.b ^ 2 - 11 * (x.c ^ 2 + 3 * x.d ^ 2),
       2 * x.a * x.b - 22 * x.c * x.d⟩ = 0 := by
    simp only [QuadExt.toReal, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
      Rat.cast_sub, Rat.cast_add, Rat.cast_mul, Rat.cast_pow, Rat.cast_ofNat, Int.cast_ofNat]
    nlinarith [hsq, h3]
  have hq3_zero := QuadExt.toReal_injective (D := 3) (by norm_num) (by simpa using rat_sq_ne_3)
    (hq3_eq.trans (map_zero _).symm)
  have h1 : x.a ^ 2 + 3 * x.b ^ 2 = 11 * (x.c ^ 2 + 3 * x.d ^ 2) := by
    have := congrArg QuadExt.a hq3_zero
    simp only [QuadExt.zero_a] at this
    linarith
  have h2 : x.a * x.b = 11 * (x.c * x.d) := by
    have := congrArg QuadExt.b hq3_zero
    simp only [QuadExt.zero_b] at this
    linarith
  have hdiff_sq : (x.a ^ 2 - 3 * x.b ^ 2) ^ 2 = (11 * (x.c ^ 2 - 3 * x.d ^ 2)) ^ 2 := by
    calc (x.a ^ 2 - 3 * x.b ^ 2) ^ 2
        = (x.a ^ 2 + 3 * x.b ^ 2) ^ 2 - 12 * (x.a * x.b) ^ 2 := by ring
      _ = (11 * (x.c ^ 2 + 3 * x.d ^ 2)) ^ 2 - 12 * (11 * (x.c * x.d)) ^ 2 := by rw [h1, h2]
      _ = (11 * (x.c ^ 2 - 3 * x.d ^ 2)) ^ 2 := by ring
  have hcases := sq_eq_sq_iff_eq_or_eq_neg.mp hdiff_sq
  have habcd : x.a = 0 ∧ x.b = 0 ∧ x.c = 0 ∧ x.d = 0 := by
    rcases hcases with hpos | hneg
    · have ha2 : x.a ^ 2 = 11 * x.c ^ 2 := by linarith
      have hb2 : x.b ^ 2 = 11 * x.d ^ 2 := by linarith
      have hc0 : x.c = 0 := by
        by_contra hc
        have : (x.a / x.c) ^ 2 = 11 := by field_simp [hc]; linarith
        exact rat_sq_ne_11 (x.a / x.c) this
      have hd0 : x.d = 0 := by
        by_contra hd
        have : (x.b / x.d) ^ 2 = 11 := by field_simp [hd]; linarith
        exact rat_sq_ne_11 (x.b / x.d) this
      have ha0 : x.a = 0 := sq_eq_zero_iff.mp (by rw [ha2, hc0]; ring)
      have hb0 : x.b = 0 := sq_eq_zero_iff.mp (by rw [hb2, hd0]; ring)
      exact ⟨ha0, hb0, hc0, hd0⟩
    · have ha2 : x.a ^ 2 = 33 * x.d ^ 2 := by linarith
      have hb2 : (3 * x.b) ^ 2 = 33 * x.c ^ 2 := by linarith
      have hd0 : x.d = 0 := by
        by_contra hd
        have : (x.a / x.d) ^ 2 = 33 := by field_simp [hd]; linarith
        exact rat_sq_ne_33 (x.a / x.d) this
      have hc0 : x.c = 0 := by
        by_contra hc
        have : (3 * x.b / x.c) ^ 2 = 33 := by field_simp [hc]; linarith
        exact rat_sq_ne_33 (3 * x.b / x.c) this
      have ha0 : x.a = 0 := sq_eq_zero_iff.mp (by rw [ha2, hd0]; ring)
      have hb0 : x.b = 0 := by
        have h3b0 : 3 * x.b = 0 := sq_eq_zero_iff.mp (by rw [hb2, hc0]; ring)
        linarith
      exact ⟨ha0, hb0, hc0, hd0⟩
  rcases habcd with ⟨ha, hb, hc, hd⟩
  ext <;> simp [ha, hb, hc, hd]

end BiquadK

/-- Integer-scaled coordinates in `ℤ[1, √3, √11, √33]` for fast pure-kernel distance checks. -/
@[ext]
structure BiquadZ where
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ
  deriving DecidableEq

namespace BiquadZ

def subZ (x y : BiquadZ) : BiquadZ :=
  ⟨x.a - y.a, x.b - y.b, x.c - y.c, x.d - y.d⟩

def addZ (x y : BiquadZ) : BiquadZ :=
  ⟨x.a + y.a, x.b + y.b, x.c + y.c, x.d + y.d⟩

def sqZ (x : BiquadZ) : BiquadZ :=
  ⟨x.a * x.a + 3 * x.b * x.b + 11 * x.c * x.c + 33 * x.d * x.d,
   2 * (x.a * x.b + 11 * x.c * x.d),
   2 * (x.a * x.c + 3 * x.b * x.d),
   2 * (x.a * x.d + x.b * x.c)⟩

def sqDistZ (p q : BiquadZ × BiquadZ) : BiquadZ :=
  addZ (sqZ (subZ p.1 q.1)) (sqZ (subZ p.2 q.2))

/-- Scale `z ∈ BiquadZ` by `1 / D` into `BiquadK`. -/
def toBiquadK (D : ℕ) (z : BiquadZ) : BiquadK :=
  ⟨(z.a : ℚ) / (D : ℚ), (z.b : ℚ) / (D : ℚ), (z.c : ℚ) / (D : ℚ), (z.d : ℚ) / (D : ℚ)⟩

theorem toBiquadK_injective (D : ℕ) (hD : D ≠ 0) : Function.Injective (toBiquadK D) := by
  have hDq : (D : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hD
  intro x y h
  ext
  · have := congrArg BiquadK.a h; simp only [toBiquadK] at this
    exact_mod_cast (div_left_inj' hDq).mp this
  · have := congrArg BiquadK.b h; simp only [toBiquadK] at this
    exact_mod_cast (div_left_inj' hDq).mp this
  · have := congrArg BiquadK.c h; simp only [toBiquadK] at this
    exact_mod_cast (div_left_inj' hDq).mp this
  · have := congrArg BiquadK.d h; simp only [toBiquadK] at this
    exact_mod_cast (div_left_inj' hDq).mp this

theorem sqDist_toBiquadK_eq_one_iff (D : ℕ) (hD : D ≠ 0) (p q : BiquadZ × BiquadZ) :
    sqDist (p.1.toBiquadK D, p.2.toBiquadK D) (q.1.toBiquadK D, q.2.toBiquadK D) = 1 ↔
      sqDistZ p q = ⟨(D : ℤ) ^ 2, 0, 0, 0⟩ := by
  have hDq : (D : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hD
  have hD2 : ((D : ℚ) ^ 2) ≠ 0 := pow_ne_zero 2 hDq
  constructor
  · intro h
    ext
    · have ha := congrArg BiquadK.a h
      simp only [sqDist, sq, toBiquadK, BiquadK.add_a, BiquadK.mul_a, BiquadK.sub_a,
        BiquadK.sub_b, BiquadK.sub_c, BiquadK.sub_d, BiquadK.one_a] at ha
      have ha' : ((sqDistZ p q).a : ℚ) = ((D : ℤ) ^ 2 : ℚ) := by
        simp only [sqDistZ, addZ, sqZ, subZ, Int.cast_add, Int.cast_mul, Int.cast_sub,
          Int.cast_ofNat, Int.cast_natCast]
        field_simp [hDq] at ha
        linarith
      exact_mod_cast ha'
    · have hb := congrArg BiquadK.b h
      simp only [sqDist, sq, toBiquadK, BiquadK.add_b, BiquadK.mul_b, BiquadK.sub_a,
        BiquadK.sub_b, BiquadK.sub_c, BiquadK.sub_d, BiquadK.one_b] at hb
      have hb' : ((sqDistZ p q).b : ℚ) = 0 := by
        simp only [sqDistZ, addZ, sqZ, subZ, Int.cast_add, Int.cast_mul, Int.cast_sub,
          Int.cast_ofNat]
        field_simp [hDq] at hb
        linarith
      exact_mod_cast hb'
    · have hc := congrArg BiquadK.c h
      simp only [sqDist, sq, toBiquadK, BiquadK.add_c, BiquadK.mul_c, BiquadK.sub_a,
        BiquadK.sub_b, BiquadK.sub_c, BiquadK.sub_d, BiquadK.one_c] at hc
      have hc' : ((sqDistZ p q).c : ℚ) = 0 := by
        simp only [sqDistZ, addZ, sqZ, subZ, Int.cast_add, Int.cast_mul, Int.cast_sub,
          Int.cast_ofNat]
        field_simp [hDq] at hc
        linarith
      exact_mod_cast hc'
    · have hd := congrArg BiquadK.d h
      simp only [sqDist, sq, toBiquadK, BiquadK.add_d, BiquadK.mul_d, BiquadK.sub_a,
        BiquadK.sub_b, BiquadK.sub_c, BiquadK.sub_d, BiquadK.one_d] at hd
      have hd' : ((sqDistZ p q).d : ℚ) = 0 := by
        simp only [sqDistZ, addZ, sqZ, subZ, Int.cast_add, Int.cast_mul, Int.cast_sub,
          Int.cast_ofNat]
        field_simp [hDq] at hd
        linarith
      exact_mod_cast hd'
  · intro h
    have ha : ((sqDistZ p q).a : ℚ) = (D : ℚ) ^ 2 := by
      have := congrArg BiquadZ.a h; exact_mod_cast this
    have hb : ((sqDistZ p q).b : ℚ) = 0 := by
      have := congrArg BiquadZ.b h; exact_mod_cast this
    have hc : ((sqDistZ p q).c : ℚ) = 0 := by
      have := congrArg BiquadZ.c h; exact_mod_cast this
    have hd : ((sqDistZ p q).d : ℚ) = 0 := by
      have := congrArg BiquadZ.d h; exact_mod_cast this
    simp only [sqDistZ, addZ, sqZ, subZ, Int.cast_add, Int.cast_mul, Int.cast_sub,
      Int.cast_ofNat] at ha hb hc hd
    ext
    · simp only [sqDist, sq, toBiquadK, BiquadK.add_a, BiquadK.mul_a, BiquadK.sub_a,
        BiquadK.sub_b, BiquadK.sub_c, BiquadK.sub_d, BiquadK.one_a]
      field_simp [hDq]; linarith
    · simp only [sqDist, sq, toBiquadK, BiquadK.add_b, BiquadK.mul_b, BiquadK.sub_a,
        BiquadK.sub_b, BiquadK.sub_c, BiquadK.sub_d, BiquadK.one_b]
      field_simp [hDq]; linarith
    · simp only [sqDist, sq, toBiquadK, BiquadK.add_c, BiquadK.mul_c, BiquadK.sub_a,
        BiquadK.sub_b, BiquadK.sub_c, BiquadK.sub_d, BiquadK.one_c]
      field_simp [hDq]; linarith
    · simp only [sqDist, sq, toBiquadK, BiquadK.add_d, BiquadK.mul_d, BiquadK.sub_a,
        BiquadK.sub_b, BiquadK.sub_c, BiquadK.sub_d, BiquadK.one_d]
      field_simp [hDq]; linarith

/-- Pure-kernel boolean checker for induced unit-distance embeddability of a graph on `Fin n`
at integer-scaled coordinates `pts : Fin n → BiquadZ × BiquadZ` with denominator `D`. -/
def checkInducedBiquadZ (n D : ℕ) (adj : Nat → Nat → Bool)
    (pts : Fin n → BiquadZ × BiquadZ) : Bool :=
  let target : BiquadZ := ⟨(D : ℤ) ^ 2, 0, 0, 0⟩
  (List.finRange n).all fun u =>
    (List.finRange n).all fun v =>
      if u.val < v.val then
        decide (pts u ≠ pts v) && (adj u.val v.val == decide (sqDistZ (pts u) (pts v) = target))
      else true

theorem isInducedUDG_of_biquadZ {n D : ℕ} (hD : D ≠ 0) {G : SimpleGraph (Fin n)}
    (adj : Nat → Nat → Bool) (hadj : ∀ u v : Fin n, adj u.val v.val = true ↔ G.Adj u v)
    (pts : Fin n → BiquadZ × BiquadZ)
    (hcheck : checkInducedBiquadZ n D adj pts = true) :
    IsInducedUnitDistanceEmbedding G
      (fun v => ((pts v).1.toBiquadK D, (pts v).2.toBiquadK D)) := by
  simp only [checkInducedBiquadZ, List.all_eq_true] at hcheck
  have hpair : ∀ u v : Fin n, u.val < v.val →
      pts u ≠ pts v ∧ (adj u.val v.val = true ↔ sqDistZ (pts u) (pts v) = ⟨(D : ℤ) ^ 2, 0, 0, 0⟩) := by
    intro u v huv
    have h := hcheck u (List.mem_finRange u) v (List.mem_finRange v)
    simp only [huv, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    refine ⟨h.1, ?_⟩
    rw [h.2, decide_eq_true_eq]
  have hsq_symm : ∀ p q : BiquadZ × BiquadZ, sqDistZ p q = sqDistZ q p := by
    intro p q; ext <;> simp only [sqDistZ, addZ, sqZ, subZ] <;> ring
  refine ⟨?_, ?_⟩
  · intro u v heq
    have hzeq : pts u = pts v := by
      ext
      · exact congrArg BiquadZ.a (toBiquadK_injective D hD (congrArg Prod.fst heq))
      · exact congrArg BiquadZ.b (toBiquadK_injective D hD (congrArg Prod.fst heq))
      · exact congrArg BiquadZ.c (toBiquadK_injective D hD (congrArg Prod.fst heq))
      · exact congrArg BiquadZ.d (toBiquadK_injective D hD (congrArg Prod.fst heq))
      · exact congrArg BiquadZ.a (toBiquadK_injective D hD (congrArg Prod.snd heq))
      · exact congrArg BiquadZ.b (toBiquadK_injective D hD (congrArg Prod.snd heq))
      · exact congrArg BiquadZ.c (toBiquadK_injective D hD (congrArg Prod.snd heq))
      · exact congrArg BiquadZ.d (toBiquadK_injective D hD (congrArg Prod.snd heq))
    rcases lt_trichotomy u.val v.val with hlt | heqv | hgt
    · exact absurd hzeq (hpair u v hlt).1
    · exact Fin.ext heqv
    · exact absurd hzeq.symm (hpair v u hgt).1
  · intro u v huv
    rw [sqDist_toBiquadK_eq_one_iff D hD]
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne huv) with hlt | hgt
    · exact (hadj u v).symm.trans (hpair u v hlt).2
    · rw [hsq_symm]
      exact ⟨fun h => (hpair v u hgt).2.mp ((hadj v u).mpr h.symm),
             fun h => ((hadj v u).mp ((hpair v u hgt).2.mpr h)).symm⟩

theorem isInducedUDG_real_of_biquadZ {n D : ℕ} (hD : D ≠ 0) {G : SimpleGraph (Fin n)}
    (adj : Nat → Nat → Bool) (hadj : ∀ u v : Fin n, adj u.val v.val = true ↔ G.Adj u v)
    (pts : Fin n → BiquadZ × BiquadZ)
    (hcheck : checkInducedBiquadZ n D adj pts = true) :
    IsInducedUnitDistanceEmbedding G
      (fun v => (BiquadK.toReal ((pts v).1.toBiquadK D), BiquadK.toReal ((pts v).2.toBiquadK D))) :=
  (isInducedUDG_of_biquadZ hD adj hadj pts hcheck).map BiquadK.toReal BiquadK.toReal_injective

end BiquadZ

end NumberFields

/-! ## 3. Theorem 1.1 & Theorem 1.2(1): Global Valuation-Coset Subfield Tower -/

section SubfieldTower

local instance : Fact (Nat.Prime 2) := ⟨by decide⟩
local instance : Fact (Nat.Prime 3) := ⟨by decide⟩
local instance : Fact (Nat.Prime 7) := ⟨by decide⟩

/-- For any `x : ℚ_[p]` with `‖x‖ > 1`, there exists `s ≥ 1` with `‖(p : ℚ_[p]) ^ s‖ = ‖x‖⁻¹`. -/
theorem padic_exists_clear_pow {p : ℕ} [Fact p.Prime] {x : ℚ_[p]} (hx : 1 < ‖x‖) :
    ∃ s : ℕ, 1 ≤ s ∧ ‖(p : ℚ_[p]) ^ s * x‖ = 1 ∧ ‖(p : ℚ_[p]) ^ s‖ = ‖x‖⁻¹ := by
  have hx0 : x ≠ 0 := by intro h; rw [h, norm_zero] at hx; linarith
  have hnorm : ‖x‖ = (p : ℝ) ^ (-x.valuation) := Padic.norm_eq_zpow_neg_valuation hx0
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : Nat.Prime p).one_lt
  have hv_neg : x.valuation < 0 := by
    by_contra hge
    push Not at hge
    have hle : (p : ℝ) ^ (-x.valuation) ≤ 1 := by
      have : -x.valuation ≤ 0 := by omega
      exact zpow_le_one_of_nonpos₀ hp1.le this
    linarith
  let s : ℕ := (-x.valuation).toNat
  have hs1 : 1 ≤ s := by omega
  have hs_eq : (s : ℤ) = -x.valuation := Int.toNat_of_nonneg (by omega)
  have hps : ‖(p : ℚ_[p]) ^ s‖ = ‖x‖⁻¹ := by
    rw [Padic.norm_p_pow, hnorm, hs_eq, zpow_neg]
  refine ⟨s, hs1, ?_, hps⟩
  rw [norm_mul, hps, inv_mul_cancel₀ (lt_trans zero_lt_one hx).ne']

/-- Any `z ∈ ℤ_[p]` reducing to `0` modulo `p` has `‖z‖ < 1`. -/
theorem padicInt_norm_lt_one_of_toZMod_eq_zero {p : ℕ} [Fact p.Prime] {z : ℤ_[p]}
    (hz : PadicInt.toZMod z = 0) : ‖z‖ < 1 := by
  rw [PadicInt.norm_lt_one_iff_dvd]
  have hmem : z ∈ RingHom.ker (PadicInt.toZMod (p := p)) := RingHom.mem_ker.mpr hz
  rw [PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton] at hmem
  exact hmem

/-- Construct an element of `ℤ_[p]` from `x : ℚ_[p]` and `‖x‖ ≤ 1` without exposing
`PadicInt.subring` inside tactics. -/
noncomputable def mkPadicInt {p : ℕ} [Fact p.Prime] (x : ℚ_[p]) (hx : ‖x‖ ≤ 1) : ℤ_[p] := ⟨x, hx⟩

theorem toZMod_mkPadicInt_zero {p : ℕ} [Fact p.Prime] {x : ℚ_[p]} (hx : ‖x‖ ≤ 1)
    (h0 : x = 0) : PadicInt.toZMod (mkPadicInt x hx) = 0 := by
  have heq : mkPadicInt x hx = 0 := Subtype.ext h0
  rw [heq, map_zero]

theorem toZMod_mkPadicInt_add {p : ℕ} [Fact p.Prime] {x y z : ℚ_[p]}
    (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) (hz : ‖z‖ ≤ 1) (hadd : z = x + y) :
    PadicInt.toZMod (mkPadicInt z hz) =
      PadicInt.toZMod (mkPadicInt x hx) + PadicInt.toZMod (mkPadicInt y hy) := by
  have heq : mkPadicInt z hz = mkPadicInt x hx + mkPadicInt y hy := Subtype.ext hadd
  rw [heq, map_add]

/-- **Dyadic integrality & parity (`ℚ_[2]`):** Every unit step `x^2 + y^2 = 1` in `ℚ_[2]²`
lies in `ℤ_[2]²` and satisfies `x̄ + ȳ = 1` in `ZMod 2`. -/
theorem padic2_unit_step {x y : ℚ_[2]} (h : x ^ 2 + y ^ 2 = 1) :
    ∃ hx : ‖x‖ ≤ 1, ∃ hy : ‖y‖ ≤ 1,
      PadicInt.toZMod (⟨x, hx⟩ : ℤ_[2]) + PadicInt.toZMod (⟨y, hy⟩ : ℤ_[2]) = 1 := by
  have hxy_le : ‖x‖ ≤ 1 ∧ ‖y‖ ≤ 1 := by
    by_contra hnot
    have hmax : 1 < max ‖x‖ ‖y‖ := by
      rw [not_and_or, not_le, not_le] at hnot
      rcases hnot with hx | hy
      · exact lt_of_lt_of_le hx (le_max_left _ _)
      · exact lt_of_lt_of_le hy (le_max_right _ _)
    have hex : ∃ s : ℕ, 1 ≤ s ∧ ‖(2 : ℚ_[2]) ^ s * x‖ ≤ 1 ∧ ‖(2 : ℚ_[2]) ^ s * y‖ ≤ 1 ∧
        (‖(2 : ℚ_[2]) ^ s * x‖ = 1 ∨ ‖(2 : ℚ_[2]) ^ s * y‖ = 1) := by
      rcases le_total ‖y‖ ‖x‖ with hle | hle
      · have hx1 : 1 < ‖x‖ := by rwa [max_eq_left hle] at hmax
        obtain ⟨s, hs1, hsx, hps⟩ := padic_exists_clear_pow hx1
        have hps' : ‖(2 : ℚ_[2]) ^ s‖ = ‖x‖⁻¹ := by simpa using hps
        have hsx' : ‖(2 : ℚ_[2]) ^ s * x‖ = 1 := by simpa using hsx
        refine ⟨s, hs1, hsx'.le, ?_, Or.inl hsx'⟩
        rw [norm_mul, hps']
        exact (inv_mul_le_one₀ (lt_trans zero_lt_one hx1)).mpr hle
      · have hy1 : 1 < ‖y‖ := by rwa [max_eq_right hle] at hmax
        obtain ⟨s, hs1, hsy, hps⟩ := padic_exists_clear_pow hy1
        have hps' : ‖(2 : ℚ_[2]) ^ s‖ = ‖y‖⁻¹ := by simpa using hps
        have hsy' : ‖(2 : ℚ_[2]) ^ s * y‖ = 1 := by simpa using hsy
        refine ⟨s, hs1, ?_, hsy'.le, Or.inr hsy'⟩
        rw [norm_mul, hps']
        exact (inv_mul_le_one₀ (lt_trans zero_lt_one hy1)).mpr hle
    obtain ⟨s, hs1, hux, huy, hunit⟩ := hex
    let u : ℤ_[2] := ⟨(2 : ℚ_[2]) ^ s * x, hux⟩
    let w : ℤ_[2] := ⟨(2 : ℚ_[2]) ^ s * y, huy⟩
    have heq : u ^ 2 + w ^ 2 = ((2 : ℤ_[2]) ^ s) ^ 2 := by
      apply Subtype.ext
      change ((2 : ℚ_[2]) ^ s * x) ^ 2 + ((2 : ℚ_[2]) ^ s * y) ^ 2 = ((2 : ℚ_[2]) ^ s) ^ 2
      calc ((2 : ℚ_[2]) ^ s * x) ^ 2 + ((2 : ℚ_[2]) ^ s * y) ^ 2
          = ((2 : ℚ_[2]) ^ s) ^ 2 * (x ^ 2 + y ^ 2) := by ring
        _ = ((2 : ℚ_[2]) ^ s) ^ 2 * 1 := by rw [h]
        _ = ((2 : ℚ_[2]) ^ s) ^ 2 := mul_one _
    -- Reduce `u^2 + w^2 = 2^(2s)` modulo `4` via `PadicInt.toZModPow 2`:
    have hmod4 : (PadicInt.toZModPow 2 u) ^ 2 + (PadicInt.toZModPow 2 w) ^ 2 = 0 := by
      have hm := congrArg (PadicInt.toZModPow 2) heq
      simp only [map_add, map_pow, map_ofNat] at hm
      have h2pow : (((2 : ZMod (2 ^ 2)) ^ s) ^ 2) = 0 := by
        rw [← pow_mul]
        have h2s : 2 ≤ s * 2 := by omega
        obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le' h2s
        rw [hk, pow_add]
        have h4 : (2 : ZMod (2 ^ 2)) ^ 2 = 0 := by decide
        rw [h4, mul_zero]
      rwa [h2pow] at hm
    have h4_even : ∀ a b : ZMod (2 ^ 2), a ^ 2 + b ^ 2 = 0 →
        ZMod.castHom (show 2 ∣ 2 ^ 2 by decide) (ZMod 2) a = 0 ∧
        ZMod.castHom (show 2 ∣ 2 ^ 2 by decide) (ZMod 2) b = 0 := by decide
    have hcast : ∀ z : ℤ_[2],
        ZMod.castHom (show 2 ∣ 2 ^ 2 by decide) (ZMod 2) (PadicInt.toZModPow 2 z) =
        PadicInt.toZMod z := by
      intro z
      -- Compare via `z - z.appr 2 ∈ (4)` ⊆ `(2)`:
      have hz2 : ((2 : ℤ_[2]) ^ 2) ∣ (z - (z.appr 2 : ℤ_[2])) :=
        Ideal.mem_span_singleton.mp (by simpa using PadicInt.appr_spec 2 z)
      have hz1 : (2 : ℤ_[2]) ∣ (z - (z.appr 2 : ℤ_[2])) :=
        dvd_trans ⟨2, by ring⟩ hz2
      have hm2 : PadicInt.toZModPow 2 z = (z.appr 2 : ZMod (2 ^ 2)) := by
        obtain ⟨k, hk⟩ := hz2
        have h1 : z = (z.appr 2 : ℤ_[2]) + (2 : ℤ_[2]) ^ 2 * k := eq_add_of_sub_eq' hk
        conv_lhs => rw [h1]
        rw [map_add, map_mul, map_pow, map_natCast, map_ofNat]
        have h40 : (2 : ZMod (2 ^ 2)) ^ 2 = 0 := by decide
        rw [h40, zero_mul, add_zero]
      have hm1 : PadicInt.toZMod z = (z.appr 2 : ZMod 2) := by
        obtain ⟨k, hk⟩ := hz1
        have h1 : z = (z.appr 2 : ℤ_[2]) + (2 : ℤ_[2]) * k := eq_add_of_sub_eq' hk
        conv_lhs => rw [h1]
        rw [map_add, map_mul, map_natCast, map_ofNat]
        have h20 : (2 : ZMod 2) = 0 := by decide
        rw [h20, zero_mul, add_zero]
      rw [hm2, hm1, map_natCast]
    have hzero := h4_even _ _ hmod4
    rw [hcast u, hcast w] at hzero
    have hlt_u : ‖u‖ < 1 := padicInt_norm_lt_one_of_toZMod_eq_zero hzero.1
    have hlt_w : ‖w‖ < 1 := padicInt_norm_lt_one_of_toZMod_eq_zero hzero.2
    rcases hunit with hu1 | hw1
    · exact absurd hu1 (ne_of_lt hlt_u)
    · exact absurd hw1 (ne_of_lt hlt_w)
  refine ⟨hxy_le.1, hxy_le.2, ?_⟩
  let ux : ℤ_[2] := ⟨x, hxy_le.1⟩
  let uy : ℤ_[2] := ⟨y, hxy_le.2⟩
  have h1 : ux ^ 2 + uy ^ 2 = 1 := Subtype.ext h
  have hm := congrArg PadicInt.toZMod h1
  simp only [map_add, map_pow, map_one] at hm
  have hmod2 : ∀ a b : ZMod 2, a ^ 2 + b ^ 2 = 1 → a + b = 1 := by decide
  exact hmod2 _ _ hm

/-- **Theorem 1.1(1a) (`ℚ²` global 2-coloring, Woodall 1973):**
The entire infinite rational plane `UD(ℚ²)` admits a proper 2-coloring. -/
theorem q_plane_two_colorable :
    ∃ c : (ℚ × ℚ) → Fin 2, ∀ p q : ℚ × ℚ, sqDist p q = 1 → c p ≠ c q := by
  let S : AddSubgroup (ℚ × ℚ) := {
    carrier := {p | ‖(p.1 : ℚ_[2])‖ ≤ 1 ∧ ‖(p.2 : ℚ_[2])‖ ≤ 1}
    zero_mem' := by simp
    add_mem' := fun {a b} ha hb => by
      simp only [Set.mem_ofPred_eq, Prod.fst_add, Prod.snd_add, Rat.cast_add]
      exact ⟨le_trans (Padic.nonarchimedean _ _) (max_le ha.1 hb.1),
             le_trans (Padic.nonarchimedean _ _) (max_le ha.2 hb.2)⟩
    neg_mem' := fun {a} ha => by
      simp only [Set.mem_ofPred_eq, Prod.fst_neg, Prod.snd_neg, Rat.cast_neg, norm_neg]
      exact ha
  }
  let φ : S →+ ZMod 2 := {
    toFun := fun p =>
      PadicInt.toZMod (mkPadicInt (p.1.1 : ℚ_[2]) p.2.1) +
      PadicInt.toZMod (mkPadicInt (p.1.2 : ℚ_[2]) p.2.2)
    map_zero' := by
      change PadicInt.toZMod (mkPadicInt ((0 : ℚ) : ℚ_[2]) _) +
        PadicInt.toZMod (mkPadicInt ((0 : ℚ) : ℚ_[2]) _) = 0
      rw [toZMod_mkPadicInt_zero _ (by simp), add_zero]
    map_add' := fun a b => by
      change PadicInt.toZMod (mkPadicInt (((a + b : S).1.1 : ℚ) : ℚ_[2]) (a + b).2.1) +
        PadicInt.toZMod (mkPadicInt (((a + b : S).1.2 : ℚ) : ℚ_[2]) (a + b).2.2) = _
      rw [toZMod_mkPadicInt_add a.2.1 b.2.1 (a + b).2.1 (by simp),
          toZMod_mkPadicInt_add a.2.2 b.2.2 (a + b).2.2 (by simp)]
      ring
  }
  obtain ⟨Φ, hΦ⟩ := exists_coset_shift_map S φ
  refine ⟨fun p => ⟨(Φ p).val, ZMod.val_lt _⟩, ?_⟩
  intro p q hpq heq
  have hcast : ((p.1 - q.1 : ℚ) : ℚ_[2]) ^ 2 + ((p.2 - q.2 : ℚ) : ℚ_[2]) ^ 2 = 1 := by
    have := congrArg (Rat.cast (K := ℚ_[2])) hpq
    simpa [sqDist] using this
  obtain ⟨hx, hy, hodd⟩ := padic2_unit_step hcast
  have hmem : p - q ∈ S := ⟨hx, hy⟩
  have hdiff : Φ p - Φ q = 1 := (hΦ p q hmem).trans hodd
  have hΦeq : Φ p = Φ q := ZMod.val_injective 2 (congrArg Fin.val heq)
  rw [hΦeq, sub_self] at hdiff
  exact absurd hdiff (by decide)

/-- Hensel's lemma gives an exact 2-adic square root `r ∈ ℤ_[2]` of `33` (`33 ≡ 1 mod 8`). -/
theorem exists_padic2_sqrt33 : ∃ r : ℤ_[2], r ^ 2 = 33 := by
  let F : Polynomial ℤ_[2] := Polynomial.X ^ 2 - Polynomial.C 33
  have hderiv : F.derivative = 2 * Polynomial.X := by
    simp [F, Polynomial.derivative_sub, Polynomial.derivative_pow, map_ofNat]
  have hF1 : F.aeval (1 : ℤ_[2]) = -32 := by
    simp [F]; norm_num
  have hd1 : F.derivative.aeval (1 : ℤ_[2]) = 2 := by
    rw [hderiv]; simp
  have hnorm : ‖F.aeval (1 : ℤ_[2])‖ < ‖F.derivative.aeval (1 : ℤ_[2])‖ ^ 2 := by
    rw [hF1, hd1, norm_neg]
    have h32 : (32 : ℤ_[2]) = (2 : ℤ_[2]) ^ 5 := by norm_num
    have hn2 : ‖(2 : ℤ_[2])‖ = (2 : ℝ)⁻¹ := by simpa using (PadicInt.norm_p (p := 2))
    rw [h32, norm_pow, hn2]
    norm_num
  obtain ⟨r, hr, _, _, _⟩ := hensels_lemma (F := F) (a := (1 : ℤ_[2])) hnorm
  refine ⟨r, ?_⟩
  simp only [F, map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C, sub_eq_zero] at hr
  simpa using hr

/-- **Theorem 1.1(1b) (`ℚ(√33)²` global 2-coloring, Fischer 1990):**
The entire infinite plane `UD(ℚ(√33)²)` admits a proper 2-coloring. -/
theorem q_sqrt33_plane_two_colorable :
    ∃ c : (QuadExt 33 × QuadExt 33) → Fin 2,
      ∀ p q : QuadExt 33 × QuadExt 33, sqDist p q = 1 → c p ≠ c q := by
  obtain ⟨r, hr⟩ := exists_padic2_sqrt33
  have hrq : (r : ℚ_[2]) ^ 2 = 33 := by
    rw [← PadicInt.coe_pow, hr, ← Nat.cast_ofNat (R := ℤ_[2]), PadicInt.coe_natCast, Nat.cast_ofNat]
  let ι : QuadExt 33 →+* ℚ_[2] := {
    toFun := fun x => (x.a : ℚ_[2]) + (x.b : ℚ_[2]) * (r : ℚ_[2])
    map_one' := by simp
    map_mul' := fun x y => by
      simp only [QuadExt.mul_a, QuadExt.mul_b, Rat.cast_add, Rat.cast_mul, Int.cast_ofNat]
      calc ((x.a : ℚ_[2]) * (y.a : ℚ_[2]) + 33 * (x.b : ℚ_[2]) * (y.b : ℚ_[2])) +
            ((x.a : ℚ_[2]) * (y.b : ℚ_[2]) + (x.b : ℚ_[2]) * (y.a : ℚ_[2])) * (r : ℚ_[2])
          = ((x.a : ℚ_[2]) * (y.a : ℚ_[2]) + (r : ℚ_[2]) ^ 2 * (x.b : ℚ_[2]) * (y.b : ℚ_[2])) +
            ((x.a : ℚ_[2]) * (y.b : ℚ_[2]) + (x.b : ℚ_[2]) * (y.a : ℚ_[2])) * (r : ℚ_[2]) := by
              rw [hrq]
        _ = ((x.a : ℚ_[2]) + (x.b : ℚ_[2]) * (r : ℚ_[2])) *
            ((y.a : ℚ_[2]) + (y.b : ℚ_[2]) * (r : ℚ_[2])) := by ring
    map_zero' := by simp
    map_add' := fun x y => by simp only [QuadExt.add_a, QuadExt.add_b, Rat.cast_add]; ring
  }
  let S : AddSubgroup (QuadExt 33 × QuadExt 33) := {
    carrier := {p | ‖ι p.1‖ ≤ 1 ∧ ‖ι p.2‖ ≤ 1}
    zero_mem' := by simp
    add_mem' := fun {a b} ha hb => by
      simp only [Set.mem_ofPred_eq, Prod.fst_add, Prod.snd_add, map_add]
      exact ⟨le_trans (Padic.nonarchimedean _ _) (max_le ha.1 hb.1),
             le_trans (Padic.nonarchimedean _ _) (max_le ha.2 hb.2)⟩
    neg_mem' := fun {a} ha => by
      simp only [Set.mem_ofPred_eq, Prod.fst_neg, Prod.snd_neg, map_neg, norm_neg]
      exact ha
  }
  let φ : S →+ ZMod 2 := {
    toFun := fun p =>
      PadicInt.toZMod (mkPadicInt (ι p.1.1) p.2.1) +
      PadicInt.toZMod (mkPadicInt (ι p.1.2) p.2.2)
    map_zero' := by
      change PadicInt.toZMod (mkPadicInt (ι (0 : QuadExt 33)) _) +
        PadicInt.toZMod (mkPadicInt (ι (0 : QuadExt 33)) _) = 0
      rw [toZMod_mkPadicInt_zero _ (by simp), add_zero]
    map_add' := fun a b => by
      change PadicInt.toZMod (mkPadicInt (ι (a + b : S).1.1) (a + b).2.1) +
        PadicInt.toZMod (mkPadicInt (ι (a + b : S).1.2) (a + b).2.2) = _
      rw [toZMod_mkPadicInt_add a.2.1 b.2.1 (a + b).2.1 (by simp),
          toZMod_mkPadicInt_add a.2.2 b.2.2 (a + b).2.2 (by simp)]
      ring
  }
  obtain ⟨Φ, hΦ⟩ := exists_coset_shift_map S φ
  refine ⟨fun p => ⟨(Φ p).val, ZMod.val_lt _⟩, ?_⟩
  intro p q hpq heq
  have hcast : (ι (p.1 - q.1)) ^ 2 + (ι (p.2 - q.2)) ^ 2 = 1 := by
    have := congrArg ι hpq
    simpa [sqDist] using this
  obtain ⟨hx, hy, hodd⟩ := padic2_unit_step hcast
  have hmem : p - q ∈ S := ⟨hx, hy⟩
  have hdiff : Φ p - Φ q = 1 := (hΦ p q hmem).trans hodd
  have hΦeq : Φ p = Φ q := ZMod.val_injective 2 (congrArg Fin.val heq)
  rw [hΦeq, sub_self] at hdiff
  exact absurd hdiff (by decide)

/-- Triadic ramified integrality at `𝔭₃ = (√3)` for `a₁² + a₂² + 3(b₁² + b₂²) = 1` in `ℚ_[3]`. -/
theorem padic3_quad3_unit_step {a₁ b₁ a₂ b₂ : ℚ_[3]}
    (h : a₁ ^ 2 + a₂ ^ 2 + 3 * (b₁ ^ 2 + b₂ ^ 2) = 1) :
    ∃ ha₁ : ‖a₁‖ ≤ 1, ‖b₁‖ ≤ 1 ∧ ∃ ha₂ : ‖a₂‖ ≤ 1, ‖b₂‖ ≤ 1 ∧
      PadicInt.toZMod (mkPadicInt a₁ ha₁) + PadicInt.toZMod (mkPadicInt a₂ ha₂) ≠ 0 := by
  have hz3_zero : ∀ u v : ZMod 3, u ^ 2 + v ^ 2 = 0 → u = 0 ∧ v = 0 := by decide
  have hz3_one : ∀ u v : ZMod 3, u ^ 2 + v ^ 2 = 1 → u + v ≠ 0 := by decide
  have hker3 : ∀ z : ℤ_[3], PadicInt.toZMod z = 0 → ‖z‖ < 1 :=
    fun _ hz => padicInt_norm_lt_one_of_toZMod_eq_zero hz
  have hn3 : ‖(3 : ℚ_[3])‖ = (3 : ℝ)⁻¹ := by simpa using (Padic.norm_p (p := 3))
  have hle_all : ‖a₁‖ ≤ 1 ∧ ‖b₁‖ ≤ 1 ∧ ‖a₂‖ ≤ 1 ∧ ‖b₂‖ ≤ 1 := by
    by_contra hnot
    let ma := max ‖a₁‖ ‖a₂‖
    let mb := max ‖b₁‖ ‖b₂‖
    have hgt1 : 1 < max ma mb := by
      by_contra hle1
      push Not at hle1
      have hma : ma ≤ 1 := le_trans (le_max_left _ _) hle1
      have hmb : mb ≤ 1 := le_trans (le_max_right _ _) hle1
      exact hnot ⟨le_trans (le_max_left _ _) hma, le_trans (le_max_left _ _) hmb,
        le_trans (le_max_right _ _) hma, le_trans (le_max_right _ _) hmb⟩
    rcases le_or_gt mb ma with hba | hab
    · -- Case 1: `ma ≥ mb` and `ma > 1`. Clear by `3^s` (`‖3^s‖ = ma⁻¹`).
      have hma1 : 1 < ma := by rwa [max_eq_left hba] at hgt1
      have hclear : ∃ s : ℕ, 1 ≤ s ∧ ‖(3 : ℚ_[3]) ^ s‖ = ma⁻¹ ∧
          (‖(3 : ℚ_[3]) ^ s * a₁‖ = 1 ∨ ‖(3 : ℚ_[3]) ^ s * a₂‖ = 1) := by
        rcases le_total ‖a₂‖ ‖a₁‖ with hle | hle
        · have h1 : 1 < ‖a₁‖ := by rwa [show ma = ‖a₁‖ from max_eq_left hle] at hma1
          obtain ⟨s, hs1, hsa, hps⟩ := padic_exists_clear_pow h1
          exact ⟨s, hs1, by rwa [show ma = ‖a₁‖ from max_eq_left hle], Or.inl hsa⟩
        · have h1 : 1 < ‖a₂‖ := by rwa [show ma = ‖a₂‖ from max_eq_right hle] at hma1
          obtain ⟨s, hs1, hsa, hps⟩ := padic_exists_clear_pow h1
          exact ⟨s, hs1, by rwa [show ma = ‖a₂‖ from max_eq_right hle], Or.inr hsa⟩
      obtain ⟨s, hs1, hps, hunit⟩ := hclear
      have hma_pos : 0 < ma := lt_trans zero_lt_one hma1
      have hu1 : ‖(3 : ℚ_[3]) ^ s * a₁‖ ≤ 1 := by
        rw [norm_mul, hps]; exact (inv_mul_le_one₀ hma_pos).mpr (le_max_left _ _)
      have hu2 : ‖(3 : ℚ_[3]) ^ s * a₂‖ ≤ 1 := by
        rw [norm_mul, hps]; exact (inv_mul_le_one₀ hma_pos).mpr (le_max_right _ _)
      have hv1 : ‖(3 : ℚ_[3]) ^ s * b₁‖ ≤ 1 := by
        rw [norm_mul, hps]; exact (inv_mul_le_one₀ hma_pos).mpr (le_trans (le_max_left _ _) hba)
      have hv2 : ‖(3 : ℚ_[3]) ^ s * b₂‖ ≤ 1 := by
        rw [norm_mul, hps]; exact (inv_mul_le_one₀ hma_pos).mpr (le_trans (le_max_right _ _) hba)
      let ua₁ : ℤ_[3] := ⟨(3 : ℚ_[3]) ^ s * a₁, hu1⟩
      let ua₂ : ℤ_[3] := ⟨(3 : ℚ_[3]) ^ s * a₂, hu2⟩
      let ub₁ : ℤ_[3] := ⟨(3 : ℚ_[3]) ^ s * b₁, hv1⟩
      let ub₂ : ℤ_[3] := ⟨(3 : ℚ_[3]) ^ s * b₂, hv2⟩
      have heq : ua₁ ^ 2 + ua₂ ^ 2 + 3 * (ub₁ ^ 2 + ub₂ ^ 2) = ((3 : ℤ_[3]) ^ s) ^ 2 := by
        apply Subtype.ext
        change ((3 : ℚ_[3]) ^ s * a₁) ^ 2 + ((3 : ℚ_[3]) ^ s * a₂) ^ 2 +
          3 * (((3 : ℚ_[3]) ^ s * b₁) ^ 2 + ((3 : ℚ_[3]) ^ s * b₂) ^ 2) = ((3 : ℚ_[3]) ^ s) ^ 2
        calc _ = ((3 : ℚ_[3]) ^ s) ^ 2 * (a₁ ^ 2 + a₂ ^ 2 + 3 * (b₁ ^ 2 + b₂ ^ 2)) := by ring
          _ = ((3 : ℚ_[3]) ^ s) ^ 2 * 1 := by rw [h]
          _ = ((3 : ℚ_[3]) ^ s) ^ 2 := mul_one _
      have hm := congrArg PadicInt.toZMod heq
      simp only [map_add, map_mul, map_pow, map_ofNat] at hm
      have h30 : (3 : ZMod 3) = 0 := by decide
      rw [h30, zero_pow (by omega), zero_mul, add_zero, zero_pow (by decide)] at hm
      obtain ⟨h01, h02⟩ := hz3_zero _ _ hm
      rcases hunit with h1 | h2
      · exact absurd h1 (ne_of_lt (hker3 ua₁ h01))
      · exact absurd h2 (ne_of_lt (hker3 ua₂ h02))
    · -- Case 2: `mb > ma` and `mb > 1`. Clear by `3^s` (`‖3^s‖ = mb⁻¹`) and divide by `3`.
      have hmb1 : 1 < mb := by rwa [max_eq_right hab.le] at hgt1
      have hclear : ∃ s : ℕ, 1 ≤ s ∧ ‖(3 : ℚ_[3]) ^ s‖ = mb⁻¹ ∧
          (‖(3 : ℚ_[3]) ^ s * b₁‖ = 1 ∨ ‖(3 : ℚ_[3]) ^ s * b₂‖ = 1) := by
        rcases le_total ‖b₂‖ ‖b₁‖ with hle | hle
        · have h1 : 1 < ‖b₁‖ := by rwa [show mb = ‖b₁‖ from max_eq_left hle] at hmb1
          obtain ⟨s, hs1, hsb, hps⟩ := padic_exists_clear_pow h1
          exact ⟨s, hs1, by rwa [show mb = ‖b₁‖ from max_eq_left hle], Or.inl hsb⟩
        · have h1 : 1 < ‖b₂‖ := by rwa [show mb = ‖b₂‖ from max_eq_right hle] at hmb1
          obtain ⟨s, hs1, hsb, hps⟩ := padic_exists_clear_pow h1
          exact ⟨s, hs1, by rwa [show mb = ‖b₂‖ from max_eq_right hle], Or.inr hsb⟩
      obtain ⟨s, hs1, hps, hunit⟩ := hclear
      have hmb_pos : 0 < mb := lt_trans zero_lt_one hmb1
      have hv1 : ‖(3 : ℚ_[3]) ^ s * b₁‖ ≤ 1 := by
        rw [norm_mul, hps]; exact (inv_mul_le_one₀ hmb_pos).mpr (le_max_left _ _)
      have hv2 : ‖(3 : ℚ_[3]) ^ s * b₂‖ ≤ 1 := by
        rw [norm_mul, hps]; exact (inv_mul_le_one₀ hmb_pos).mpr (le_max_right _ _)
      have ha1_lt : ‖(3 : ℚ_[3]) ^ s * a₁‖ < 1 := by
        rw [norm_mul, hps]
        exact (inv_mul_lt_one₀ hmb_pos).mpr (lt_of_le_of_lt (le_max_left _ _) hab)
      have ha2_lt : ‖(3 : ℚ_[3]) ^ s * a₂‖ < 1 := by
        rw [norm_mul, hps]
        exact (inv_mul_lt_one₀ hmb_pos).mpr (lt_of_le_of_lt (le_max_right _ _) hab)
      have ha1_s1 : ‖(3 : ℚ_[3]) ^ (s - 1) * a₁‖ ≤ 1 := by
        have hlt : ‖(3 : ℚ_[3]) ^ s * a₁‖ ≤ (3 : ℝ)⁻¹ := by
          obtain ⟨k, hk⟩ := (PadicInt.norm_lt_one_iff_dvd ⟨(3 : ℚ_[3]) ^ s * a₁, ha1_lt.le⟩).mp ha1_lt
          have hval : (3 : ℚ_[3]) ^ s * a₁ = 3 * (k : ℚ_[3]) := congrArg Subtype.val hk
          rw [hval, norm_mul, hn3]
          exact mul_le_of_le_one_right (by norm_num) k.2
        have hpow : (3 : ℚ_[3]) ^ s = 3 * (3 : ℚ_[3]) ^ (s - 1) := by
          conv_lhs => rw [show s = (s - 1) + 1 by omega, pow_succ, mul_comm]
        rw [hpow, mul_assoc, norm_mul, hn3] at hlt
        nlinarith
      have ha2_s1 : ‖(3 : ℚ_[3]) ^ (s - 1) * a₂‖ ≤ 1 := by
        have hlt : ‖(3 : ℚ_[3]) ^ s * a₂‖ ≤ (3 : ℝ)⁻¹ := by
          obtain ⟨k, hk⟩ := (PadicInt.norm_lt_one_iff_dvd ⟨(3 : ℚ_[3]) ^ s * a₂, ha2_lt.le⟩).mp ha2_lt
          have hval : (3 : ℚ_[3]) ^ s * a₂ = 3 * (k : ℚ_[3]) := congrArg Subtype.val hk
          rw [hval, norm_mul, hn3]
          exact mul_le_of_le_one_right (by norm_num) k.2
        have hpow : (3 : ℚ_[3]) ^ s = 3 * (3 : ℚ_[3]) ^ (s - 1) := by
          conv_lhs => rw [show s = (s - 1) + 1 by omega, pow_succ, mul_comm]
        rw [hpow, mul_assoc, norm_mul, hn3] at hlt
        nlinarith
      let ua₁ : ℤ_[3] := ⟨(3 : ℚ_[3]) ^ (s - 1) * a₁, ha1_s1⟩
      let ua₂ : ℤ_[3] := ⟨(3 : ℚ_[3]) ^ (s - 1) * a₂, ha2_s1⟩
      let ub₁ : ℤ_[3] := ⟨(3 : ℚ_[3]) ^ s * b₁, hv1⟩
      let ub₂ : ℤ_[3] := ⟨(3 : ℚ_[3]) ^ s * b₂, hv2⟩
      have heq : 3 * (ua₁ ^ 2 + ua₂ ^ 2) + (ub₁ ^ 2 + ub₂ ^ 2) = (3 : ℤ_[3]) ^ (2 * s - 1) := by
        apply Subtype.ext
        change 3 * (((3 : ℚ_[3]) ^ (s - 1) * a₁) ^ 2 + ((3 : ℚ_[3]) ^ (s - 1) * a₂) ^ 2) +
          (((3 : ℚ_[3]) ^ s * b₁) ^ 2 + ((3 : ℚ_[3]) ^ s * b₂) ^ 2) = (3 : ℚ_[3]) ^ (2 * s - 1)
        have hp1 : 3 * ((3 : ℚ_[3]) ^ (s - 1)) ^ 2 = (3 : ℚ_[3]) ^ (2 * s - 1) := by
          rw [← pow_mul, ← pow_succ']
          congr 1; omega
        have hp2 : ((3 : ℚ_[3]) ^ s) ^ 2 = 3 * (3 : ℚ_[3]) ^ (2 * s - 1) := by
          rw [← pow_mul, ← pow_succ']
          congr 1; omega
        calc _ = (3 * ((3 : ℚ_[3]) ^ (s - 1)) ^ 2) * (a₁ ^ 2 + a₂ ^ 2) +
              ((3 : ℚ_[3]) ^ s) ^ 2 * (b₁ ^ 2 + b₂ ^ 2) := by ring
          _ = (3 : ℚ_[3]) ^ (2 * s - 1) * (a₁ ^ 2 + a₂ ^ 2 + 3 * (b₁ ^ 2 + b₂ ^ 2)) := by
              rw [hp1, hp2]; ring
          _ = (3 : ℚ_[3]) ^ (2 * s - 1) * 1 := by rw [h]
          _ = (3 : ℚ_[3]) ^ (2 * s - 1) := mul_one _
      have hm := congrArg PadicInt.toZMod heq
      simp only [map_add, map_mul, map_pow, map_ofNat] at hm
      have h30 : (3 : ZMod 3) = 0 := by decide
      rw [h30, zero_pow (by omega), zero_mul, zero_add] at hm
      obtain ⟨h01, h02⟩ := hz3_zero _ _ hm
      rcases hunit with h1 | h2
      · exact absurd h1 (ne_of_lt (hker3 ub₁ h01))
      · exact absurd h2 (ne_of_lt (hker3 ub₂ h02))
  rcases hle_all with ⟨ha₁, hb₁, ha₂, hb₂⟩
  refine ⟨ha₁, hb₁, ha₂, hb₂, ?_⟩
  let ua₁ : ℤ_[3] := ⟨a₁, ha₁⟩
  let ub₁ : ℤ_[3] := ⟨b₁, hb₁⟩
  let ua₂ : ℤ_[3] := ⟨a₂, ha₂⟩
  let ub₂ : ℤ_[3] := ⟨b₂, hb₂⟩
  have h1 : ua₁ ^ 2 + ua₂ ^ 2 + 3 * (ub₁ ^ 2 + ub₂ ^ 2) = 1 := Subtype.ext h
  have hm := congrArg PadicInt.toZMod h1
  simp only [map_add, map_mul, map_pow, map_ofNat, map_one] at hm
  have h30 : (3 : ZMod 3) = 0 := by decide
  rw [h30, zero_mul, add_zero] at hm
  exact hz3_one _ _ hm

/-- **Theorem 1.1(2) (`ℚ(√3)²` global 3-coloring, Fischer 1990):**
The entire infinite plane `UD(ℚ(√3)²)` admits a proper 3-coloring. -/
theorem q_sqrt3_plane_three_colorable :
    ∃ c : (QuadExt 3 × QuadExt 3) → Fin 3,
      ∀ p q : QuadExt 3 × QuadExt 3, sqDist p q = 1 → c p ≠ c q := by
  let S : AddSubgroup (QuadExt 3 × QuadExt 3) := {
    carrier := {p | ‖(p.1.a : ℚ_[3])‖ ≤ 1 ∧ ‖(p.1.b : ℚ_[3])‖ ≤ 1 ∧
                    ‖(p.2.a : ℚ_[3])‖ ≤ 1 ∧ ‖(p.2.b : ℚ_[3])‖ ≤ 1}
    zero_mem' := by simp
    add_mem' := fun {x y} hx hy => by
      simp only [Set.mem_ofPred_eq, Prod.fst_add, Prod.snd_add, QuadExt.add_a, QuadExt.add_b,
        Rat.cast_add]
      exact ⟨le_trans (Padic.nonarchimedean _ _) (max_le hx.1 hy.1),
             le_trans (Padic.nonarchimedean _ _) (max_le hx.2.1 hy.2.1),
             le_trans (Padic.nonarchimedean _ _) (max_le hx.2.2.1 hy.2.2.1),
             le_trans (Padic.nonarchimedean _ _) (max_le hx.2.2.2 hy.2.2.2)⟩
    neg_mem' := fun {x} hx => by
      simp only [Set.mem_ofPred_eq, Prod.fst_neg, Prod.snd_neg, QuadExt.neg_a, QuadExt.neg_b,
        Rat.cast_neg, norm_neg]
      exact hx
  }
  let φ : S →+ ZMod 3 := {
    toFun := fun p =>
      PadicInt.toZMod (mkPadicInt (p.1.1.a : ℚ_[3]) p.2.1) +
      PadicInt.toZMod (mkPadicInt (p.1.2.a : ℚ_[3]) p.2.2.2.1)
    map_zero' := by
      change PadicInt.toZMod (mkPadicInt (((0 : QuadExt 3).a : ℚ) : ℚ_[3]) _) +
        PadicInt.toZMod (mkPadicInt (((0 : QuadExt 3).a : ℚ) : ℚ_[3]) _) = 0
      rw [toZMod_mkPadicInt_zero _ (by simp), add_zero]
    map_add' := fun x y => by
      change PadicInt.toZMod (mkPadicInt (((x + y : S).1.1.a : ℚ) : ℚ_[3]) (x + y).2.1) +
        PadicInt.toZMod (mkPadicInt (((x + y : S).1.2.a : ℚ) : ℚ_[3]) (x + y).2.2.2.1) = _
      rw [toZMod_mkPadicInt_add x.2.1 y.2.1 (x + y).2.1 (by simp),
          toZMod_mkPadicInt_add x.2.2.2.1 y.2.2.2.1 (x + y).2.2.2.1 (by simp)]
      ring
  }
  obtain ⟨Φ, hΦ⟩ := exists_coset_shift_map S φ
  refine ⟨fun p => ⟨(Φ p).val, ZMod.val_lt _⟩, ?_⟩
  intro p q hpq heq
  have ha_eq : (p.1 - q.1).a ^ 2 + (p.2 - q.2).a ^ 2 +
      3 * ((p.1 - q.1).b ^ 2 + (p.2 - q.2).b ^ 2) = 1 := by
    have ha := congrArg QuadExt.a hpq
    simp only [sqDist, sq, QuadExt.add_a, QuadExt.mul_a, QuadExt.one_a, Int.cast_ofNat] at ha
    linarith
  have hcast : ((p.1 - q.1).a : ℚ_[3]) ^ 2 + ((p.2 - q.2).a : ℚ_[3]) ^ 2 +
      3 * (((p.1 - q.1).b : ℚ_[3]) ^ 2 + ((p.2 - q.2).b : ℚ_[3]) ^ 2) = 1 := by
    have := congrArg (Rat.cast (K := ℚ_[3])) ha_eq
    simpa using this
  obtain ⟨ha₁, hb₁, ha₂, hb₂, hne⟩ := padic3_quad3_unit_step hcast
  have hmem : p - q ∈ S := ⟨ha₁, hb₁, ha₂, hb₂⟩
  have hdiff : Φ p - Φ q ≠ 0 := by rw [hΦ p q hmem]; exact hne
  have hΦeq : Φ p = Φ q := ZMod.val_injective 3 (congrArg Fin.val heq)
  rw [hΦeq, sub_self] at hdiff
  exact hdiff rfl

/-- Hensel's lemma gives a `7`-adic square root `r ∈ ℤ_[7]` of `d` whenever `7 ∣ t^2 - d`
and `¬ 7 ∣ t` (i.e. `(d / 7) = +1`). -/
theorem exists_padic7_sqrt (d t : ℤ) (hdiv : (7 : ℤ) ∣ t ^ 2 - d) (hndiv : ¬ (7 : ℤ) ∣ t) :
    ∃ r : ℤ_[7], r ^ 2 = (d : ℤ_[7]) := by
  let F : Polynomial ℤ_[7] := Polynomial.X ^ 2 - Polynomial.C (d : ℤ_[7])
  have hderiv : F.derivative = 2 * Polynomial.X := by
    simp [F, Polynomial.derivative_sub, Polynomial.derivative_pow, map_ofNat]
  have hFt : F.aeval (t : ℤ_[7]) = ((t ^ 2 - d : ℤ) : ℤ_[7]) := by
    simp [F]
  have hdt : F.derivative.aeval (t : ℤ_[7]) = ((2 * t : ℤ) : ℤ_[7]) := by
    rw [hderiv]; simp
  have hndiv2t : ¬ (7 : ℤ) ∣ 2 * t := by
    intro h2t
    have hp7 : Prime (7 : ℤ) := Int.prime_iff_natAbs_prime.mpr (by decide)
    rcases hp7.dvd_or_dvd h2t with h2 | ht
    · exact absurd h2 (by decide)
    · exact hndiv ht
  have hnorm_deriv : ‖F.derivative.aeval (t : ℤ_[7])‖ = 1 := by
    rw [hdt, PadicInt.norm_intCast_eq_padic_norm]
    have hle : ‖((2 * t : ℤ) : ℚ_[7])‖ ≤ 1 := by
      rw [← PadicInt.norm_intCast_eq_padic_norm]; exact PadicInt.norm_le_one _
    have hnlt : ¬ ‖((2 * t : ℤ) : ℚ_[7])‖ < 1 := by
      rw [Padic.norm_intCast_lt_one_iff]; exact_mod_cast hndiv2t
    linarith
  have hnorm_F : ‖F.aeval (t : ℤ_[7])‖ < 1 := by
    rw [hFt, PadicInt.norm_intCast_eq_padic_norm, Padic.norm_intCast_lt_one_iff]
    exact_mod_cast hdiv
  have hnorm : ‖F.aeval (t : ℤ_[7])‖ < ‖F.derivative.aeval (t : ℤ_[7])‖ ^ 2 := by
    rw [hnorm_deriv, one_pow]; exact hnorm_F
  obtain ⟨r, hr, _, _, _⟩ := hensels_lemma (F := F) (a := (t : ℤ_[7])) hnorm
  refine ⟨r, ?_⟩
  simp only [F, map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C, sub_eq_zero] at hr
  simpa using hr

/-- Heptadic integrality: every unit step `x^2 + y^2 = 1` in `ℚ_[7]²` lies in `ℤ_[7]²`
and reduces modulo `7` to an edge step of `UD(𝔽₇²)`. -/
theorem padic7_unit_step {x y : ℚ_[7]} (h : x ^ 2 + y ^ 2 = 1) :
    ∃ hx : ‖x‖ ≤ 1, ∃ hy : ‖y‖ ≤ 1,
      norm7 (PadicInt.toZMod (⟨x, hx⟩ : ℤ_[7]), PadicInt.toZMod (⟨y, hy⟩ : ℤ_[7])) = 1 := by
  have hxy_le : ‖x‖ ≤ 1 ∧ ‖y‖ ≤ 1 := by
    by_contra hnot
    have hmax : 1 < max ‖x‖ ‖y‖ := by
      rw [not_and_or, not_le, not_le] at hnot
      rcases hnot with hx | hy
      · exact lt_of_lt_of_le hx (le_max_left _ _)
      · exact lt_of_lt_of_le hy (le_max_right _ _)
    have hex : ∃ s : ℕ, 1 ≤ s ∧ ‖(7 : ℚ_[7]) ^ s * x‖ ≤ 1 ∧ ‖(7 : ℚ_[7]) ^ s * y‖ ≤ 1 ∧
        (‖(7 : ℚ_[7]) ^ s * x‖ = 1 ∨ ‖(7 : ℚ_[7]) ^ s * y‖ = 1) := by
      rcases le_total ‖y‖ ‖x‖ with hle | hle
      · have hx1 : 1 < ‖x‖ := by rwa [max_eq_left hle] at hmax
        obtain ⟨s, hs1, hsx, hps⟩ := padic_exists_clear_pow hx1
        have hps' : ‖(7 : ℚ_[7]) ^ s‖ = ‖x‖⁻¹ := by simpa using hps
        have hsx' : ‖(7 : ℚ_[7]) ^ s * x‖ = 1 := by simpa using hsx
        refine ⟨s, hs1, hsx'.le, ?_, Or.inl hsx'⟩
        rw [norm_mul, hps']
        exact (inv_mul_le_one₀ (lt_trans zero_lt_one hx1)).mpr hle
      · have hy1 : 1 < ‖y‖ := by rwa [max_eq_right hle] at hmax
        obtain ⟨s, hs1, hsy, hps⟩ := padic_exists_clear_pow hy1
        have hps' : ‖(7 : ℚ_[7]) ^ s‖ = ‖y‖⁻¹ := by simpa using hps
        have hsy' : ‖(7 : ℚ_[7]) ^ s * y‖ = 1 := by simpa using hsy
        refine ⟨s, hs1, ?_, hsy'.le, Or.inr hsy'⟩
        rw [norm_mul, hps']
        exact (inv_mul_le_one₀ (lt_trans zero_lt_one hy1)).mpr hle
    obtain ⟨s, hs1, hux, huy, hunit⟩ := hex
    let u : ℤ_[7] := ⟨(7 : ℚ_[7]) ^ s * x, hux⟩
    let w : ℤ_[7] := ⟨(7 : ℚ_[7]) ^ s * y, huy⟩
    have heq : u ^ 2 + w ^ 2 = ((7 : ℤ_[7]) ^ s) ^ 2 := by
      apply Subtype.ext
      change ((7 : ℚ_[7]) ^ s * x) ^ 2 + ((7 : ℚ_[7]) ^ s * y) ^ 2 = ((7 : ℚ_[7]) ^ s) ^ 2
      calc _ = ((7 : ℚ_[7]) ^ s) ^ 2 * (x ^ 2 + y ^ 2) := by ring
        _ = ((7 : ℚ_[7]) ^ s) ^ 2 * 1 := by rw [h]
        _ = ((7 : ℚ_[7]) ^ s) ^ 2 := mul_one _
    have hm := congrArg PadicInt.toZMod heq
    simp only [map_add, map_pow, map_ofNat] at hm
    have h70 : (7 : ZMod 7) = 0 := by decide
    rw [h70, zero_pow (by omega), zero_pow (by decide)] at hm
    have hpair0 : (PadicInt.toZMod u, PadicInt.toZMod w) = (0 : ZMod 7 × ZMod 7) :=
      (norm7_eq_zero_iff _).mp hm
    rcases hunit with hu1 | hw1
    · exact absurd hu1 (ne_of_lt (padicInt_norm_lt_one_of_toZMod_eq_zero (congrArg Prod.fst hpair0)))
    · exact absurd hw1 (ne_of_lt (padicInt_norm_lt_one_of_toZMod_eq_zero (congrArg Prod.snd hpair0)))
  refine ⟨hxy_le.1, hxy_le.2, ?_⟩
  let ux : ℤ_[7] := ⟨x, hxy_le.1⟩
  let uy : ℤ_[7] := ⟨y, hxy_le.2⟩
  have h1 : ux ^ 2 + uy ^ 2 = 1 := Subtype.ext h
  have hm := congrArg PadicInt.toZMod h1
  simpa [norm7] using hm

/-- **Theorem 1.2(1) (Split-Heptadic Homomorphism `(QuadExt d)² → UD(𝔽₇²)`, prior art:
`kooshi/hadwiger-nelson` `FS56-T5` & S. Galán Oct 2026):**
For every integer `d` with `7 ∣ t² - d` and `7 ∤ t` (including square and negative `d`), there
exists a global map `Φ : (QuadExt d)² → 𝔽₇²` sending every formal unit-distance pair
(`sqDist p q = 1` over `ℚ[X]/(X² - d)`) to an edge of `UD(𝔽₇²)`; for positive nonsquare `d` this
interprets as the real quadratic plane `ℚ(√d)²`. -/
theorem q_sqrt_d_plane_hom_ud7 (d t : ℤ) (hdiv : (7 : ℤ) ∣ t ^ 2 - d) (hndiv : ¬ (7 : ℤ) ∣ t) :
    ∃ Φ : (QuadExt d × QuadExt d) → (ZMod 7 × ZMod 7),
      ∀ p q : QuadExt d × QuadExt d, sqDist p q = 1 → UD7.Adj (Φ p) (Φ q) := by
  obtain ⟨r, hr⟩ := exists_padic7_sqrt d t hdiv hndiv
  have hrq : (r : ℚ_[7]) ^ 2 = (d : ℚ_[7]) := by simpa using congrArg Subtype.val hr
  let ι : QuadExt d →+* ℚ_[7] := {
    toFun := fun x => (x.a : ℚ_[7]) + (x.b : ℚ_[7]) * (r : ℚ_[7])
    map_one' := by simp
    map_mul' := fun x y => by
      simp only [QuadExt.mul_a, QuadExt.mul_b, Rat.cast_add, Rat.cast_mul, Rat.cast_intCast]
      calc ((x.a : ℚ_[7]) * (y.a : ℚ_[7]) + (d : ℚ_[7]) * (x.b : ℚ_[7]) * (y.b : ℚ_[7])) +
            ((x.a : ℚ_[7]) * (y.b : ℚ_[7]) + (x.b : ℚ_[7]) * (y.a : ℚ_[7])) * (r : ℚ_[7])
          = ((x.a : ℚ_[7]) * (y.a : ℚ_[7]) + (r : ℚ_[7]) ^ 2 * (x.b : ℚ_[7]) * (y.b : ℚ_[7])) +
            ((x.a : ℚ_[7]) * (y.b : ℚ_[7]) + (x.b : ℚ_[7]) * (y.a : ℚ_[7])) * (r : ℚ_[7]) := by
              rw [hrq]
        _ = ((x.a : ℚ_[7]) + (x.b : ℚ_[7]) * (r : ℚ_[7])) *
            ((y.a : ℚ_[7]) + (y.b : ℚ_[7]) * (r : ℚ_[7])) := by ring
    map_zero' := by simp
    map_add' := fun x y => by simp only [QuadExt.add_a, QuadExt.add_b, Rat.cast_add]; ring
  }
  let S : AddSubgroup (QuadExt d × QuadExt d) := {
    carrier := {p | ‖ι p.1‖ ≤ 1 ∧ ‖ι p.2‖ ≤ 1}
    zero_mem' := by simp
    add_mem' := fun {a b} ha hb => by
      simp only [Set.mem_ofPred_eq, Prod.fst_add, Prod.snd_add, map_add]
      exact ⟨le_trans (Padic.nonarchimedean _ _) (max_le ha.1 hb.1),
             le_trans (Padic.nonarchimedean _ _) (max_le ha.2 hb.2)⟩
    neg_mem' := fun {a} ha => by
      simp only [Set.mem_ofPred_eq, Prod.fst_neg, Prod.snd_neg, map_neg, norm_neg]
      exact ha
  }
  let φ : S →+ (ZMod 7 × ZMod 7) := {
    toFun := fun p =>
      (PadicInt.toZMod (mkPadicInt (ι p.1.1) p.2.1),
       PadicInt.toZMod (mkPadicInt (ι p.1.2) p.2.2))
    map_zero' := by
      ext
      · exact toZMod_mkPadicInt_zero _ (by simp)
      · exact toZMod_mkPadicInt_zero _ (by simp)
    map_add' := fun a b => by
      ext
      · exact toZMod_mkPadicInt_add a.2.1 b.2.1 (a + b).2.1 (by simp)
      · exact toZMod_mkPadicInt_add a.2.2 b.2.2 (a + b).2.2 (by simp)
  }
  obtain ⟨Φ, hΦ⟩ := exists_coset_shift_map S φ
  refine ⟨Φ, ?_⟩
  intro p q hpq
  have hcast : (ι (p.1 - q.1)) ^ 2 + (ι (p.2 - q.2)) ^ 2 = 1 := by
    have := congrArg ι hpq
    simpa [sqDist] using this
  obtain ⟨hx, hy, hnorm⟩ := padic7_unit_step hcast
  have hmem : p - q ∈ S := ⟨hx, hy⟩
  change norm7 (Φ p - Φ q) = 1
  rw [hΦ p q hmem]
  exact hnorm

/-- Every finite graph with an injective formal unit-distance placement in `(QuadExt d)²`
(for `7 ∣ t² - d`, `7 ∤ t`; interpreted as the real quadratic plane `ℚ(√d)²` for positive
nonsquare `d`) admits a fractional coloring of weight `7 / 2` (pullback of `ud7FractionalColoring`). -/
theorem q_sqrt_d_udg_chi_f_le_seven_halves {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (d t : ℤ) (hdiv : (7 : ℤ) ∣ t ^ 2 - d) (hndiv : ¬ (7 : ℤ) ∣ t)
    (pts : V → QuadExt d × QuadExt d) (hUDG : IsUnitDistanceEmbedding G pts) :
    ∃ fc : FractionalColoring G, fc.totalWeight = 7 / 2 := by
  obtain ⟨Φ, hΦ⟩ := q_sqrt_d_plane_hom_ud7 d t hdiv hndiv
  let hom : G →g UD7 := ⟨fun v => Φ (pts v), fun hadj => hΦ _ _ (hUDG.2 hadj)⟩
  exact ⟨ud7FractionalColoring.ofGraphHom hom,
    (FractionalColoring.ofGraphHom_totalWeight hom ud7FractionalColoring).trans
      ud7FractionalColoring_totalWeight⟩

/-- Corollary at `d = 11`: every finite unit-distance graph in `ℚ(√11)²` satisfies `χ_f(G) ≤ 7 / 2`. -/
theorem q_sqrt11_udg_chi_f_le_seven_halves {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (pts : V → QuadExt 11 × QuadExt 11)
    (hUDG : IsUnitDistanceEmbedding G pts) :
    ∃ fc : FractionalColoring G, fc.totalWeight = 7 / 2 :=
  q_sqrt_d_udg_chi_f_le_seven_halves 11 2 (by decide) (by decide) pts hUDG

/-- Dyadic `𝒪_π`-integrality for the local field `ℚ₂(ω₁, π)` (`c₀, c₁, c₂, c₃ ∈ ℚ_[2]`):
if `(c₀² + c₀ c₁ + c₁²) + 2(c₂² + c₂ c₃ + c₃²) + 2(c₀ c₂ + c₁ c₂ + c₁ c₃) = 1`, then
all four coordinates lie in `ℤ_[2]` and `(c̄₀, c̄₁) ≠ (0, 0)` in `ZMod 2 × ZMod 2`. -/
theorem padic2_biquadK_unit_step {c₀ c₁ c₂ c₃ : ℚ_[2]}
    (h : (c₀ ^ 2 + c₀ * c₁ + c₁ ^ 2) + 2 * (c₂ ^ 2 + c₂ * c₃ + c₃ ^ 2) +
      2 * (c₀ * c₂ + c₁ * c₂ + c₁ * c₃) = 1) :
    ∃ h0 : ‖c₀‖ ≤ 1, ∃ h1 : ‖c₁‖ ≤ 1, ‖c₂‖ ≤ 1 ∧ ‖c₃‖ ≤ 1 ∧
      (PadicInt.toZMod (mkPadicInt c₀ h0), PadicInt.toZMod (mkPadicInt c₁ h1)) ≠ (0, 0) := by
  have hq2_zero : ∀ u v : ZMod 2, u ^ 2 + u * v + v ^ 2 = 0 → u = 0 ∧ v = 0 := by decide
  have hq2_one : ∀ u v : ZMod 2, u ^ 2 + u * v + v ^ 2 = 1 → (u, v) ≠ (0, 0) := by decide
  have hker2 : ∀ z : ℤ_[2], PadicInt.toZMod z = 0 → ‖z‖ < 1 :=
    fun _ hz => padicInt_norm_lt_one_of_toZMod_eq_zero hz
  have hn2 : ‖(2 : ℚ_[2])‖ = (2 : ℝ)⁻¹ := by simpa using (Padic.norm_p (p := 2))
  have hle_all : ‖c₀‖ ≤ 1 ∧ ‖c₁‖ ≤ 1 ∧ ‖c₂‖ ≤ 1 ∧ ‖c₃‖ ≤ 1 := by
    by_contra hnot
    let ma := max ‖c₀‖ ‖c₁‖
    let mb := max ‖c₂‖ ‖c₃‖
    have hgt1 : 1 < max ma mb := by
      by_contra hle1
      push Not at hle1
      have hma : ma ≤ 1 := le_trans (le_max_left _ _) hle1
      have hmb : mb ≤ 1 := le_trans (le_max_right _ _) hle1
      exact hnot ⟨le_trans (le_max_left _ _) hma, le_trans (le_max_right _ _) hma,
        le_trans (le_max_left _ _) hmb, le_trans (le_max_right _ _) hmb⟩
    rcases le_or_gt mb ma with hba | hab
    · -- Case 1: `ma ≥ mb` and `ma > 1`. Clear by `2^s` (`‖2^s‖ = ma⁻¹`).
      have hma1 : 1 < ma := by rwa [max_eq_left hba] at hgt1
      have hclear : ∃ s : ℕ, 1 ≤ s ∧ ‖(2 : ℚ_[2]) ^ s‖ = ma⁻¹ ∧
          (‖(2 : ℚ_[2]) ^ s * c₀‖ = 1 ∨ ‖(2 : ℚ_[2]) ^ s * c₁‖ = 1) := by
        rcases le_total ‖c₁‖ ‖c₀‖ with hle | hle
        · have h1 : 1 < ‖c₀‖ := by rwa [show ma = ‖c₀‖ from max_eq_left hle] at hma1
          obtain ⟨s, hs1, hsc, hps⟩ := padic_exists_clear_pow h1
          exact ⟨s, hs1, by rwa [show ma = ‖c₀‖ from max_eq_left hle], Or.inl hsc⟩
        · have h1 : 1 < ‖c₁‖ := by rwa [show ma = ‖c₁‖ from max_eq_right hle] at hma1
          obtain ⟨s, hs1, hsc, hps⟩ := padic_exists_clear_pow h1
          exact ⟨s, hs1, by rwa [show ma = ‖c₁‖ from max_eq_right hle], Or.inr hsc⟩
      obtain ⟨s, hs1, hps, hunit⟩ := hclear
      have hma_pos : 0 < ma := lt_trans zero_lt_one hma1
      have hu0 : ‖(2 : ℚ_[2]) ^ s * c₀‖ ≤ 1 := by
        rw [norm_mul, hps]; exact (inv_mul_le_one₀ hma_pos).mpr (le_max_left _ _)
      have hu1 : ‖(2 : ℚ_[2]) ^ s * c₁‖ ≤ 1 := by
        rw [norm_mul, hps]; exact (inv_mul_le_one₀ hma_pos).mpr (le_max_right _ _)
      have hu2 : ‖(2 : ℚ_[2]) ^ s * c₂‖ ≤ 1 := by
        rw [norm_mul, hps]; exact (inv_mul_le_one₀ hma_pos).mpr (le_trans (le_max_left _ _) hba)
      have hu3 : ‖(2 : ℚ_[2]) ^ s * c₃‖ ≤ 1 := by
        rw [norm_mul, hps]; exact (inv_mul_le_one₀ hma_pos).mpr (le_trans (le_max_right _ _) hba)
      let u0 : ℤ_[2] := ⟨(2 : ℚ_[2]) ^ s * c₀, hu0⟩
      let u1 : ℤ_[2] := ⟨(2 : ℚ_[2]) ^ s * c₁, hu1⟩
      let u2 : ℤ_[2] := ⟨(2 : ℚ_[2]) ^ s * c₂, hu2⟩
      let u3 : ℤ_[2] := ⟨(2 : ℚ_[2]) ^ s * c₃, hu3⟩
      have heq : (u0 ^ 2 + u0 * u1 + u1 ^ 2) + 2 * (u2 ^ 2 + u2 * u3 + u3 ^ 2) +
          2 * (u0 * u2 + u1 * u2 + u1 * u3) = ((2 : ℤ_[2]) ^ s) ^ 2 := by
        apply Subtype.ext
        change (((2 : ℚ_[2]) ^ s * c₀) ^ 2 + ((2 : ℚ_[2]) ^ s * c₀) * ((2 : ℚ_[2]) ^ s * c₁) +
          ((2 : ℚ_[2]) ^ s * c₁) ^ 2) + 2 * (((2 : ℚ_[2]) ^ s * c₂) ^ 2 +
          ((2 : ℚ_[2]) ^ s * c₂) * ((2 : ℚ_[2]) ^ s * c₃) + ((2 : ℚ_[2]) ^ s * c₃) ^ 2) +
          2 * (((2 : ℚ_[2]) ^ s * c₀) * ((2 : ℚ_[2]) ^ s * c₂) +
          ((2 : ℚ_[2]) ^ s * c₁) * ((2 : ℚ_[2]) ^ s * c₂) +
          ((2 : ℚ_[2]) ^ s * c₁) * ((2 : ℚ_[2]) ^ s * c₃)) = ((2 : ℚ_[2]) ^ s) ^ 2
        calc _ = ((2 : ℚ_[2]) ^ s) ^ 2 * ((c₀ ^ 2 + c₀ * c₁ + c₁ ^ 2) +
              2 * (c₂ ^ 2 + c₂ * c₃ + c₃ ^ 2) + 2 * (c₀ * c₂ + c₁ * c₂ + c₁ * c₃)) := by ring
          _ = ((2 : ℚ_[2]) ^ s) ^ 2 * 1 := by rw [h]
          _ = ((2 : ℚ_[2]) ^ s) ^ 2 := mul_one _
      have hm := congrArg PadicInt.toZMod heq
      simp only [map_add, map_mul, map_pow, map_ofNat] at hm
      have h20 : (2 : ZMod 2) = 0 := by decide
      rw [h20, zero_pow (by omega), zero_mul, zero_mul, add_zero, add_zero, zero_pow (by decide)] at hm
      obtain ⟨hz0, hz1⟩ := hq2_zero _ _ hm
      rcases hunit with h0 | h1
      · exact absurd h0 (ne_of_lt (hker2 u0 hz0))
      · exact absurd h1 (ne_of_lt (hker2 u1 hz1))
    · -- Case 2: `mb > ma` and `mb > 1`. Clear by `2^s` (`‖2^s‖ = mb⁻¹`), divide by `2`.
      have hmb1 : 1 < mb := by rwa [max_eq_right hab.le] at hgt1
      have hclear : ∃ s : ℕ, 1 ≤ s ∧ ‖(2 : ℚ_[2]) ^ s‖ = mb⁻¹ ∧
          (‖(2 : ℚ_[2]) ^ s * c₂‖ = 1 ∨ ‖(2 : ℚ_[2]) ^ s * c₃‖ = 1) := by
        rcases le_total ‖c₃‖ ‖c₂‖ with hle | hle
        · have h1 : 1 < ‖c₂‖ := by rwa [show mb = ‖c₂‖ from max_eq_left hle] at hmb1
          obtain ⟨s, hs1, hsc, hps⟩ := padic_exists_clear_pow h1
          exact ⟨s, hs1, by rwa [show mb = ‖c₂‖ from max_eq_left hle], Or.inl hsc⟩
        · have h1 : 1 < ‖c₃‖ := by rwa [show mb = ‖c₃‖ from max_eq_right hle] at hmb1
          obtain ⟨s, hs1, hsc, hps⟩ := padic_exists_clear_pow h1
          exact ⟨s, hs1, by rwa [show mb = ‖c₃‖ from max_eq_right hle], Or.inr hsc⟩
      obtain ⟨s, hs1, hps, hunit⟩ := hclear
      have hmb_pos : 0 < mb := lt_trans zero_lt_one hmb1
      have hu2 : ‖(2 : ℚ_[2]) ^ s * c₂‖ ≤ 1 := by
        rw [norm_mul, hps]; exact (inv_mul_le_one₀ hmb_pos).mpr (le_max_left _ _)
      have hu3 : ‖(2 : ℚ_[2]) ^ s * c₃‖ ≤ 1 := by
        rw [norm_mul, hps]; exact (inv_mul_le_one₀ hmb_pos).mpr (le_max_right _ _)
      have hc0_lt : ‖(2 : ℚ_[2]) ^ s * c₀‖ < 1 := by
        rw [norm_mul, hps]
        exact (inv_mul_lt_one₀ hmb_pos).mpr (lt_of_le_of_lt (le_max_left _ _) hab)
      have hc1_lt : ‖(2 : ℚ_[2]) ^ s * c₁‖ < 1 := by
        rw [norm_mul, hps]
        exact (inv_mul_lt_one₀ hmb_pos).mpr (lt_of_le_of_lt (le_max_right _ _) hab)
      have hc0_s1 : ‖(2 : ℚ_[2]) ^ (s - 1) * c₀‖ ≤ 1 := by
        have hlt : ‖(2 : ℚ_[2]) ^ s * c₀‖ ≤ (2 : ℝ)⁻¹ := by
          obtain ⟨k, hk⟩ := (PadicInt.norm_lt_one_iff_dvd ⟨(2 : ℚ_[2]) ^ s * c₀, hc0_lt.le⟩).mp hc0_lt
          have hval : (2 : ℚ_[2]) ^ s * c₀ = 2 * (k : ℚ_[2]) := congrArg Subtype.val hk
          rw [hval, norm_mul, hn2]
          exact mul_le_of_le_one_right (by norm_num) k.2
        have hpow : (2 : ℚ_[2]) ^ s = 2 * (2 : ℚ_[2]) ^ (s - 1) := by
          conv_lhs => rw [show s = (s - 1) + 1 by omega, pow_succ, mul_comm]
        rw [hpow, mul_assoc, norm_mul, hn2] at hlt
        nlinarith
      have hc1_s1 : ‖(2 : ℚ_[2]) ^ (s - 1) * c₁‖ ≤ 1 := by
        have hlt : ‖(2 : ℚ_[2]) ^ s * c₁‖ ≤ (2 : ℝ)⁻¹ := by
          obtain ⟨k, hk⟩ := (PadicInt.norm_lt_one_iff_dvd ⟨(2 : ℚ_[2]) ^ s * c₁, hc1_lt.le⟩).mp hc1_lt
          have hval : (2 : ℚ_[2]) ^ s * c₁ = 2 * (k : ℚ_[2]) := congrArg Subtype.val hk
          rw [hval, norm_mul, hn2]
          exact mul_le_of_le_one_right (by norm_num) k.2
        have hpow : (2 : ℚ_[2]) ^ s = 2 * (2 : ℚ_[2]) ^ (s - 1) := by
          conv_lhs => rw [show s = (s - 1) + 1 by omega, pow_succ, mul_comm]
        rw [hpow, mul_assoc, norm_mul, hn2] at hlt
        nlinarith
      let v0 : ℤ_[2] := ⟨(2 : ℚ_[2]) ^ (s - 1) * c₀, hc0_s1⟩
      let v1 : ℤ_[2] := ⟨(2 : ℚ_[2]) ^ (s - 1) * c₁, hc1_s1⟩
      let u2 : ℤ_[2] := ⟨(2 : ℚ_[2]) ^ s * c₂, hu2⟩
      let u3 : ℤ_[2] := ⟨(2 : ℚ_[2]) ^ s * c₃, hu3⟩
      have heq : 2 * (v0 ^ 2 + v0 * v1 + v1 ^ 2) + (u2 ^ 2 + u2 * u3 + u3 ^ 2) +
          2 * (v0 * u2 + v1 * u2 + v1 * u3) = (2 : ℤ_[2]) ^ (2 * s - 1) := by
        apply Subtype.ext
        change 2 * (((2 : ℚ_[2]) ^ (s - 1) * c₀) ^ 2 +
          ((2 : ℚ_[2]) ^ (s - 1) * c₀) * ((2 : ℚ_[2]) ^ (s - 1) * c₁) +
          ((2 : ℚ_[2]) ^ (s - 1) * c₁) ^ 2) + (((2 : ℚ_[2]) ^ s * c₂) ^ 2 +
          ((2 : ℚ_[2]) ^ s * c₂) * ((2 : ℚ_[2]) ^ s * c₃) + ((2 : ℚ_[2]) ^ s * c₃) ^ 2) +
          2 * (((2 : ℚ_[2]) ^ (s - 1) * c₀) * ((2 : ℚ_[2]) ^ s * c₂) +
          ((2 : ℚ_[2]) ^ (s - 1) * c₁) * ((2 : ℚ_[2]) ^ s * c₂) +
          ((2 : ℚ_[2]) ^ (s - 1) * c₁) * ((2 : ℚ_[2]) ^ s * c₃)) = (2 : ℚ_[2]) ^ (2 * s - 1)
        have hp1 : 2 * ((2 : ℚ_[2]) ^ (s - 1)) ^ 2 = (2 : ℚ_[2]) ^ (2 * s - 1) := by
          rw [← pow_mul, ← pow_succ']; congr 1; omega
        have hp2 : ((2 : ℚ_[2]) ^ s) ^ 2 = 2 * (2 : ℚ_[2]) ^ (2 * s - 1) := by
          rw [← pow_mul, ← pow_succ']; congr 1; omega
        have hp3 : (2 : ℚ_[2]) ^ (s - 1) * (2 : ℚ_[2]) ^ s = (2 : ℚ_[2]) ^ (2 * s - 1) := by
          rw [← pow_add]; congr 1; omega
        calc _ = (2 * ((2 : ℚ_[2]) ^ (s - 1)) ^ 2) * (c₀ ^ 2 + c₀ * c₁ + c₁ ^ 2) +
              ((2 : ℚ_[2]) ^ s) ^ 2 * (c₂ ^ 2 + c₂ * c₃ + c₃ ^ 2) +
              2 * ((2 : ℚ_[2]) ^ (s - 1) * (2 : ℚ_[2]) ^ s) * (c₀ * c₂ + c₁ * c₂ + c₁ * c₃) := by
              ring
          _ = (2 : ℚ_[2]) ^ (2 * s - 1) * ((c₀ ^ 2 + c₀ * c₁ + c₁ ^ 2) +
              2 * (c₂ ^ 2 + c₂ * c₃ + c₃ ^ 2) + 2 * (c₀ * c₂ + c₁ * c₂ + c₁ * c₃)) := by
              rw [hp1, hp2, hp3]; ring
          _ = (2 : ℚ_[2]) ^ (2 * s - 1) * 1 := by rw [h]
          _ = (2 : ℚ_[2]) ^ (2 * s - 1) := mul_one _
      have hm := congrArg PadicInt.toZMod heq
      simp only [map_add, map_mul, map_pow, map_ofNat] at hm
      have h20 : (2 : ZMod 2) = 0 := by decide
      rw [h20, zero_pow (by omega), zero_mul, zero_add, zero_mul, add_zero] at hm
      obtain ⟨hz2, hz3⟩ := hq2_zero _ _ hm
      rcases hunit with h2 | h3
      · exact absurd h2 (ne_of_lt (hker2 u2 hz2))
      · exact absurd h3 (ne_of_lt (hker2 u3 hz3))
  rcases hle_all with ⟨h0, h1, h2, h3⟩
  refine ⟨h0, h1, h2, h3, ?_⟩
  let u0 : ℤ_[2] := ⟨c₀, h0⟩
  let u1 : ℤ_[2] := ⟨c₁, h1⟩
  let u2 : ℤ_[2] := ⟨c₂, h2⟩
  let u3 : ℤ_[2] := ⟨c₃, h3⟩
  have heq : (u0 ^ 2 + u0 * u1 + u1 ^ 2) + 2 * (u2 ^ 2 + u2 * u3 + u3 ^ 2) +
      2 * (u0 * u2 + u1 * u2 + u1 * u3) = 1 := Subtype.ext h
  have hm := congrArg PadicInt.toZMod heq
  simp only [map_add, map_mul, map_pow, map_ofNat, map_one] at hm
  have h20 : (2 : ZMod 2) = 0 := by decide
  rw [h20, zero_mul, zero_mul, add_zero, add_zero] at hm
  exact hq2_one _ _ hm

/-- **Theorem 1.1(3) (`K² = ℚ(√3, √11)²` global 4-coloring, Fischer 1994):**
The entire infinite plane `UD(ℚ(√3, √11)²)` admits a proper 4-coloring via the dyadic valuation
ring `𝒪_π = ℤ₂[1, ω₁, π, πω₁]` of the ramified extension `ℚ₂(ω₁, i)` (containing the ramified
quadratic subextension `ℚ₂(i)`), whose unramified quadratic component `ℚ₂(ω₁)` supplies the
residue field `𝒪_π / (π) ≅ 𝔽₄`. -/
theorem k_plane_four_colorable :
    ∃ c : (BiquadK × BiquadK) → Fin 4,
      ∀ p q : BiquadK × BiquadK, sqDist p q = 1 → c p ≠ c q := by
  obtain ⟨r, hr⟩ := exists_padic2_sqrt33
  have hrq : (r : ℚ_[2]) ^ 2 = 33 := by
    rw [← PadicInt.coe_pow, hr, ← Nat.cast_ofNat (R := ℤ_[2]), PadicInt.coe_natCast, Nat.cast_ofNat]
  -- Embed `BiquadK` into `ℚ₂(√3)` via `x ↦ (u_x, v_x) = (a + d*r, b + c*r/3)`
  -- and express `dz = dx + i*dy` in the `ℚ₂`-basis `{1, ω₁, π, πω₁}`:
  let ux : BiquadK → ℚ_[2] := fun x => (x.a : ℚ_[2]) + (x.d : ℚ_[2]) * (r : ℚ_[2])
  let vx : BiquadK → ℚ_[2] := fun x => (x.b : ℚ_[2]) + (x.c : ℚ_[2]) * (r : ℚ_[2]) / 3
  let c0 : BiquadK × BiquadK → ℚ_[2] := fun p => ux p.1 - vx p.1 - ux p.2 - vx p.2
  let c1 : BiquadK × BiquadK → ℚ_[2] := fun p => 2 * vx p.1 + 2 * vx p.2
  let c2 : BiquadK × BiquadK → ℚ_[2] := fun p => vx p.1 + ux p.2
  let c3 : BiquadK × BiquadK → ℚ_[2] := fun p => -2 * vx p.1
  have hux_add : ∀ x y, ux (x + y) = ux x + ux y := fun x y => by
    simp only [ux, BiquadK.add_a, BiquadK.add_d, Rat.cast_add]; ring
  have hvx_add : ∀ x y, vx (x + y) = vx x + vx y := fun x y => by
    simp only [vx, BiquadK.add_b, BiquadK.add_c, Rat.cast_add]; ring
  have hux_neg : ∀ x, ux (-x) = -ux x := fun x => by
    simp only [ux, BiquadK.neg_a, BiquadK.neg_d, Rat.cast_neg]; ring
  have hvx_neg : ∀ x, vx (-x) = -vx x := fun x => by
    simp only [vx, BiquadK.neg_b, BiquadK.neg_c, Rat.cast_neg]; ring
  have hux_zero : ux 0 = 0 := by simp [ux]
  have hvx_zero : vx 0 = 0 := by simp [vx]
  have hc_add : ∀ p q,
      c0 (p + q) = c0 p + c0 q ∧ c1 (p + q) = c1 p + c1 q ∧
      c2 (p + q) = c2 p + c2 q ∧ c3 (p + q) = c3 p + c3 q := fun p q => by
    simp only [c0, c1, c2, c3, Prod.fst_add, Prod.snd_add, hux_add, hvx_add]
    exact ⟨by ring, by ring, by ring, by ring⟩
  have hc_neg : ∀ p,
      c0 (-p) = -c0 p ∧ c1 (-p) = -c1 p ∧ c2 (-p) = -c2 p ∧ c3 (-p) = -c3 p := fun p => by
    simp only [c0, c1, c2, c3, Prod.fst_neg, Prod.snd_neg, hux_neg, hvx_neg]
    exact ⟨by ring, by ring, by ring, by ring⟩
  let S : AddSubgroup (BiquadK × BiquadK) := {
    carrier := {p | ‖c0 p‖ ≤ 1 ∧ ‖c1 p‖ ≤ 1 ∧ ‖c2 p‖ ≤ 1 ∧ ‖c3 p‖ ≤ 1}
    zero_mem' := by simp [c0, c1, c2, c3, hux_zero, hvx_zero]
    add_mem' := fun {p q} hp hq => by
      obtain ⟨h0, h1, h2, h3⟩ := hc_add p q
      simp only [Set.mem_ofPred_eq, h0, h1, h2, h3]
      exact ⟨le_trans (Padic.nonarchimedean _ _) (max_le hp.1 hq.1),
             le_trans (Padic.nonarchimedean _ _) (max_le hp.2.1 hq.2.1),
             le_trans (Padic.nonarchimedean _ _) (max_le hp.2.2.1 hq.2.2.1),
             le_trans (Padic.nonarchimedean _ _) (max_le hp.2.2.2 hq.2.2.2)⟩
    neg_mem' := fun {p} hp => by
      obtain ⟨h0, h1, h2, h3⟩ := hc_neg p
      simp only [Set.mem_ofPred_eq, h0, h1, h2, h3, norm_neg]
      exact hp
  }
  let φ : S →+ (ZMod 2 × ZMod 2) := {
    toFun := fun p =>
      (PadicInt.toZMod (mkPadicInt (c0 p.1) p.2.1),
       PadicInt.toZMod (mkPadicInt (c1 p.1) p.2.2.1))
    map_zero' := by
      ext
      · exact toZMod_mkPadicInt_zero _ (by simp [c0, hux_zero, hvx_zero])
      · exact toZMod_mkPadicInt_zero _ (by simp [c1, hvx_zero])
    map_add' := fun p q => by
      obtain ⟨h0, h1, _, _⟩ := hc_add p.1 q.1
      ext
      · exact toZMod_mkPadicInt_add p.2.1 q.2.1 (p + q).2.1 h0
      · exact toZMod_mkPadicInt_add p.2.2.1 q.2.2.1 (p + q).2.2.1 h1
  }
  obtain ⟨Φ, hΦ⟩ := exists_coset_shift_map S φ
  refine ⟨fun p => ⟨2 * (Φ p).1.val + (Φ p).2.val,
    by have := (Φ p).1.val_lt; have := (Φ p).2.val_lt; omega⟩, ?_⟩
  intro p q hpq heq
  let d := p - q
  -- Express `dx^2 + dy^2 = 1` in `ℚ₂(√3)` coordinates `(ux, vx)` and then in `(c0, c1, c2, c3)`:
  have hsq_u : ux (d.1 ^ 2 + d.2 ^ 2) = ux d.1 ^ 2 + 3 * vx d.1 ^ 2 + ux d.2 ^ 2 + 3 * vx d.2 ^ 2 := by
    have hsq1 : ∀ x : BiquadK, ux (x ^ 2) = ux x ^ 2 + 3 * vx x ^ 2 := by
      intro x
      simp only [sq, ux, vx, BiquadK.mul_a, BiquadK.mul_d, Rat.cast_add, Rat.cast_mul, Rat.cast_ofNat]
      linear_combination -((x.c : ℚ_[2]) ^ 2 / 3 + (x.d : ℚ_[2]) ^ 2) * hrq
    rw [hux_add, hsq1 d.1, hsq1 d.2]
    ring
  have hsq_v : vx (d.1 ^ 2 + d.2 ^ 2) = 2 * ux d.1 * vx d.1 + 2 * ux d.2 * vx d.2 := by
    have hsq1 : ∀ x : BiquadK, vx (x ^ 2) = 2 * ux x * vx x := by
      intro x
      simp only [sq, ux, vx, BiquadK.mul_b, BiquadK.mul_c, Rat.cast_add, Rat.cast_mul, Rat.cast_ofNat]
      linear_combination -(2 * (x.c : ℚ_[2]) * (x.d : ℚ_[2]) / 3) * hrq
    rw [hvx_add, hsq1 d.1, hsq1 d.2]
  have hd_eq : d.1 ^ 2 + d.2 ^ 2 = 1 := hpq
  have hN0 : ux d.1 ^ 2 + 3 * vx d.1 ^ 2 + ux d.2 ^ 2 + 3 * vx d.2 ^ 2 = 1 := by
    rw [← hsq_u, hd_eq]; simp [ux]
  have hN1 : 2 * ux d.1 * vx d.1 + 2 * ux d.2 * vx d.2 = 0 := by
    rw [← hsq_v, hd_eq]; simp [vx]
  have hnorm_c :
      (c0 d ^ 2 + c0 d * c1 d + c1 d ^ 2) + 2 * (c2 d ^ 2 + c2 d * c3 d + c3 d ^ 2) +
        2 * (c0 d * c2 d + c1 d * c2 d + c1 d * c3 d) = 1 := by
    simp only [c0, c1, c2, c3]
    linear_combination hN0 + hN1
  obtain ⟨h0, h1, h2, h3, hne⟩ := padic2_biquadK_unit_step hnorm_c
  have hmem : p - q ∈ S := ⟨h0, h1, h2, h3⟩
  have hdiff : Φ p - Φ q ≠ 0 := by rw [hΦ p q hmem]; exact hne
  have hval : 2 * (Φ p).1.val + (Φ p).2.val = 2 * (Φ q).1.val + (Φ q).2.val :=
    congrArg Fin.val heq
  have h1lt := (Φ p).1.val_lt
  have h2lt := (Φ p).2.val_lt
  have h3lt := (Φ q).1.val_lt
  have h4lt := (Φ q).2.val_lt
  have hΦeq : Φ p = Φ q := by
    ext
    · exact ZMod.val_injective 2 (by omega)
    · exact ZMod.val_injective 2 (by omega)
  rw [hΦeq, sub_self] at hdiff
  exact hdiff rfl

end SubfieldTower

/-! ## 4. Theorem 1.2(2): Unit `C₅ ⊂ ℚ(√11)²`, Odd Girth `= 5`, & Bounds `[5/2, 7/2]` for the Supremum of `χ_f` over Finite Subgraphs -/

section UnitC5Q11

/-- **Odd girth ≥ 5 on `ℚ(√11)²`:** `UD(ℚ(√11)²)` is unconditionally triangle-free (since `3`
is not a square in `ℚ(√11)`). -/
theorem no_unit_triangle_in_Q_sqrt11 (p q r : QuadExt 11 × QuadExt 11)
    (hpq : sqDist p q = 1) (hpr : sqDist p r = 1) : sqDist q r ≠ 1 := by
  intro hqr
  let u := (q.1 - p.1, q.2 - p.2)
  let v := (r.1 - p.1, r.2 - p.2)
  have hu : u.1 ^ 2 + u.2 ^ 2 = 1 := by
    have : sqDist q p = 1 := (sqDist_comm q p).trans hpq
    exact this
  have hv : v.1 ^ 2 + v.2 ^ 2 = 1 := by
    have : sqDist r p = 1 := (sqDist_comm r p).trans hpr
    exact this
  have huv : (u.1 - v.1) ^ 2 + (u.2 - v.2) ^ 2 = 1 := by
    have h1 : u.1 - v.1 = q.1 - r.1 := by simp [u, v]
    have h2 : u.2 - v.2 = q.2 - r.2 := by simp [u, v]
    rw [h1, h2]
    exact hqr
  have hdot : 2 * (u.1 * v.1 + u.2 * v.2) = 1 := by
    have h : (u.1 ^ 2 + u.2 ^ 2) + (v.1 ^ 2 + v.2 ^ 2) - ((u.1 - v.1) ^ 2 + (u.2 - v.2) ^ 2) =
        2 * (u.1 * v.1 + u.2 * v.2) := by ring
    rw [hu, hv, huv] at h
    linear_combination -h
  let z : QuadExt 11 := 2 * (u.1 * v.2 - u.2 * v.1)
  have hzsq : z ^ 2 = 1 + 1 + 1 := by
    have hid : z ^ 2 + (2 * (u.1 * v.1 + u.2 * v.2)) ^ 2 =
        4 * (u.1 ^ 2 + u.2 ^ 2) * (v.1 ^ 2 + v.2 ^ 2) := by
      simp only [z]; ring
    rw [hu, hv, hdot] at hid
    linear_combination hid
  have ha : z.a ^ 2 + 11 * z.b ^ 2 = 3 := by
    have := congrArg QuadExt.a hzsq
    simp only [sq, QuadExt.mul_a, QuadExt.add_a, QuadExt.one_a, Int.cast_ofNat] at this
    linarith
  have hb : 2 * z.a * z.b = 0 := by
    have := congrArg QuadExt.b hzsq
    simp only [sq, QuadExt.mul_b, QuadExt.add_b, QuadExt.one_b] at this
    linarith
  rcases mul_eq_zero.mp (show z.a * z.b = 0 by linarith) with ha0 | hb0
  · have : (11 * z.b) ^ 2 = 33 := by
      rw [ha0] at ha; linarith
    exact rat_sq_ne_33 (11 * z.b) this
  · have : z.a ^ 2 = 3 := by
      rw [hb0] at ha; linarith
    exact rat_sq_ne_3 z.a this

/-- The 5-cycle `C₅` on `Fin 5`. -/
def cycle5Edges : List (Nat × Nat) :=
  [(0, 1), (1, 2), (2, 3), (3, 4), (0, 4)]

abbrev cycle5Graph : SimpleGraph (Fin 5) :=
  graphOfEdgeList 5 cycle5Edges

/-- Explicit denominator-10 unit `C₅` in `ℚ(√11)²` from Theorem 1.2(2) of the companion paper. -/
def ptsC5_Q11 : Fin 5 → QuadExt 11 × QuadExt 11
  | 0 => (⟨0, 0⟩, ⟨0, 0⟩)
  | 1 => (⟨0, 0⟩, ⟨1, 0⟩)
  | 2 => (⟨0, 0⟩, ⟨2, 0⟩)
  | 3 => (⟨3 / 5, 0⟩, ⟨6 / 5, 0⟩)
  | 4 => (⟨3 / 10, 1 / 5⟩, ⟨3 / 5, -1 / 10⟩)

/-- **Theorem 1.2(2a):** `ptsC5_Q11` is an exact induced unit-distance embedding of `C₅`
in `ℚ(√11)²`. -/
theorem unit_C5_in_Q_sqrt11 : IsInducedUnitDistanceEmbedding cycle5Graph ptsC5_Q11 := by
  refine ⟨?_, ?_⟩
  · intro u v h
    fin_cases u <;> fin_cases v <;>
      first
        | rfl
        | (exfalso; simp only [ptsC5_Q11, Prod.mk.injEq, QuadExt.mk.injEq] at h; norm_num at h)
  · intro u v huv
    fin_cases u <;> fin_cases v <;>
      first
        | exact absurd rfl huv
        | (simp only [cycle5Graph, graphOfEdgeList, edgeListAdjBool, cycle5Edges, sqDist, sq,
            ptsC5_Q11, QuadExt.ext_iff, QuadExt.add_a, QuadExt.add_b, QuadExt.mul_a,
            QuadExt.mul_b, QuadExt.sub_a, QuadExt.sub_b, QuadExt.one_a, QuadExt.one_b,
            Int.cast_ofNat]
           norm_num)

/-- Lifting `unit_C5_in_Q_sqrt11` via `QuadExt.toReal_injective` into `ℝ × ℝ`. -/
theorem unit_C5_in_real :
    IsInducedUnitDistanceEmbedding cycle5Graph
      (fun v => (QuadExt.toReal (D := 11) (by norm_num) (ptsC5_Q11 v).1,
                 QuadExt.toReal (D := 11) (by norm_num) (ptsC5_Q11 v).2)) :=
  unit_C5_in_Q_sqrt11.map (QuadExt.toReal (D := 11) (by norm_num))
    (QuadExt.toReal_injective (by norm_num) (by simpa using rat_sq_ne_11))

def cycle5PrimalSets : List (List Nat × Nat) :=
  [([0, 2], 1), ([1, 3], 1), ([2, 4], 1), ([3, 0], 1), ([4, 1], 1)]

theorem check_cycle5Primal : checkPrimalCert 5 (edgeListAdjBool cycle5Edges) 2 cycle5PrimalSets = true := by
  decide

def cycle5DualTree : IndepBoundTree :=
  .cover 1 [.c5 1 0 1 2 3 4]

theorem check_cycle5Dual :
    checkIndepBound (edgeListAdjBool cycle5Edges) (fun _ => 1) (List.range 5) 2 cycle5DualTree = true := by
  decide

theorem graphOfEdgeList_adj {n : ℕ} {edges : List (Nat × Nat)} (u v : Fin n) :
    edgeListAdjBool edges u.val v.val = true ↔ (graphOfEdgeList n edges).Adj u v :=
  Iff.rfl

/-- **Theorem 1.2(2b):** Exact `χ_f(C₅) = 5 / 2` supplies the lower endpoint of the
`[5/2, 7/2]` bracket for the supremum over finite unit-distance subgraphs of `ℚ(√11)²`. -/
theorem cycle5_chi_f_exact : HasFractionalChromaticNumber cycle5Graph (5 / 2) := by
  refine hasFractionalChromaticNumber_of_primal_dual
    (fractionalColoringOfCert (G := cycle5Graph) (edgeListAdjBool cycle5Edges)
      graphOfEdgeList_adj 2 cycle5PrimalSets check_cycle5Primal)
    ?_
    (fractionalCliqueOfTree (G := cycle5Graph) (edgeListAdjBool cycle5Edges)
      graphOfEdgeList_adj (fun _ => 1) 2 (by decide) cycle5DualTree check_cycle5Dual)
    ?_
  · rw [fractionalColoringOfCert_totalWeight]; norm_num [cycle5PrimalSets]
  · rw [fractionalCliqueOfTree_totalWeight]; simp

end UnitC5Q11

/-! ## 5. Exact Geometric Benchmarks in `BiquadK ↪ ℝ²` (`K₃`, `M₇`, `G₁₀`, `M^(2)₁₀`, `MRVZ G₂₇`) -/

section GeometricBenchmarks

/-- Equilateral triangle `K₃` on `Fin 3`. -/
def k3Edges : List (Nat × Nat) := [(0, 1), (0, 2), (1, 2)]
abbrev K3Graph : SimpleGraph (Fin 3) := graphOfEdgeList 3 k3Edges

def ptsK3_Q3 : Fin 3 → QuadExt 3 × QuadExt 3
  | 0 => (⟨0, 0⟩, ⟨0, 0⟩)
  | 1 => (⟨1, 0⟩, ⟨0, 0⟩)
  | 2 => (⟨1 / 2, 0⟩, ⟨0, 1 / 2⟩)

theorem unit_K3_in_Q_sqrt3 : IsInducedUnitDistanceEmbedding K3Graph ptsK3_Q3 := by
  refine ⟨?_, ?_⟩
  · intro u v h
    fin_cases u <;> fin_cases v <;>
      first
        | rfl
        | (exfalso; simp only [ptsK3_Q3, Prod.mk.injEq, QuadExt.mk.injEq] at h; norm_num at h)
  · intro u v huv
    fin_cases u <;> fin_cases v <;>
      first
        | exact absurd rfl huv
        | (simp only [K3Graph, graphOfEdgeList, edgeListAdjBool, k3Edges, sqDist, sq,
            ptsK3_Q3, QuadExt.ext_iff, QuadExt.add_a, QuadExt.add_b, QuadExt.mul_a,
            QuadExt.mul_b, QuadExt.sub_a, QuadExt.sub_b, QuadExt.one_a, QuadExt.one_b,
            Int.cast_ofNat]
           norm_num)

theorem unit_K3_in_real :
    IsInducedUnitDistanceEmbedding K3Graph
      (fun v => (QuadExt.toReal (D := 3) (by norm_num) (ptsK3_Q3 v).1,
                 QuadExt.toReal (D := 3) (by norm_num) (ptsK3_Q3 v).2)) :=
  unit_K3_in_Q_sqrt3.map (QuadExt.toReal (D := 3) (by norm_num))
    (QuadExt.toReal_injective (by norm_num) (by simpa using rat_sq_ne_3))

theorem k3_chi_f_exact : HasFractionalChromaticNumber K3Graph 3 := by
  have hprimal : checkPrimalCert 3 (edgeListAdjBool k3Edges) 1 [([0], 1), ([1], 1), ([2], 1)] = true := by
    decide
  have hdual : checkIndepBound (edgeListAdjBool k3Edges) (fun _ => 1) (List.range 3) 1
      (.cover 1 [.tri 1 0 1 2]) = true := by decide
  refine hasFractionalChromaticNumber_of_primal_dual
    (fractionalColoringOfCert (G := K3Graph) (edgeListAdjBool k3Edges) graphOfEdgeList_adj
      1 [([0], 1), ([1], 1), ([2], 1)] hprimal) ?_
    (fractionalCliqueOfTree (G := K3Graph) (edgeListAdjBool k3Edges) graphOfEdgeList_adj
      (fun _ => 1) 1 (by decide) (.cover 1 [.tri 1 0 1 2]) hdual) ?_
  · rw [fractionalColoringOfCert_totalWeight]; norm_num
  · rw [fractionalCliqueOfTree_totalWeight]; simp

/-- The 7-vertex, 11-edge Moser spindle `M₇`. -/
def moserEdges : List (Nat × Nat) :=
  [(0, 1), (0, 2), (0, 4), (0, 5), (1, 2), (1, 3), (2, 3), (3, 6), (4, 5), (4, 6), (5, 6)]

abbrev MoserSpindle : SimpleGraph (Fin 7) := graphOfEdgeList 7 moserEdges

def ptsM7_Z12 : Fin 7 → BiquadZ × BiquadZ
  | 0 => (⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩)
  | 1 => (⟨12, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩)
  | 2 => (⟨6, 0, 0, 0⟩, ⟨0, 6, 0, 0⟩)
  | 3 => (⟨18, 0, 0, 0⟩, ⟨0, 6, 0, 0⟩)
  | 4 => (⟨10, 0, 0, 0⟩, ⟨0, 0, 2, 0⟩)
  | 5 => (⟨5, 0, 0, -1⟩, ⟨0, 5, 1, 0⟩)
  | 6 => (⟨15, 0, 0, -1⟩, ⟨0, 5, 3, 0⟩)

theorem check_ptsM7_Z12 :
    BiquadZ.checkInducedBiquadZ 7 12 (edgeListAdjBool moserEdges) ptsM7_Z12 = true := by
  decide

theorem moser_in_BiquadK :
    IsInducedUnitDistanceEmbedding MoserSpindle
      (fun v => ((ptsM7_Z12 v).1.toBiquadK 12, (ptsM7_Z12 v).2.toBiquadK 12)) :=
  BiquadZ.isInducedUDG_of_biquadZ (by decide) (edgeListAdjBool moserEdges) (fun _ _ => Iff.rfl)
    ptsM7_Z12 check_ptsM7_Z12

theorem moser_in_real :
    IsInducedUnitDistanceEmbedding MoserSpindle
      (fun v => (BiquadK.toReal ((ptsM7_Z12 v).1.toBiquadK 12),
                 BiquadK.toReal ((ptsM7_Z12 v).2.toBiquadK 12))) :=
  BiquadZ.isInducedUDG_real_of_biquadZ (by decide) (edgeListAdjBool moserEdges) (fun _ _ => Iff.rfl)
    ptsM7_Z12 check_ptsM7_Z12

def moserPrimalSets : List (List Nat × Nat) :=
  [([0, 3], 1), ([0, 6], 1), ([3, 4], 1), ([1, 4], 1), ([1, 5], 1), ([2, 5], 1), ([2, 6], 1)]

def moserDualTree : IndepBoundTree :=
  .cover 2 [.tri 1 0 1 2, .tri 1 1 2 3, .tri 1 0 4 5, .tri 1 4 5 6, .edge 1 3 6]

theorem check_moserPrimal :
    checkPrimalCert 7 (edgeListAdjBool moserEdges) 2 moserPrimalSets = true := by decide

theorem check_moserDual :
    checkIndepBound (edgeListAdjBool moserEdges) (fun _ => 1) (List.range 7) 2 moserDualTree = true := by
  decide

theorem moser_alpha_le_two (I : Finset (Fin 7)) (hI : IsIndepSet MoserSpindle I) : I.card ≤ 2 := by
  have h := checkIndepBound_sound (G := MoserSpindle) (edgeListAdjBool moserEdges)
    (fun _ _ => Iff.rfl) (fun _ => 1) moserDualTree (List.range 7) 2 check_moserDual I hI
    (fun x _ => List.mem_range.mpr x.isLt)
  simpa using h

theorem moser_chi_f_exact : HasFractionalChromaticNumber MoserSpindle (7 / 2) := by
  refine hasFractionalChromaticNumber_of_primal_dual
    (fractionalColoringOfCert (G := MoserSpindle) (edgeListAdjBool moserEdges)
      graphOfEdgeList_adj 2 moserPrimalSets check_moserPrimal) ?_
    (fractionalCliqueOfTree (G := MoserSpindle) (edgeListAdjBool moserEdges)
      graphOfEdgeList_adj (fun _ => 1) 2 (by decide) moserDualTree check_moserDual) ?_
  · rw [fractionalColoringOfCert_totalWeight]; norm_num [moserPrimalSets]
  · rw [fractionalCliqueOfTree_totalWeight]; simp

/-- The 10-vertex, 18-edge Golomb graph `G₁₀` (`α = 4`, exact `χ_f = 10 / 3`). -/
def golombEdges : List (Nat × Nat) :=
  [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (1, 2), (1, 6), (1, 7),
   (2, 3), (3, 4), (3, 8), (4, 5), (5, 6), (5, 9), (7, 8), (7, 9), (8, 9)]

abbrev GolombG10 : SimpleGraph (Fin 10) := graphOfEdgeList 10 golombEdges

def ptsG10_Z12 : Fin 10 → BiquadZ × BiquadZ
  | 0 => (⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩)
  | 1 => (⟨12, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩)
  | 2 => (⟨6, 0, 0, 0⟩, ⟨0, 6, 0, 0⟩)
  | 3 => (⟨-6, 0, 0, 0⟩, ⟨0, 6, 0, 0⟩)
  | 4 => (⟨-12, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩)
  | 5 => (⟨-6, 0, 0, 0⟩, ⟨0, -6, 0, 0⟩)
  | 6 => (⟨6, 0, 0, 0⟩, ⟨0, -6, 0, 0⟩)
  | 7 => (⟨2, 0, 0, 0⟩, ⟨0, 0, 2, 0⟩)
  | 8 => (⟨-1, 0, 0, -1⟩, ⟨0, 1, -1, 0⟩)
  | 9 => (⟨-1, 0, 0, 1⟩, ⟨0, -1, -1, 0⟩)

theorem check_ptsG10_Z12 :
    BiquadZ.checkInducedBiquadZ 10 12 (edgeListAdjBool golombEdges) ptsG10_Z12 = true := by
  decide

theorem golomb_in_real :
    IsInducedUnitDistanceEmbedding GolombG10
      (fun v => (BiquadK.toReal ((ptsG10_Z12 v).1.toBiquadK 12),
                 BiquadK.toReal ((ptsG10_Z12 v).2.toBiquadK 12))) :=
  BiquadZ.isInducedUDG_real_of_biquadZ (by decide) (edgeListAdjBool golombEdges) (fun _ _ => Iff.rfl)
    ptsG10_Z12 check_ptsG10_Z12

def golombWeights : Nat → Nat
  | 0 => 6 | 1 => 3 | 2 => 2 | 3 => 3 | 4 => 2 | 5 => 3 | 6 => 2 | 7 => 3 | 8 => 3 | 9 => 3 | _ => 0

def golombPrimalSets : List (List Nat × Nat) :=
  [([0, 7], 1), ([0, 8], 1), ([0, 9], 1), ([2, 4, 6, 7], 1), ([2, 4, 6, 8], 1),
   ([2, 4, 6, 9], 1), ([1, 3, 9], 1), ([3, 5, 7], 1), ([1, 5, 8], 1), ([1, 3, 5], 1)]

def golombDualTree : IndepBoundTree :=
  .branch 0
    (.cover 1 [.tri 3 7 8 9])
    (.branch 7
      (.cover 1 [.edge 2 2 3, .edge 1 3 4, .edge 1 4 5, .edge 2 5 6])
      (.branch 8
        (.cover 1 [.edge 2 4 5, .edge 1 5 6, .edge 1 6 1, .edge 2 1 2])
        (.branch 9
          (.cover 1 [.edge 2 6 1, .edge 1 1 2, .edge 1 2 3, .edge 2 3 4])
          (.cover 1 [.edge 2 1 2, .edge 1 1 6, .edge 2 3 4, .edge 1 2 3,
                     .edge 2 5 6, .edge 1 4 5]))))

theorem check_golombPrimal :
    checkPrimalCert 10 (edgeListAdjBool golombEdges) 3 golombPrimalSets = true := by decide

theorem check_golombDual :
    checkIndepBound (edgeListAdjBool golombEdges) golombWeights (List.range 10) 9 golombDualTree = true := by
  decide

/-- Golomb `G₁₀` has an independent set `{2, 4, 6, 7}` of size `4` (showing uniform weights give
only `10 / 4 = 5 / 2`), yet non-uniform weights `(6; 3,2,3,2,3,2; 3,3,3)` certify exact `χ_f = 10 / 3`. -/
theorem golomb_indep_four : IsIndepSet GolombG10 ({2, 4, 6, 7} : Finset (Fin 10)) := by
  decide

theorem golomb_chi_f_exact : HasFractionalChromaticNumber GolombG10 (10 / 3) := by
  refine hasFractionalChromaticNumber_of_primal_dual
    (fractionalColoringOfCert (G := GolombG10) (edgeListAdjBool golombEdges)
      graphOfEdgeList_adj 3 golombPrimalSets check_golombPrimal) ?_
    (fractionalCliqueOfTree (G := GolombG10) (edgeListAdjBool golombEdges)
      graphOfEdgeList_adj golombWeights 9 (by decide) golombDualTree check_golombDual) ?_
  · rw [fractionalColoringOfCert_totalWeight]; norm_num [golombPrimalSets]
  · rw [fractionalCliqueOfTree_totalWeight]
    have hsum : (∑ v : Fin 10, golombWeights v.val) = 30 := by decide
    rw [hsum]; norm_num

/-- Geometric 2-cap single-diamond graph `M^(2)₁₀` (`10` vertices, `17` edges, Theorem 3.1). -/
def geomM2Edges : List (Nat × Nat) :=
  [(0, 1), (0, 2), (0, 4), (0, 5), (0, 7), (0, 8), (1, 2), (1, 3), (2, 3),
   (3, 6), (3, 9), (4, 5), (4, 6), (5, 6), (7, 8), (7, 9), (8, 9)]

abbrev GeomM2_10 : SimpleGraph (Fin 10) := graphOfEdgeList 10 geomM2Edges

def ptsM2_Z12 : Fin 10 → BiquadZ × BiquadZ
  | 0 => (⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩)
  | 1 => (⟨12, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩)
  | 2 => (⟨6, 0, 0, 0⟩, ⟨0, 6, 0, 0⟩)
  | 3 => (⟨18, 0, 0, 0⟩, ⟨0, 6, 0, 0⟩)
  | 4 => (⟨10, 0, 0, 0⟩, ⟨0, 0, 2, 0⟩)
  | 5 => (⟨5, 0, 0, -1⟩, ⟨0, 5, 1, 0⟩)
  | 6 => (⟨15, 0, 0, -1⟩, ⟨0, 5, 3, 0⟩)
  | 7 => (⟨10, 0, 0, 0⟩, ⟨0, 0, -2, 0⟩)
  | 8 => (⟨5, 0, 0, 1⟩, ⟨0, 5, -1, 0⟩)
  | 9 => (⟨15, 0, 0, 1⟩, ⟨0, 5, -3, 0⟩)

theorem check_ptsM2_Z12 :
    BiquadZ.checkInducedBiquadZ 10 12 (edgeListAdjBool geomM2Edges) ptsM2_Z12 = true := by
  decide

theorem geomM2_in_real :
    IsInducedUnitDistanceEmbedding GeomM2_10
      (fun v => (BiquadK.toReal ((ptsM2_Z12 v).1.toBiquadK 12),
                 BiquadK.toReal ((ptsM2_Z12 v).2.toBiquadK 12))) :=
  BiquadZ.isInducedUDG_real_of_biquadZ (by decide) (edgeListAdjBool geomM2Edges) (fun _ _ => Iff.rfl)
    ptsM2_Z12 check_ptsM2_Z12

/-- MRVZ `G₂₇` (`27` vertices, `49` edges in `L_Moser ⊂ ℚ(√3, √11)²`, ordinary `χ = χ_f = 3`). -/
def mrvzG27Edges : List (Nat × Nat) :=
  [(0, 6), (1, 3), (1, 9), (2, 3), (3, 5), (3, 13), (4, 5), (4, 6), (4, 8), (4, 12),
   (4, 15), (4, 16), (4, 20), (5, 6), (5, 13), (5, 21), (6, 10), (6, 17), (7, 8), (8, 9),
   (8, 11), (8, 15), (8, 18), (8, 23), (9, 13), (9, 24), (11, 13), (11, 23), (12, 13),
   (12, 15), (13, 24), (13, 26), (14, 15), (14, 25), (16, 17), (16, 18), (16, 20), (18, 23),
   (19, 20), (19, 21), (20, 21), (20, 23), (21, 26), (22, 23), (22, 24), (23, 24), (23, 25),
   (24, 25), (24, 26)]

abbrev MRVZG27 : SimpleGraph (Fin 27) := graphOfEdgeList 27 mrvzG27Edges

def ptsG27_Z12 (v : Fin 27) : BiquadZ × BiquadZ :=
  match v.val with
  | 0 => (⟨56, 0, 0, 0⟩, ⟨0, 24, 4, 0⟩)
  | 1 => (⟨54, 0, 0, 0⟩, ⟨0, 24, 6, 0⟩)
  | 2 => (⟨47, 0, 0, -1⟩, ⟨0, 23, 1, 0⟩)
  | 3 => (⟨57, 0, 0, -1⟩, ⟨0, 23, 3, 0⟩)
  | 4 => (⟨55, 0, 0, -1⟩, ⟨0, 23, 5, 0⟩)
  | 5 => (⟨67, 0, 0, -1⟩, ⟨0, 23, 5, 0⟩)
  | 6 => (⟨61, 0, 0, -1⟩, ⟨0, 29, 5, 0⟩)
  | 7 => (⟨59, 0, 0, -1⟩, ⟨0, 17, 7, 0⟩)
  | 8 => (⟨65, 0, 0, -1⟩, ⟨0, 23, 7, 0⟩)
  | 9 => (⟨59, 0, 0, -1⟩, ⟨0, 29, 7, 0⟩)
  | 10 => (⟨64, 0, 0, -2⟩, ⟨0, 28, 2, 0⟩)
  | 11 => (⟨68, 0, 0, -2⟩, ⟨0, 22, 4, 0⟩)
  | 12 => (⟨50, 0, 0, -2⟩, ⟨0, 28, 4, 0⟩)
  | 13 => (⟨62, 0, 0, -2⟩, ⟨0, 28, 4, 0⟩)
  | 14 => (⟨66, 0, 0, -2⟩, ⟨0, 22, 6, 0⟩)
  | 15 => (⟨60, 0, 0, -2⟩, ⟨0, 28, 6, 0⟩)
  | 16 => (⟨52, 0, 0, -2⟩, ⟨0, 22, 8, 0⟩)
  | 17 => (⟨58, 0, 0, -2⟩, ⟨0, 28, 8, 0⟩)
  | 18 => (⟨62, 0, 0, -2⟩, ⟨0, 22, 10, 0⟩)
  | 19 => (⟨61, 0, 0, -3⟩, ⟨0, 15, 5, 0⟩)
  | 20 => (⟨55, 0, 0, -3⟩, ⟨0, 21, 5, 0⟩)
  | 21 => (⟨67, 0, 0, -3⟩, ⟨0, 21, 5, 0⟩)
  | 22 => (⟨53, 0, 0, -3⟩, ⟨0, 21, 7, 0⟩)
  | 23 => (⟨65, 0, 0, -3⟩, ⟨0, 21, 7, 0⟩)
  | 24 => (⟨59, 0, 0, -3⟩, ⟨0, 27, 7, 0⟩)
  | 25 => (⟨71, 0, 0, -3⟩, ⟨0, 27, 7, 0⟩)
  | _ => (⟨62, 0, 0, -4⟩, ⟨0, 26, 4, 0⟩)

theorem check_ptsG27_Z12 :
    BiquadZ.checkInducedBiquadZ 27 12 (edgeListAdjBool mrvzG27Edges) ptsG27_Z12 = true := by
  decide

theorem mrvzG27_in_real :
    IsInducedUnitDistanceEmbedding MRVZG27
      (fun v => (BiquadK.toReal ((ptsG27_Z12 v).1.toBiquadK 12),
                 BiquadK.toReal ((ptsG27_Z12 v).2.toBiquadK 12))) :=
  BiquadZ.isInducedUDG_real_of_biquadZ (by decide) (edgeListAdjBool mrvzG27Edges) (fun _ _ => Iff.rfl)
    ptsG27_Z12 check_ptsG27_Z12

def mrvzG27ColorVec (v : Fin 27) : Fin 3 :=
  match v.val with
  | 0 => 0 | 1 => 0 | 2 => 0 | 3 => 2 | 4 => 0 | 5 => 1 | 6 => 2 | 7 => 0 | 8 => 1
  | 9 => 2 | 10 => 0 | 11 => 2 | 12 => 1 | 13 => 0 | 14 => 0 | 15 => 2 | 16 => 1 | 17 => 0
  | 18 => 2 | 19 => 1 | 20 => 2 | 21 => 0 | 22 => 2 | 23 => 0 | 24 => 1 | 25 => 2 | _ => 2

theorem mrvzG27_three_coloring_valid :
    ∀ u v : Fin 27, MRVZG27.Adj u v → mrvzG27ColorVec u ≠ mrvzG27ColorVec v := by
  decide

/-- Explicit proper 3-coloring of MRVZ `G₂₇`. -/
def mrvzG27Coloring : MRVZG27.Coloring (Fin 3) :=
  SimpleGraph.Coloring.mk mrvzG27ColorVec (fun h => mrvzG27_three_coloring_valid _ _ h)

/-- Ordinary fractional chromatic number of MRVZ `G₂₇` is exact `3` (matching triangle `{3, 5, 13}`
and 3-coloring, contrasting with congruence-constrained `χ_gf(G₂₇) = 4`). -/
theorem mrvzG27_chi_f_exact : HasFractionalChromaticNumber MRVZG27 3 := by
  let w27 : Nat → Nat := fun v => if v == 3 || v == 5 || v == 13 then 1 else 0
  have hdual : checkIndepBound (edgeListAdjBool mrvzG27Edges) w27 (List.range 27) 1
      (.cover 1 [.tri 1 3 5 13]) = true := by decide
  refine hasFractionalChromaticNumber_of_primal_dual
    (FractionalColoring.ofColoring mrvzG27Coloring)
    (by rw [FractionalColoring.ofColoring_totalWeight]; norm_num)
    (fractionalCliqueOfTree (G := MRVZG27) (edgeListAdjBool mrvzG27Edges)
      graphOfEdgeList_adj w27 1 (by decide) (.cover 1 [.tri 1 3 5 13]) hdual) ?_
  rw [fractionalCliqueOfTree_totalWeight]
  have hsum : (∑ v : Fin 27, w27 v.val) = 3 := by decide
  rw [hsum]; norm_num

end GeometricBenchmarks

end HadwigerNelson
