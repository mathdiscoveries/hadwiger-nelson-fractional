/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import HadwigerNelson.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.Finite.Basic

public import Mathlib.Tactic.SimpRw

/-!
# Finite-Field Unit-Distance Torus Graphs `UD(𝔽₇²)` and `UD(𝔽₁₉²)`

Pure-kernel Lean 4 formalization of the finite-field components of **Theorem 1.2**:

1. **`UD7 : SimpleGraph (ZMod 7 × ZMod 7)`** (`49` vertices, `8`-regular, `196` edges):
   - Proves `-1` is a non-square in `𝔽₇`, `|E_r| = 8` for every nonzero norm shell `r ∈ 𝔽₇×`,
     `8`-regularity, vertex-transitivity, and triangle-freeness (`ud7_triangle_free`).
   - Constructs the `(7 : 2)`-coloring `ud7ColorSet` via `L(x, y) = x + 2y` and converts it
     to `ud7FractionalColoring` of total weight `7 / 2`.
   - Proves unconditionally `∀ I, IsIndepSet UD7 I → I.card ≤ 14` (`ud7_alpha_le_14`) via
     translation to `(0, 0) ∈ I` and a 55-leaf pure-kernel `IndepBoundTree` (covers using `C₅`s, edges and singletons),
     establishing exact **`HasFractionalChromaticNumber UD7 (7 / 2)`** (`ud7_chi_f_exact`).

2. **`UD19 : SimpleGraph (ZMod 19 × ZMod 19)`** (`361` vertices, `20`-regular, `3610` edges):
   - Proves `-1` is a non-square in `𝔽₁₉`, `𝔽₁₉[i]`-norm multiplicativity (`norm19_cmul`),
     algebraic transitivity of `SO₂(𝔽₁₉)` on every nonzero norm shell (`cmul19_trans_shell`),
     exact shell cardinalities `|E_0| = 1`, `|E_r| = 20` (`ud19_shell_card`), `20`-regularity
     (`ud19_regular`), and vertex-transitivity (`ud19_vertex_transitive`).
   - Formalizes the exact `19`-integer `SO₂(𝔽₁₉)`-invariant Cauchy–Schwarz shell kernel
     `g19Shell` (using `g19Table`), proves its self-convolution `conv19` is constant on every
     norm shell (`conv19_eq_of_norm19_eq`) and bounded above by `M_non = 18315` on all shells
     `r ∉ {0, 1}` (`conv19_le_18315`), and applies integer Cauchy–Schwarz to prove
     unconditionally **`∀ I, IsIndepSet UD19 I → I.card ≤ 99`** (`ud19_alpha_le_99`) and
     **`∀ fc : FractionalColoring UD19, 361 / 99 ≤ fc.totalWeight`** (`ud19_chi_f_ge_361_99`,
     strictly exceeding `7 / 2`).
-/

@[expose] public section

namespace HadwigerNelson

open Finset

/-! ## 1. The Finite-Field Torus Graph `UD(𝔽₇²)` (`49` vertices, exact `χ_f = 7/2`) -/

section FiniteFieldUD7

local instance : Fact (Nat.Prime 7) := ⟨by decide⟩

/-- Squared Euclidean norm `x^2 + y^2` in `𝔽₇²`. -/
def norm7 (p : ZMod 7 × ZMod 7) : ZMod 7 :=
  p.1 ^ 2 + p.2 ^ 2

/-- Complex multiplication in `𝔽₇[i] ≅ 𝔽₇²`. -/
def cmul7 (p q : ZMod 7 × ZMod 7) : ZMod 7 × ZMod 7 :=
  (p.1 * q.1 - p.2 * q.2, p.1 * q.2 + p.2 * q.1)

theorem ud7_neg_one_not_sq (a : ZMod 7) : a ^ 2 ≠ -1 := by
  revert a; decide

theorem norm7_neg (p : ZMod 7 × ZMod 7) : norm7 (-p) = norm7 p := by
  simp [norm7]

theorem norm7_cmul (p q : ZMod 7 × ZMod 7) : norm7 (cmul7 p q) = norm7 p * norm7 q := by
  simp only [norm7, cmul7]; ring

theorem norm7_eq_zero_iff (p : ZMod 7 × ZMod 7) : norm7 p = 0 ↔ p = 0 := by
  constructor
  · intro h
    rcases p with ⟨x, y⟩
    simp only [norm7] at h
    by_cases hy : y = 0
    · subst hy
      have hx2 : x ^ 2 = 0 := by simpa using h
      have hx : x = 0 := by exact sq_eq_zero_iff.mp hx2
      simp [hx]
    · exfalso
      have hdiv : (x * y⁻¹) ^ 2 = -1 := by
        have hy2 : y ^ 2 ≠ 0 := pow_ne_zero 2 hy
        have h1 : x ^ 2 = -(y ^ 2) := eq_neg_of_add_eq_zero_left h
        calc (x * y⁻¹) ^ 2 = x ^ 2 * (y ^ 2)⁻¹ := by ring
          _ = -(y ^ 2) * (y ^ 2)⁻¹ := by rw [h1]
          _ = -(y ^ 2 * (y ^ 2)⁻¹) := by ring
          _ = -1 := by rw [mul_inv_cancel₀ hy2]
      exact ud7_neg_one_not_sq (x * y⁻¹) hdiv
  · rintro rfl; simp [norm7]

/-- The 49-vertex unit-distance graph `UD(𝔽₇²)` on `ZMod 7 × ZMod 7`. -/
def UD7 : SimpleGraph (ZMod 7 × ZMod 7) where
  Adj u v := norm7 (u - v) = 1
  symm := ⟨fun u v h => by
    have : v - u = -(u - v) := by abel
    rw [this, norm7_neg]; exact h⟩
  loopless := ⟨fun u h => by
    simp only [sub_self, norm7, Prod.fst_zero, Prod.snd_zero] at h
    exact absurd h (by decide)⟩

instance instDecidableRelUD7 : DecidableRel UD7.Adj :=
  fun u v => inferInstanceAs (Decidable (norm7 (u - v) = 1))

/-- Translation by `t` is a graph automorphism of `UD7` (vertex-transitivity). -/
def ud7TransAut (t : ZMod 7 × ZMod 7) : UD7 ≃g UD7 where
  toFun p := p + t
  invFun p := p - t
  left_inv p := by ext <;> simp
  right_inv p := by ext <;> simp
  map_rel_iff' {u v} := by
    change norm7 ((u + t) - (v + t)) = 1 ↔ norm7 (u - v) = 1
    have h : (u + t) - (v + t) = u - v := by ext <;> simp
    rw [h]

theorem ud7_vertex_transitive (u v : ZMod 7 × ZMod 7) :
    ∃ φ : UD7 ≃g UD7, φ u = v :=
  ⟨ud7TransAut (v - u), by ext <;> simp [ud7TransAut]⟩

/-- Explicit representative on each nonzero norm shell of `𝔽₇²`. -/
def rep7 (r : ZMod 7) : ZMod 7 × ZMod 7 :=
  match r.val with
  | 1 => (1, 0)
  | 2 => (1, 1)
  | 3 => (1, 3)
  | 4 => (2, 0)
  | 5 => (1, 2)
  | 6 => (3, 2)
  | _ => (0, 0)

theorem norm7_rep7 (r : ZMod 7) (hr : r ≠ 0) : norm7 (rep7 r) = r := by
  revert hr; revert r; decide

theorem ud7_shell_card (r : ZMod 7) (hr : r ≠ 0) :
    (Finset.univ.filter fun p : ZMod 7 × ZMod 7 => norm7 p = r).card = 8 := by
  have hbij : ∀ s : ZMod 7, s ≠ 0 →
      (Finset.univ.filter fun p : ZMod 7 × ZMod 7 => norm7 p = s).card =
      (Finset.univ.filter fun p : ZMod 7 × ZMod 7 => norm7 p = 1).card := by
    intro s hs
    let q := rep7 s
    have hq : norm7 q = s := norm7_rep7 s hs
    let qinv : ZMod 7 × ZMod 7 := (q.1 * s⁻¹, -q.2 * s⁻¹)
    have hqinv_mul : ∀ p, cmul7 qinv (cmul7 q p) = p := by
      intro p
      have hss : (q.1 ^ 2 + q.2 ^ 2) * s⁻¹ = 1 := by
        have hq' : q.1 ^ 2 + q.2 ^ 2 = s := hq
        rw [hq', mul_inv_cancel₀ hs]
      ext
      · simp only [cmul7, qinv]
        calc (q.1 * s⁻¹) * (q.1 * p.1 - q.2 * p.2) - (-q.2 * s⁻¹) * (q.1 * p.2 + q.2 * p.1)
            = ((q.1 ^ 2 + q.2 ^ 2) * s⁻¹) * p.1 := by ring
          _ = p.1 := by rw [hss, one_mul]
      · simp only [cmul7, qinv]
        calc (q.1 * s⁻¹) * (q.1 * p.2 + q.2 * p.1) + (-q.2 * s⁻¹) * (q.1 * p.1 - q.2 * p.2)
            = ((q.1 ^ 2 + q.2 ^ 2) * s⁻¹) * p.2 := by ring
          _ = p.2 := by rw [hss, one_mul]
    have hmul_qinv : ∀ p, cmul7 q (cmul7 qinv p) = p := by
      intro p
      have hss : (q.1 ^ 2 + q.2 ^ 2) * s⁻¹ = 1 := by
        have hq' : q.1 ^ 2 + q.2 ^ 2 = s := hq
        rw [hq', mul_inv_cancel₀ hs]
      ext
      · simp only [cmul7, qinv]
        calc q.1 * (q.1 * s⁻¹ * p.1 - -q.2 * s⁻¹ * p.2) - q.2 * (q.1 * s⁻¹ * p.2 + -q.2 * s⁻¹ * p.1)
            = ((q.1 ^ 2 + q.2 ^ 2) * s⁻¹) * p.1 := by ring
          _ = p.1 := by rw [hss, one_mul]
      · simp only [cmul7, qinv]
        calc q.1 * (q.1 * s⁻¹ * p.2 + -q.2 * s⁻¹ * p.1) + q.2 * (q.1 * s⁻¹ * p.1 - -q.2 * s⁻¹ * p.2)
            = ((q.1 ^ 2 + q.2 ^ 2) * s⁻¹) * p.2 := by ring
          _ = p.2 := by rw [hss, one_mul]
    have hnorm_qinv : norm7 qinv = s⁻¹ := by
      have hq' : q.1 ^ 2 + q.2 ^ 2 = s := hq
      calc norm7 qinv = (q.1 ^ 2 + q.2 ^ 2) * (s⁻¹) ^ 2 := by simp [norm7, qinv]; ring
        _ = s * (s⁻¹ * s⁻¹) := by rw [hq', sq]
        _ = (s * s⁻¹) * s⁻¹ := by ring
        _ = s⁻¹ := by rw [mul_inv_cancel₀ hs, one_mul]
    refine Finset.card_bij (fun p _ => cmul7 qinv p) ?_ ?_ ?_
    · intro p hp
      rw [mem_filter] at hp ⊢
      refine ⟨mem_univ _, ?_⟩
      rw [norm7_cmul, hnorm_qinv, hp.2, inv_mul_cancel₀ hs]
    · intro p₁ _ p₂ _ heq
      have := congrArg (cmul7 q) heq
      rwa [hmul_qinv, hmul_qinv] at this
    · intro p hp
      rw [mem_filter] at hp
      refine ⟨cmul7 q p, mem_filter.mpr ⟨mem_univ _, ?_⟩, hqinv_mul p⟩
      rw [norm7_cmul, hq, hp.2, mul_one]
  have hzero : (Finset.univ.filter fun p : ZMod 7 × ZMod 7 => norm7 p = 0).card = 1 := by
    have heq : (Finset.univ.filter fun p : ZMod 7 × ZMod 7 => norm7 p = 0) = {(0 : ZMod 7 × ZMod 7)} := by
      ext p; simp [norm7_eq_zero_iff]
    rw [heq, card_singleton]
  have hpart :
      ∑ s : ZMod 7, (Finset.univ.filter fun p : ZMod 7 × ZMod 7 => norm7 p = s).card =
        Fintype.card (ZMod 7 × ZMod 7) := by
    rw [← Finset.card_eq_sum_card_fiberwise (f := norm7) (s := Finset.univ) (t := Finset.univ)
      (fun _ _ => mem_univ _), Finset.card_univ]
  have hcard49 : Fintype.card (ZMod 7 × ZMod 7) = 49 := by decide
  rw [hcard49, ← Finset.add_sum_erase _ _ (mem_univ (0 : ZMod 7)), hzero] at hpart
  have hsum_eq :
      ∑ s ∈ Finset.univ.erase (0 : ZMod 7),
        (Finset.univ.filter fun p : ZMod 7 × ZMod 7 => norm7 p = s).card =
      6 * (Finset.univ.filter fun p : ZMod 7 × ZMod 7 => norm7 p = 1).card := by
    rw [Finset.sum_congr rfl fun s hs => hbij s (mem_erase.mp hs).1, Finset.sum_const, smul_eq_mul]
    have h6 : (Finset.univ.erase (0 : ZMod 7)).card = 6 := by decide
    rw [h6]
  rw [hsum_eq] at hpart
  have h1 : (Finset.univ.filter fun p : ZMod 7 × ZMod 7 => norm7 p = 1).card = 8 := by omega
  rw [hbij r hr, h1]

theorem ud7_regular (u : ZMod 7 × ZMod 7) : (UD7.neighborFinset u).card = 8 := by
  have hbij : (UD7.neighborFinset u).card =
      (Finset.univ.filter fun p : ZMod 7 × ZMod 7 => norm7 p = 1).card := by
    refine Finset.card_bij (fun v _ => u - v) ?_ ?_ ?_
    · intro v hv
      rw [SimpleGraph.mem_neighborFinset] at hv
      exact mem_filter.mpr ⟨mem_univ _, hv⟩
    · intro v₁ _ v₂ _ heq
      have h := congrArg (fun x => u - x) heq
      simpa using h
    · intro p hp
      rw [mem_filter] at hp
      refine ⟨u - p, ?_, by abel⟩
      rw [SimpleGraph.mem_neighborFinset]
      change norm7 (u - (u - p)) = 1
      have h : u - (u - p) = p := by abel
      rw [h, hp.2]
  rw [hbij]
  exact ud7_shell_card 1 (by decide)

/-- `UD(𝔽₇²)` is triangle-free (since `3` is a non-square in `𝔽₇`). -/
theorem ud7_triangle_free (u v w : ZMod 7 × ZMod 7)
    (huv : UD7.Adj u v) (hvw : UD7.Adj v w) : ¬ UD7.Adj u w := by
  intro huw
  let a := v - u
  let b := w - u
  have ha : a.1 ^ 2 + a.2 ^ 2 = 1 := by
    have : a = -(u - v) := by simp [a]
    change norm7 a = 1; rw [this, norm7_neg]; exact huv
  have hb : b.1 ^ 2 + b.2 ^ 2 = 1 := by
    have : b = -(u - w) := by simp [b]
    change norm7 b = 1; rw [this, norm7_neg]; exact huw
  have hab : (a.1 - b.1) ^ 2 + (a.2 - b.2) ^ 2 = 1 := by
    have : a - b = v - w := by simp [a, b]
    change norm7 (a - b) = 1; rw [this]; exact hvw
  have hdot : 2 * (a.1 * b.1 + a.2 * b.2) = 1 := by
    have h : (a.1 ^ 2 + a.2 ^ 2) + (b.1 ^ 2 + b.2 ^ 2) - ((a.1 - b.1) ^ 2 + (a.2 - b.2) ^ 2)
        = 2 * (a.1 * b.1 + a.2 * b.2) := by ring
    rw [ha, hb, hab] at h
    linear_combination -h
  have hlag : (2 * (a.1 * b.2 - a.2 * b.1)) ^ 2 = 3 := by
    have hid : (2 * (a.1 * b.2 - a.2 * b.1)) ^ 2 + (2 * (a.1 * b.1 + a.2 * b.2)) ^ 2
        = 4 * (a.1 ^ 2 + a.2 ^ 2) * (b.1 ^ 2 + b.2 ^ 2) := by ring
    rw [ha, hb, hdot] at hid
    linear_combination hid
  have hno3 : ∀ z : ZMod 7, z ^ 2 ≠ 3 := by decide
  exact hno3 (2 * (a.1 * b.2 - a.2 * b.1)) hlag

/-- Linear projection `L(x, y) = x + 2y ∈ 𝔽₇` sending `UD(𝔽₇²)` into `K_{7/2} ≅ C̄₇`. -/
def ud7Proj (p : ZMod 7 × ZMod 7) : ZMod 7 :=
  p.1 + 2 * p.2

theorem ud7Proj_step_mem (d : ZMod 7 × ZMod 7) (hd : norm7 d = 1) :
    ud7Proj d ≠ 0 ∧ ud7Proj d ≠ 3 ∧ ud7Proj d ≠ 4 := by
  revert hd; revert d; decide

/-- Explicit `(7 : 2)`-coloring of `UD(𝔽₇²)` assigning `{L(p), L(p) + 3}` in `Fin 7`. -/
def ud7ColorSet (p : ZMod 7 × ZMod 7) : Finset (Fin 7) :=
  {⟨(ud7Proj p).val, ZMod.val_lt _⟩, ⟨(ud7Proj p + 3).val, ZMod.val_lt _⟩}

theorem ud7ColorSet_card (p : ZMod 7 × ZMod 7) : (ud7ColorSet p).card = 2 := by
  unfold ud7ColorSet
  rw [Finset.card_pair]
  intro h
  have hv : (ud7Proj p).val = (ud7Proj p + 3).val := congrArg Fin.val h
  have hz : ud7Proj p = ud7Proj p + 3 := (ZMod.val_injective 7) hv
  have h3 : (3 : ZMod 7) = 0 := by linear_combination -hz
  exact absurd h3 (by decide)

theorem ud7ColorSet_disjoint {u v : ZMod 7 × ZMod 7} (huv : UD7.Adj u v) :
    Disjoint (ud7ColorSet u) (ud7ColorSet v) := by
  have hstep := ud7Proj_step_mem (u - v) huv
  have hdiff : ud7Proj u - ud7Proj v = ud7Proj (u - v) := by
    change (u.1 + 2 * u.2) - (v.1 + 2 * v.2) = (u.1 - v.1) + 2 * (u.2 - v.2); ring
  rw [Finset.disjoint_left]
  intro c hcu hcv
  simp only [ud7ColorSet, mem_insert, mem_singleton] at hcu hcv
  rcases hcu with rfl | rfl <;> rcases hcv with h | h
  · have hz : ud7Proj u = ud7Proj v := ZMod.val_injective 7 (congrArg Fin.val h)
    exact hstep.1 (by rw [← hdiff, hz, sub_self])
  · have hz : ud7Proj u = ud7Proj v + 3 := ZMod.val_injective 7 (congrArg Fin.val h)
    exact hstep.2.1 (by rw [← hdiff, hz]; ring)
  · have hz : ud7Proj u + 3 = ud7Proj v := ZMod.val_injective 7 (congrArg Fin.val h)
    have h4 : (-3 : ZMod 7) = 4 := by decide
    exact hstep.2.2 (by rw [← hdiff, ← h4]; linear_combination hz)
  · have hz : ud7Proj u + 3 = ud7Proj v + 3 := ZMod.val_injective 7 (congrArg Fin.val h)
    exact hstep.1 (by rw [← hdiff]; linear_combination hz)

/-- Explicit primal `(7 : 2)` fractional coloring of `UD(𝔽₇²)` of total weight `7 / 2`. -/
def ud7FractionalColoring : FractionalColoring UD7 :=
  FractionalColoring.ofBfoldColoring (k := 7) (b := 2) (by decide)
    ud7ColorSet (fun p => (ud7ColorSet_card p).ge) (fun _ _ h => ud7ColorSet_disjoint h)

theorem ud7FractionalColoring_totalWeight : ud7FractionalColoring.totalWeight = 7 / 2 := by
  simpa [ud7FractionalColoring] using
    FractionalColoring.ofBfoldColoring_totalWeight (G := UD7) (k := 7) (b := 2) (by decide)
      ud7ColorSet (fun p => (ud7ColorSet_card p).ge) (fun _ _ h => ud7ColorSet_disjoint h)

/-- Pure-`Nat` adjacency oracle for `UD(𝔽₇²)` indexed on `0..48` via `u = 7 * x + y`. -/
def ud7AdjNat (u v : Nat) : Bool :=
  let dx := (u / 7 + 7 - v / 7) % 7
  let dy := (u % 7 + 7 - v % 7) % 7
  (dx * dx + dy * dy) % 7 == 1

/-- Indexing equivalence `Fin 49 ≃ ZMod 7 × ZMod 7`. -/
def fin49EquivV7 : Fin 49 ≃ ZMod 7 × ZMod 7 where
  toFun k := (((k.val / 7 : ℕ) : ZMod 7), ((k.val % 7 : ℕ) : ZMod 7))
  invFun p := ⟨7 * p.1.val + p.2.val, by have := p.1.val_lt; have := p.2.val_lt; omega⟩
  left_inv k := by
    apply Fin.ext
    have h1 : k.val / 7 < 7 := by omega
    have h2 : k.val % 7 < 7 := Nat.mod_lt _ (by decide)
    change 7 * (((k.val / 7 : ℕ) : ZMod 7).val) + (((k.val % 7 : ℕ) : ZMod 7).val) = k.val
    rw [ZMod.val_natCast_of_lt h1, ZMod.val_natCast_of_lt h2]
    omega
  right_inv p := by
    rcases p with ⟨x, y⟩
    have hx : x.val < 7 := x.val_lt
    have hy : y.val < 7 := y.val_lt
    ext
    · change (((7 * x.val + y.val) / 7 : ℕ) : ZMod 7) = x
      have hdiv : (7 * x.val + y.val) / 7 = x.val := by omega
      rw [hdiv, ZMod.natCast_zmod_val]
    · change (((7 * x.val + y.val) % 7 : ℕ) : ZMod 7) = y
      have hmod : (7 * x.val + y.val) % 7 = y.val := by omega
      rw [hmod, ZMod.natCast_zmod_val]

theorem ud7AdjNat_iff (u v : Fin 49) :
    ud7AdjNat u.val v.val = true ↔ UD7.Adj (fin49EquivV7 u) (fin49EquivV7 v) := by
  have hu1 : u.val / 7 < 7 := by omega
  have hv1 : v.val / 7 < 7 := by omega
  have hu2 : u.val % 7 < 7 := Nat.mod_lt _ (by decide)
  have hv2 : v.val % 7 < 7 := Nat.mod_lt _ (by decide)
  simp only [ud7AdjNat, beq_iff_eq, UD7, norm7, fin49EquivV7, Equiv.coe_fn_mk,
    Prod.fst_sub, Prod.snd_sub]
  have hdx : (((u.val / 7 + 7 - v.val / 7) % 7 : ℕ) : ZMod 7) =
      ((u.val / 7 : ℕ) : ZMod 7) - ((v.val / 7 : ℕ) : ZMod 7) := by
    rw [ZMod.natCast_mod]
    have hle : v.val / 7 ≤ u.val / 7 + 7 := by omega
    rw [Nat.cast_sub hle, Nat.cast_add]
    have h7 : ((7 : ℕ) : ZMod 7) = 0 := by decide
    rw [h7]; ring
  have hdy : (((u.val % 7 + 7 - v.val % 7) % 7 : ℕ) : ZMod 7) =
      ((u.val % 7 : ℕ) : ZMod 7) - ((v.val % 7 : ℕ) : ZMod 7) := by
    rw [ZMod.natCast_mod]
    have hle : v.val % 7 ≤ u.val % 7 + 7 := by omega
    rw [Nat.cast_sub hle, Nat.cast_add]
    have h7 : ((7 : ℕ) : ZMod 7) = 0 := by decide
    rw [h7]; ring
  set dx := (u.val / 7 + 7 - v.val / 7) % 7
  set dy := (u.val % 7 + 7 - v.val % 7) % 7
  rw [← hdx, ← hdy]
  constructor
  · intro h
    have hcast : (((dx * dx + dy * dy) % 7 : ℕ) : ZMod 7) = ((1 : ℕ) : ZMod 7) := by rw [h]
    rw [ZMod.natCast_mod, Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_one] at hcast
    simpa [sq] using hcast
  · intro h
    have hcast : (((dx * dx + dy * dy : ℕ) : ZMod 7)) = ((1 : ℕ) : ZMod 7) := by
      simpa [sq, Nat.cast_add, Nat.cast_mul] using h
    have hmod := (ZMod.natCast_eq_natCast_iff' (dx * dx + dy * dy) 1 7).mp hcast
    simpa using hmod

/-- The 40 non-neighbors of `(0, 0)` (index `0`) in `UD(𝔽₇²)`. -/
def ud7Cand0 : List Nat :=
  (List.range 49).filter fun u => u != 0 && !ud7AdjNat 0 u

/-- 55-leaf pure-kernel `IndepBoundTree` certifying that every independent set of `UD(𝔽₇²)`
avoiding `(0, 0)` and its `8` neighbors has size at most `13` (hence `α(UD(𝔽₇²)) ≤ 14`). -/
def ud7BoundTree : IndepBoundTree :=
  .branch 10
    (.branch 14
      (.cover 1 [.c5 1 4 41 25 13 46, .c5 1 8 24 23 39 27, .c5 1 28 29 48 32 44, .edge 1 12 45, .edge 1 18 34, .edge 1 31 38, .edge 1 35 36])
      (.branch 32
        (.cover 1 [.c5 1 2 18 30 23 35, .c5 1 4 5 12 13 46, .c5 1 8 24 36 29 45, .edge 1 15 34, .edge 1 21 27, .singleton 1 28, .singleton 1 38, .singleton 1 41])
        (.branch 34
          (.branch 24
            (.cover 1 [.c5 1 2 35 5 38 39, .edge 1 4 20, .edge 1 29 30, .edge 1 44 45, .singleton 1 13, .singleton 1 21, .singleton 1 48])
            (.branch 29
              (.cover 1 [.c5 1 2 35 5 38 39, .edge 1 12 13, .singleton 1 4, .singleton 1 8, .singleton 1 21, .singleton 1 23, .singleton 1 25, .singleton 1 31, .singleton 1 44])
              (.branch 5
                (.cover 1 [.edge 1 2 39, .edge 1 8 45, .edge 1 13 20, .edge 1 23 30, .singleton 1 21, .singleton 1 25, .singleton 1 31, .singleton 1 36, .singleton 1 44, .singleton 1 48])
                (.cover 1 [.c5 1 2 39 38 45 44, .edge 1 4 20, .edge 1 8 48, .edge 1 12 13, .edge 1 23 30, .edge 1 35 36, .singleton 1 21, .singleton 1 25, .singleton 1 31]))))
          (.branch 45
            (.cover 1 [.c5 1 2 18 25 41 35, .c5 1 23 24 36 27 39, .edge 1 4 5, .edge 1 13 20, .edge 1 15 31, .edge 1 21 28, .singleton 1 30, .singleton 1 48])
            (.branch 24
              (.cover 1 [.c5 1 2 18 30 46 39, .c5 1 4 20 29 48 41, .edge 1 5 35, .edge 1 21 27, .edge 1 28 44, .singleton 1 13, .singleton 1 15, .singleton 1 33, .singleton 1 38])
              (.branch 35
                (.cover 1 [.c5 1 4 20 27 39 46, .edge 1 8 15, .edge 1 12 13, .edge 1 18 25, .edge 1 29 30, .edge 1 31 38, .singleton 1 21, .singleton 1 33, .singleton 1 44, .singleton 1 48])
                (.branch 27
                  (.cover 1 [.c5 1 4 5 12 13 46, .edge 1 2 18, .edge 1 15 31, .edge 1 23 30, .edge 1 25 41, .edge 1 28 29, .singleton 1 33, .singleton 1 38, .singleton 1 44, .singleton 1 48])
                  (.branch 29
                    (.cover 1 [.c5 1 4 5 12 13 46, .edge 1 2 18, .edge 1 8 15, .edge 1 23 39, .edge 1 25 41, .edge 1 31 38, .singleton 1 21, .singleton 1 33, .singleton 1 44])
                    (.branch 4
                      (.cover 1 [.c5 1 2 18 30 23 39, .edge 1 8 15, .edge 1 12 13, .edge 1 21 28, .edge 1 31 38, .singleton 1 25, .singleton 1 33, .singleton 1 36, .singleton 1 44, .singleton 1 48])
                      (.branch 13
                        (.cover 1 [.c5 1 2 18 30 23 39, .edge 1 5 38, .edge 1 8 15, .edge 1 21 28, .edge 1 41 48, .singleton 1 31, .singleton 1 33, .singleton 1 36, .singleton 1 44])
                        (.branch 30
                          (.cover 1 [.edge 1 2 39, .edge 1 5 12, .edge 1 8 15, .edge 1 21 28, .edge 1 25 41, .singleton 1 20, .singleton 1 33, .singleton 1 36, .singleton 1 38, .singleton 1 44, .singleton 1 48])
                          (.branch 39
                            (.cover 1 [.edge 1 5 12, .edge 1 8 15, .edge 1 18 25, .edge 1 21 28, .edge 1 41 48, .singleton 1 20, .singleton 1 31, .singleton 1 33, .singleton 1 36, .singleton 1 44])
                            (.branch 2
                              (.cover 1 [.edge 1 5 12, .edge 1 8 15, .edge 1 21 28, .edge 1 25 41, .edge 1 31 38, .singleton 1 20, .singleton 1 23, .singleton 1 33, .singleton 1 36, .singleton 1 46, .singleton 1 48])
                              (.cover 1 [.edge 1 5 12, .edge 1 8 15, .edge 1 18 25, .edge 1 21 28, .edge 1 31 38, .edge 1 41 48, .singleton 1 20, .singleton 1 23, .singleton 1 33, .singleton 1 36, .singleton 1 44, .singleton 1 46]))))))))))))))
    (.branch 27
      (.branch 5
        (.cover 1 [.c5 1 2 3 45 46 9, .c5 1 13 22 15 31 43, .c5 1 18 25 24 23 30, .c5 1 28 29 48 32 44, .singleton 1 33, .singleton 1 41])
        (.branch 31
          (.cover 1 [.c5 1 2 3 4 41 35, .c5 1 12 13 22 29 45, .edge 1 9 25, .edge 1 14 33, .edge 1 17 18, .edge 1 28 44, .singleton 1 23, .singleton 1 46, .singleton 1 48])
          (.branch 45
            (.cover 1 [.c5 1 2 9 25 41 35, .c5 1 14 15 22 23 30, .edge 1 13 43, .edge 1 17 18, .edge 1 28 47, .edge 1 32 48, .singleton 1 4, .singleton 1 24])
            (.branch 2
              (.branch 22
                (.cover 1 [.c5 1 17 24 25 32 33, .edge 1 4 46, .edge 1 28 47, .singleton 1 12, .singleton 1 30, .singleton 1 43, .singleton 1 48])
                (.cover 1 [.c5 1 4 41 25 13 46, .c5 1 17 24 23 30 29, .edge 1 28 47, .edge 1 32 33, .singleton 1 12, .singleton 1 15, .singleton 1 38, .singleton 1 43, .singleton 1 48]))
              (.branch 22
                (.cover 1 [.c5 1 9 25 18 30 46, .c5 1 28 44 32 48 47, .edge 1 3 4, .edge 1 12 24, .edge 1 14 33, .singleton 1 17, .singleton 1 35, .singleton 1 43])
                (.branch 25
                  (.cover 1 [.c5 1 14 30 29 17 33, .edge 1 3 4, .edge 1 23 35, .edge 1 28 44, .edge 1 46 47, .singleton 1 12, .singleton 1 15, .singleton 1 38, .singleton 1 43, .singleton 1 48])
                  (.branch 30
                    (.cover 1 [.c5 1 28 35 41 48 47, .edge 1 3 4, .edge 1 12 13, .edge 1 17 24, .edge 1 32 33, .edge 1 43 44, .singleton 1 9, .singleton 1 15, .singleton 1 38])
                    (.branch 17
                      (.cover 1 [.c5 1 4 41 48 47 46, .edge 1 3 15, .edge 1 12 13, .edge 1 23 35, .edge 1 28 44, .singleton 1 9, .singleton 1 14, .singleton 1 32, .singleton 1 38, .singleton 1 43])
                      (.branch 28
                        (.cover 1 [.edge 1 3 4, .edge 1 9 46, .edge 1 12 13, .edge 1 14 15, .edge 1 23 24, .edge 1 32 33, .edge 1 41 48, .singleton 1 18, .singleton 1 38, .singleton 1 43])
                        (.branch 46
                          (.cover 1 [.edge 1 3 15, .edge 1 12 24, .edge 1 14 33, .edge 1 23 35, .edge 1 29 48, .edge 1 32 44, .singleton 1 18, .singleton 1 38, .singleton 1 41, .singleton 1 43])
                          (.cover 1 [.edge 1 3 4, .edge 1 12 13, .edge 1 14 15, .edge 1 23 24, .edge 1 29 48, .edge 1 32 33, .edge 1 35 41, .edge 1 43 44, .singleton 1 9, .singleton 1 18, .singleton 1 38, .singleton 1 47])))))))))))
      (.branch 29
        (.branch 2
          (.branch 31
            (.cover 1 [.c5 1 4 5 12 13 46, .c5 1 25 26 33 34 41, .edge 1 11 23, .singleton 1 8, .singleton 1 21])
            (.branch 12
              (.cover 1 [.c5 1 25 26 33 34 41, .edge 1 4 46, .edge 1 8 15, .singleton 1 23, .singleton 1 32, .singleton 1 38, .singleton 1 43, .singleton 1 47])
              (.cover 1 [.c5 1 4 41 25 13 46, .edge 1 5 38, .edge 1 8 15, .edge 1 11 23, .edge 1 26 33, .edge 1 34 43, .singleton 1 21, .singleton 1 24, .singleton 1 32, .singleton 1 47])))
          (.cover 1 [.c5 1 3 4 5 14 15, .c5 1 8 9 21 12 24, .c5 1 11 18 25 32 44, .c5 1 13 43 31 47 46, .c5 1 23 35 26 38 39, .edge 1 33 34, .singleton 1 41]))
        (.branch 46
          (.branch 24
            (.cover 1 [.c5 1 2 14 20 32 44, .c5 1 5 35 41 22 38, .edge 1 3 15, .edge 1 11 18, .edge 1 21 28, .edge 1 26 33, .singleton 1 43, .singleton 1 48])
            (.cover 1 [.c5 1 2 3 36 43 44, .c5 1 5 12 11 18 17, .c5 1 8 15 22 41 48, .c5 1 25 26 38 31 32, .edge 1 14 20, .edge 1 21 28, .edge 1 23 35, .singleton 1 33]))
          (.branch 2
            (.branch 24
              (.branch 22
                (.cover 1 [.c5 1 4 5 47 48 11, .edge 1 20 32, .edge 1 26 33, .edge 1 28 34, .singleton 1 30, .singleton 1 43, .singleton 1 45])
                (.cover 1 [.c5 1 4 5 47 48 11, .edge 1 13 20, .edge 1 15 34, .edge 1 21 28, .edge 1 26 33, .edge 1 38 45, .singleton 1 30, .singleton 1 32, .singleton 1 41, .singleton 1 43]))
              (.branch 22
                (.branch 32
                  (.cover 1 [.edge 1 4 5, .edge 1 8 45, .edge 1 11 12, .edge 1 28 34, .edge 1 36 43, .singleton 1 17, .singleton 1 26, .singleton 1 30, .singleton 1 47])
                  (.cover 1 [.c5 1 4 5 47 48 11, .edge 1 8 45, .edge 1 17 33, .edge 1 25 26, .edge 1 28 34, .edge 1 30 31, .edge 1 36 43, .singleton 1 12, .singleton 1 20]))
                (.branch 31
                  (.cover 1 [.c5 1 4 5 12 13 20, .c5 1 25 26 33 34 41, .edge 1 8 45, .edge 1 11 23, .edge 1 21 28, .singleton 1 17, .singleton 1 36, .singleton 1 48])
                  (.branch 5
                    (.cover 1 [.c5 1 8 15 34 33 45, .edge 1 11 23, .edge 1 13 20, .edge 1 21 28, .edge 1 25 26, .edge 1 32 48, .edge 1 36 43, .singleton 1 30, .singleton 1 41])
                    (.branch 33
                      (.cover 1 [.c5 1 4 11 12 13 20, .edge 1 8 15, .edge 1 21 28, .edge 1 23 30, .edge 1 25 41, .edge 1 36 43, .edge 1 47 48, .singleton 1 38])
                      (.cover 1 [.c5 1 4 11 12 13 20, .c5 1 8 15 34 41 48, .edge 1 21 28, .edge 1 23 30, .edge 1 25 26, .edge 1 36 43, .edge 1 38 45, .singleton 1 17, .singleton 1 32, .singleton 1 47]))))))
            (.branch 5
              (.branch 25
                (.cover 1 [.c5 1 3 15 31 43 36, .c5 1 8 45 44 11 48, .edge 1 21 22, .edge 1 23 30, .edge 1 28 34, .singleton 1 20, .singleton 1 33, .singleton 1 39])
                (.branch 32
                  (.cover 1 [.c5 1 3 15 8 24 36, .c5 1 13 22 41 34 43, .edge 1 9 21, .edge 1 11 18, .edge 1 23 30, .singleton 1 26, .singleton 1 28, .singleton 1 45])
                  (.branch 34
                    (.cover 1 [.c5 1 3 36 24 8 45, .edge 1 9 21, .edge 1 11 23, .edge 1 13 20, .edge 1 30 31, .singleton 1 22, .singleton 1 26, .singleton 1 39, .singleton 1 44, .singleton 1 48])
                    (.cover 1 [.c5 1 3 15 8 24 36, .c5 1 11 23 22 41 48, .edge 1 9 21, .edge 1 13 20, .edge 1 18 30, .edge 1 26 33, .edge 1 28 44, .edge 1 31 43, .singleton 1 39, .singleton 1 45]))))
              (.branch 24
                (.cover 1 [.c5 1 3 4 11 44 45, .c5 1 13 20 14 15 22, .c5 1 26 33 32 39 38, .c5 1 28 34 41 48 47, .edge 1 9 21, .edge 1 18 30, .singleton 1 35, .singleton 1 43])
                (.branch 32
                  (.cover 1 [.c5 1 3 4 11 12 45, .c5 1 8 9 21 14 15, .c5 1 13 22 41 34 43, .edge 1 17 18, .edge 1 23 30, .edge 1 26 35, .edge 1 28 47, .singleton 1 36, .singleton 1 38])
                  (.branch 11
                    (.branch 15
                      (.cover 1 [.edge 1 9 21, .edge 1 13 20, .edge 1 17 33, .edge 1 25 26, .edge 1 28 35, .edge 1 36 43, .edge 1 38 39, .singleton 1 30, .singleton 1 41, .singleton 1 45, .singleton 1 47])
                      (.branch 33
                        (.cover 1 [.c5 1 9 21 22 13 25, .edge 1 3 36, .edge 1 28 35, .edge 1 30 31, .edge 1 38 39, .singleton 1 8, .singleton 1 20, .singleton 1 41, .singleton 1 43, .singleton 1 47])
                        (.cover 1 [.c5 1 9 21 22 13 25, .c5 1 28 34 43 31 47, .edge 1 3 36, .edge 1 8 45, .edge 1 14 20, .edge 1 26 35, .edge 1 38 39, .singleton 1 17, .singleton 1 30, .singleton 1 41])))
                    (.branch 15
                      (.cover 1 [.c5 1 4 20 13 25 41, .c5 1 12 21 28 44 45, .c5 1 23 35 26 38 39, .edge 1 17 18, .edge 1 36 43, .edge 1 47 48, .singleton 1 9, .singleton 1 30, .singleton 1 33])
                      (.branch 41
                        (.cover 1 [.c5 1 3 36 43 44 45, .c5 1 12 13 20 14 21, .c5 1 23 30 31 38 39, .edge 1 8 9, .edge 1 17 18, .edge 1 26 33, .edge 1 28 47])
                        (.cover 1 [.c5 1 3 36 43 44 45, .c5 1 9 21 12 13 25, .c5 1 14 30 18 17 33, .c5 1 22 23 35 26 38, .edge 1 4 20, .edge 1 8 48, .edge 1 28 34, .edge 1 31 47, .singleton 1 39])))))))))))

theorem check_ud7BoundTree :
    checkIndepBound ud7AdjNat (fun _ => 1) ud7Cand0 13 ud7BoundTree = true := by
  decide

/-- Every independent set of `UD(𝔽₇²)` has cardinality at most `14`. -/
theorem ud7_alpha_le_14 (I : Finset (ZMod 7 × ZMod 7)) (hI : IsIndepSet UD7 I) :
    I.card ≤ 14 := by
  rcases I.eq_empty_or_nonempty with rfl | ⟨u₀, hu₀⟩
  · simp
  · -- Translate `I` by `-u₀` so `0 ∈ I'`, then map to `Fin 49` via `fin49EquivV7.symm`.
    let I' : Finset (ZMod 7 × ZMod 7) := I.image fun p => p - u₀
    have hI'_card : I'.card = I.card := Finset.card_image_of_injective I (sub_left_injective)
    have h0_mem : (0 : ZMod 7 × ZMod 7) ∈ I' := by
      rw [mem_image]; exact ⟨u₀, hu₀, sub_self u₀⟩
    have hI'_indep : IsIndepSet UD7 I' := by
      intro x hx y hy hadj
      rw [mem_image] at hx hy
      obtain ⟨a, ha, rfl⟩ := hx
      obtain ⟨b, hb, rfl⟩ := hy
      have : (a - u₀) - (b - u₀) = a - b := by abel
      change norm7 ((a - u₀) - (b - u₀)) = 1 at hadj
      rw [this] at hadj
      exact hI ha hb hadj
    let G49 : SimpleGraph (Fin 49) := SimpleGraph.comap fin49EquivV7 UD7
    let J : Finset (Fin 49) := (I'.erase 0).image fin49EquivV7.symm
    have hJ_card : J.card = I.card - 1 := by
      rw [Finset.card_image_of_injective _ fin49EquivV7.symm.injective,
        Finset.card_erase_of_mem h0_mem, hI'_card]
    have hJ_indep : IsIndepSet G49 J := by
      intro x hx y hy hadj
      rw [mem_image] at hx hy
      obtain ⟨a, ha, rfl⟩ := hx
      obtain ⟨b, hb, rfl⟩ := hy
      have hadj' : UD7.Adj a b := by
        simpa [G49] using hadj
      exact hI'_indep (mem_of_mem_erase ha) (mem_of_mem_erase hb) hadj'
    have hJ_sub : ∀ x ∈ J, x.val ∈ ud7Cand0 := by
      intro x hx
      rw [mem_image] at hx
      obtain ⟨a, ha, rfl⟩ := hx
      rw [mem_erase] at ha
      rw [ud7Cand0, List.mem_filter]
      refine ⟨List.mem_range.mpr (fin49EquivV7.symm a).isLt, ?_⟩
      simp only [Bool.and_eq_true, bne_iff_ne, Bool.not_eq_true']
      have h0eq : fin49EquivV7 (0 : Fin 49) = (0 : ZMod 7 × ZMod 7) := by decide
      refine ⟨?_, ?_⟩
      · intro hval0
        have heq0 : fin49EquivV7.symm a = (0 : Fin 49) := Fin.ext hval0
        have ha0 : a = 0 := by
          calc a = fin49EquivV7 (fin49EquivV7.symm a) := (fin49EquivV7.apply_symm_apply a).symm
            _ = fin49EquivV7 0 := by rw [heq0]
            _ = 0 := h0eq
        exact ha.1 ha0
      · cases hbool : ud7AdjNat 0 (fin49EquivV7.symm a).val with
        | false => rfl
        | true =>
          exfalso
          have hadj0 : UD7.Adj (fin49EquivV7 (0 : Fin 49)) (fin49EquivV7 (fin49EquivV7.symm a)) :=
            (ud7AdjNat_iff 0 (fin49EquivV7.symm a)).mp hbool
          rw [h0eq, fin49EquivV7.apply_symm_apply] at hadj0
          exact hI'_indep h0_mem ha.2 hadj0
    have hbound := checkIndepBound_sound (G := G49) ud7AdjNat
      (fun u v => by simpa [G49] using ud7AdjNat_iff u v)
      (fun _ => 1) ud7BoundTree ud7Cand0 13 check_ud7BoundTree J hJ_indep hJ_sub
    have hsum : ∑ _x ∈ J, (1 : ℕ) = J.card := by simp
    rw [hsum, hJ_card] at hbound
    have hpos : 1 ≤ I.card := Finset.card_pos.mpr ⟨u₀, hu₀⟩
    omega

/-- Exact fractional chromatic number `χ_f(UD(𝔽₇²)) = 49 / 14 = 7 / 2`. -/
theorem ud7_chi_f_exact : HasFractionalChromaticNumber UD7 (7 / 2) := by
  refine hasFractionalChromaticNumber_of_primal_dual ud7FractionalColoring
    ud7FractionalColoring_totalWeight
    (FractionalClique.ofUniformAlpha 14 (by decide) ud7_alpha_le_14) ?_
  rw [FractionalClique.ofUniformAlpha_totalWeight]
  have h49 : Fintype.card (ZMod 7 × ZMod 7) = 49 := by decide
  rw [h49]
  norm_num

end FiniteFieldUD7

/-! ## 2. Pure-Integer `SO₂(𝔽₁₉)` Theorem: `α(UD(𝔽₁₉²)) ≤ 99` & `χ_f(UD(𝔽₁₉²)) ≥ 361/99` -/

section FiniteFieldUD19

local instance : Fact (Nat.Prime 19) := ⟨by decide⟩

/-- Squared Euclidean norm `x^2 + y^2` in `𝔽₁₉²`. -/
def norm19 (p : ZMod 19 × ZMod 19) : ZMod 19 :=
  p.1 ^ 2 + p.2 ^ 2

/-- Complex multiplication in `𝔽₁₉[i] ≅ 𝔽₁₉²`. -/
def cmul19 (p q : ZMod 19 × ZMod 19) : ZMod 19 × ZMod 19 :=
  (p.1 * q.1 - p.2 * q.2, p.1 * q.2 + p.2 * q.1)

theorem ud19_neg_one_not_sq (a : ZMod 19) : a ^ 2 ≠ -1 := by
  revert a; decide

theorem norm19_neg (p : ZMod 19 × ZMod 19) : norm19 (-p) = norm19 p := by
  simp [norm19]

theorem norm19_cmul (p q : ZMod 19 × ZMod 19) : norm19 (cmul19 p q) = norm19 p * norm19 q := by
  simp only [norm19, cmul19]; ring

theorem cmul19_add (p q r : ZMod 19 × ZMod 19) :
    cmul19 p (q + r) = cmul19 p q + cmul19 p r := by
  ext <;> simp only [cmul19, Prod.fst_add, Prod.snd_add] <;> ring

theorem cmul19_one (p : ZMod 19 × ZMod 19) : cmul19 p (1, 0) = p := by
  ext <;> simp [cmul19]

theorem norm19_eq_zero_iff (p : ZMod 19 × ZMod 19) : norm19 p = 0 ↔ p = 0 := by
  constructor
  · intro h
    rcases p with ⟨x, y⟩
    simp only [norm19] at h
    by_cases hy : y = 0
    · subst hy
      have hx : x = 0 := sq_eq_zero_iff.mp (by simpa using h)
      simp [hx]
    · exfalso
      have hy2 : y ^ 2 ≠ 0 := pow_ne_zero 2 hy
      have h1 : x ^ 2 = -(y ^ 2) := eq_neg_of_add_eq_zero_left h
      have hdiv : (x * y⁻¹) ^ 2 = -1 := by
        calc (x * y⁻¹) ^ 2 = x ^ 2 * (y ^ 2)⁻¹ := by ring
          _ = -(y ^ 2) * (y ^ 2)⁻¹ := by rw [h1]
          _ = -(y ^ 2 * (y ^ 2)⁻¹) := by ring
          _ = -1 := by rw [mul_inv_cancel₀ hy2]
      exact ud19_neg_one_not_sq (x * y⁻¹) hdiv
  · rintro rfl; simp [norm19]

/-- Multiplicative inverse of a nonzero element in the field `𝔽₁₉[i]`. -/
def cinv19 (p : ZMod 19 × ZMod 19) : ZMod 19 × ZMod 19 :=
  (p.1 * (norm19 p)⁻¹, -p.2 * (norm19 p)⁻¹)

theorem norm19_cinv19 (p : ZMod 19 × ZMod 19) (hp : norm19 p ≠ 0) :
    norm19 (cinv19 p) = (norm19 p)⁻¹ := by
  calc norm19 (cinv19 p) = norm19 p * ((norm19 p)⁻¹ * (norm19 p)⁻¹) := by
        simp [norm19, cinv19]; ring
    _ = (norm19 p * (norm19 p)⁻¹) * (norm19 p)⁻¹ := by ring
    _ = (norm19 p)⁻¹ := by rw [mul_inv_cancel₀ hp, one_mul]

theorem cmul19_cinv19_left (p q : ZMod 19 × ZMod 19) (hp : norm19 p ≠ 0) :
    cmul19 (cinv19 p) (cmul19 p q) = q := by
  have h1 : (p.1 ^ 2 + p.2 ^ 2) * (norm19 p)⁻¹ = 1 := mul_inv_cancel₀ hp
  ext
  · simp only [cmul19, cinv19]
    calc p.1 * (norm19 p)⁻¹ * (p.1 * q.1 - p.2 * q.2) -
          -p.2 * (norm19 p)⁻¹ * (p.1 * q.2 + p.2 * q.1)
        = ((p.1 ^ 2 + p.2 ^ 2) * (norm19 p)⁻¹) * q.1 := by ring
      _ = q.1 := by rw [h1, one_mul]
  · simp only [cmul19, cinv19]
    calc p.1 * (norm19 p)⁻¹ * (p.1 * q.2 + p.2 * q.1) +
          -p.2 * (norm19 p)⁻¹ * (p.1 * q.1 - p.2 * q.2)
        = ((p.1 ^ 2 + p.2 ^ 2) * (norm19 p)⁻¹) * q.2 := by ring
      _ = q.2 := by rw [h1, one_mul]

theorem cmul19_cinv19_right (p q : ZMod 19 × ZMod 19) (hp : norm19 p ≠ 0) :
    cmul19 p (cmul19 (cinv19 p) q) = q := by
  have h1 : (p.1 ^ 2 + p.2 ^ 2) * (norm19 p)⁻¹ = 1 := mul_inv_cancel₀ hp
  ext
  · simp only [cmul19, cinv19]
    calc p.1 * (p.1 * (norm19 p)⁻¹ * q.1 - -p.2 * (norm19 p)⁻¹ * q.2) -
          p.2 * (p.1 * (norm19 p)⁻¹ * q.2 + -p.2 * (norm19 p)⁻¹ * q.1)
        = ((p.1 ^ 2 + p.2 ^ 2) * (norm19 p)⁻¹) * q.1 := by ring
      _ = q.1 := by rw [h1, one_mul]
  · simp only [cmul19, cinv19]
    calc p.1 * (p.1 * (norm19 p)⁻¹ * q.2 + -p.2 * (norm19 p)⁻¹ * q.1) +
          p.2 * (p.1 * (norm19 p)⁻¹ * q.1 - -p.2 * (norm19 p)⁻¹ * q.2)
        = ((p.1 ^ 2 + p.2 ^ 2) * (norm19 p)⁻¹) * q.2 := by ring
      _ = q.2 := by rw [h1, one_mul]

/-- `SO₂(𝔽₁₉)` acts transitively on every nonzero norm shell of `𝔽₁₉²`. -/
theorem cmul19_trans_shell {p q : ZMod 19 × ZMod 19}
    (hp : norm19 p ≠ 0) (heq : norm19 p = norm19 q) :
    ∃ w : ZMod 19 × ZMod 19, norm19 w = 1 ∧ cmul19 w p = q := by
  let w := cmul19 q (cinv19 p)
  refine ⟨w, ?_, ?_⟩
  · rw [norm19_cmul, norm19_cinv19 p hp, ← heq, mul_inv_cancel₀ hp]
  · have hcomm : cmul19 (cmul19 q (cinv19 p)) p = cmul19 q (cmul19 (cinv19 p) p) := by
      ext <;> simp only [cmul19] <;> ring
    have hmul1 : cmul19 (cinv19 p) p = (1, 0) := by
      have := cmul19_cinv19_left p (1, 0) hp
      rwa [cmul19_one] at this
    rw [hcomm, hmul1, cmul19_one]

/-- The 361-vertex unit-distance graph `UD(𝔽₁₉²)` on `ZMod 19 × ZMod 19`. -/
def UD19 : SimpleGraph (ZMod 19 × ZMod 19) where
  Adj u v := norm19 (u - v) = 1
  symm := ⟨fun u v h => by
    have : v - u = -(u - v) := by abel
    rw [this, norm19_neg]; exact h⟩
  loopless := ⟨fun u h => by
    simp only [sub_self, norm19, Prod.fst_zero, Prod.snd_zero] at h
    exact absurd h (by decide)⟩

instance instDecidableRelUD19 : DecidableRel UD19.Adj :=
  fun u v => inferInstanceAs (Decidable (norm19 (u - v) = 1))

/-- Translation automorphism of `UD(𝔽₁₉²)`. -/
def ud19TransAut (t : ZMod 19 × ZMod 19) : UD19 ≃g UD19 where
  toFun p := p + t
  invFun p := p - t
  left_inv p := by ext <;> simp
  right_inv p := by ext <;> simp
  map_rel_iff' {u v} := by
    change norm19 ((u + t) - (v + t)) = 1 ↔ norm19 (u - v) = 1
    have h : (u + t) - (v + t) = u - v := by ext <;> simp
    rw [h]

theorem ud19_vertex_transitive (u v : ZMod 19 × ZMod 19) :
    ∃ φ : UD19 ≃g UD19, φ u = v :=
  ⟨ud19TransAut (v - u), by ext <;> simp [ud19TransAut]⟩

/-- Verified representative for every nonzero shell `r ∈ 𝔽₁₉×`. -/
def normShellRep19 (r : ZMod 19) : ZMod 19 × ZMod 19 :=
  match r.val with
  | 1 => (1, 0)
  | 2 => (1, 1)
  | 3 => (4, 5)
  | 4 => (2, 0)
  | 5 => (1, 2)
  | 6 => (5, 0)
  | 7 => (5, 1)
  | 8 => (2, 2)
  | 9 => (3, 0)
  | 10 => (1, 3)
  | 11 => (7, 0)
  | 12 => (5, 5)
  | 13 => (2, 3)
  | 14 => (8, 8)
  | 15 => (3, 5)
  | 16 => (4, 0)
  | 17 => (1, 4)
  | 18 => (3, 3)
  | _ => (0, 0)

theorem norm19_normShellRep19 (r : ZMod 19) (hr : r ≠ 0) : norm19 (normShellRep19 r) = r := by
  revert hr; revert r; decide

/-- Every nonzero norm shell `E_r` (`r ≠ 0`) in `𝔽₁₉²` has exact cardinality `20`. -/
theorem ud19_shell_card (r : ZMod 19) (hr : r ≠ 0) :
    (Finset.univ.filter fun p : ZMod 19 × ZMod 19 => norm19 p = r).card = 20 := by
  have hbij : ∀ s : ZMod 19, s ≠ 0 →
      (Finset.univ.filter fun p : ZMod 19 × ZMod 19 => norm19 p = s).card =
      (Finset.univ.filter fun p : ZMod 19 × ZMod 19 => norm19 p = 1).card := by
    intro s hs
    let q := normShellRep19 s
    have hq : norm19 q = s := norm19_normShellRep19 s hs
    have hq0 : norm19 q ≠ 0 := hq.symm ▸ hs
    refine Finset.card_bij (fun p _ => cmul19 (cinv19 q) p) ?_ ?_ ?_
    · intro p hp
      rw [mem_filter] at hp ⊢
      refine ⟨mem_univ _, ?_⟩
      rw [norm19_cmul, norm19_cinv19 q hq0, hq, hp.2, inv_mul_cancel₀ hs]
    · intro p₁ _ p₂ _ heq
      have := congrArg (cmul19 q) heq
      rwa [cmul19_cinv19_right q p₁ hq0, cmul19_cinv19_right q p₂ hq0] at this
    · intro p hp
      rw [mem_filter] at hp
      refine ⟨cmul19 q p, mem_filter.mpr ⟨mem_univ _, ?_⟩, cmul19_cinv19_left q p hq0⟩
      rw [norm19_cmul, hq, hp.2, mul_one]
  have hzero : (Finset.univ.filter fun p : ZMod 19 × ZMod 19 => norm19 p = 0).card = 1 := by
    have heq : (Finset.univ.filter fun p : ZMod 19 × ZMod 19 => norm19 p = 0) =
        {(0 : ZMod 19 × ZMod 19)} := by
      ext p; simp [norm19_eq_zero_iff]
    rw [heq, card_singleton]
  have hpart :
      ∑ s : ZMod 19, (Finset.univ.filter fun p : ZMod 19 × ZMod 19 => norm19 p = s).card =
        Fintype.card (ZMod 19 × ZMod 19) := by
    rw [← Finset.card_eq_sum_card_fiberwise (f := norm19) (s := Finset.univ) (t := Finset.univ)
      (fun _ _ => mem_univ _), Finset.card_univ]
  have hcard361 : Fintype.card (ZMod 19 × ZMod 19) = 361 := by
    simp [Fintype.card_prod, ZMod.card]
  rw [hcard361, ← Finset.add_sum_erase _ _ (mem_univ (0 : ZMod 19)), hzero] at hpart
  have hsum_eq :
      ∑ s ∈ Finset.univ.erase (0 : ZMod 19),
        (Finset.univ.filter fun p : ZMod 19 × ZMod 19 => norm19 p = s).card =
      18 * (Finset.univ.filter fun p : ZMod 19 × ZMod 19 => norm19 p = 1).card := by
    rw [Finset.sum_congr rfl fun s hs => hbij s (mem_erase.mp hs).1, Finset.sum_const, smul_eq_mul]
    have h18 : (Finset.univ.erase (0 : ZMod 19)).card = 18 := by decide
    rw [h18]
  rw [hsum_eq] at hpart
  have h1 : (Finset.univ.filter fun p : ZMod 19 × ZMod 19 => norm19 p = 1).card = 20 := by omega
  rw [hbij r hr, h1]

/-- `UD(𝔽₁₉²)` is `20`-regular (`361` vertices, `3610` edges). -/
theorem ud19_regular (u : ZMod 19 × ZMod 19) : (UD19.neighborFinset u).card = 20 := by
  have hbij : (UD19.neighborFinset u).card =
      (Finset.univ.filter fun p : ZMod 19 × ZMod 19 => norm19 p = 1).card := by
    refine Finset.card_bij (fun v _ => u - v) ?_ ?_ ?_
    · intro v hv
      rw [SimpleGraph.mem_neighborFinset] at hv
      exact mem_filter.mpr ⟨mem_univ _, hv⟩
    · intro v₁ _ v₂ _ heq
      have h := congrArg (fun x => u - x) heq
      simpa using h
    · intro p hp
      rw [mem_filter] at hp
      refine ⟨u - p, ?_, by abel⟩
      rw [SimpleGraph.mem_neighborFinset]
      change norm19 (u - (u - p)) = 1
      have h : u - (u - p) = p := by abel
      rw [h, hp.2]
  rw [hbij]
  exact ud19_shell_card 1 (by decide)

/-- Explicit 19-integer `SO₂(𝔽₁₉)`-invariant shell kernel table used by `g19Shell` and `g19`
for the Cauchy–Schwarz independence bound `α(UD(𝔽₁₉²)) ≤ 99`. -/
def g19Table (r : Nat) : Int :=
  match r with
  | 0 => 20480
  | 1 => 1771
  | 2 => -181
  | 3 => 29
  | 4 => 89
  | 5 => 52
  | 6 => -48
  | 7 => -111
  | 8 => -149
  | 9 => -1
  | 10 => -25
  | 11 => 151
  | 12 => -6
  | 13 => -213
  | 14 => 53
  | 15 => -161
  | 16 => -198
  | 17 => -102
  | 18 => 128
  | _ => 0

/-- Shell value `g(r)` indexed by `ZMod 19`. -/
def g19Shell (r : ZMod 19) : Int :=
  g19Table r.val

/-- Radial integer kernel `g : 𝔽₁₉² → ℤ`. -/
def g19 (p : ZMod 19 × ZMod 19) : Int :=
  g19Shell (norm19 p)

theorem sum_zmod19_eq_range (F : ZMod 19 → Int) :
    ∑ a : ZMod 19, F a = ((List.range 19).map fun n : Nat => F (n : ZMod 19)).sum := by
  have hbij : ∑ a : ZMod 19, F a = ∑ x : Fin 19, F (x.val : ZMod 19) := by
    refine (Fintype.sum_bijective (fun x : Fin 19 => (x.val : ZMod 19)) ?_ _ _ (fun _ => rfl)).symm
    refine ⟨?_, ?_⟩
    · intro x y h
      apply Fin.ext
      have := congrArg ZMod.val h
      rwa [ZMod.val_natCast_of_lt x.isLt, ZMod.val_natCast_of_lt y.isLt] at this
    · intro a
      exact ⟨⟨a.val, a.val_lt⟩, ZMod.natCast_zmod_val a⟩
  rw [hbij, Fin.sum_univ_def]
  have hval : (List.finRange 19).map (fun x : Fin 19 => (x.val : ZMod 19)) =
      (List.range 19).map (fun n : Nat => (n : ZMod 19)) := by decide
  have h1 : (List.finRange 19).map (fun x : Fin 19 => F (x.val : ZMod 19)) =
      ((List.finRange 19).map (fun x : Fin 19 => (x.val : ZMod 19))).map F := by
    rw [List.map_map]; rfl
  rw [h1, hval, List.map_map]
  rfl

/-- Exact total sum `S_g = ∑_{u ∈ 𝔽₁₉²} g(u) = 42040`. -/
theorem sum_g19 : ∑ u : ZMod 19 × ZMod 19, g19 u = 42040 := by
  have hfib :
      ∑ u : ZMod 19 × ZMod 19, g19 u =
        ∑ r : ZMod 19, ∑ u ∈ Finset.univ.filter (fun p => norm19 p = r), g19 u := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := norm19) (fun _ _ => mem_univ _)]
  rw [hfib]
  have hterm : ∀ r : ZMod 19,
      ∑ u ∈ Finset.univ.filter (fun p : ZMod 19 × ZMod 19 => norm19 p = r), g19 u =
      if r = 0 then g19Shell 0 else 20 * g19Shell r := by
    intro r
    by_cases hr : r = 0
    · subst hr
      have heq : (Finset.univ.filter fun p : ZMod 19 × ZMod 19 => norm19 p = 0) = {0} := by
        ext p; simp [norm19_eq_zero_iff]
      simp only [↓reduceIte, heq, Finset.sum_singleton, g19, (norm19_eq_zero_iff 0).mpr rfl]
    · simp only [hr, ↓reduceIte]
      have hconst :
          ∑ u ∈ Finset.univ.filter (fun p : ZMod 19 × ZMod 19 => norm19 p = r), g19 u =
          ∑ _u ∈ Finset.univ.filter (fun p : ZMod 19 × ZMod 19 => norm19 p = r), g19Shell r :=
        Finset.sum_congr rfl fun u hu => by simp [g19, (mem_filter.mp hu).2]
      rw [hconst, Finset.sum_const, ud19_shell_card r hr, nsmul_eq_mul]
      simp only [Nat.cast_ofNat]
  rw [Finset.sum_congr rfl (fun r _ => hterm r), sum_zmod19_eq_range]
  decide

/-- Integer self-convolution `F(z) = ∑_{u ∈ 𝔽₁₉²} g(u) g(u + z)`. -/
def conv19 (z : ZMod 19 × ZMod 19) : Int :=
  ∑ u : ZMod 19 × ZMod 19, g19 u * g19 (u + z)

/-- Exact diagonal value `F(0) = ∑_{u ∈ 𝔽₁₉²} g(u)^2 = 487051360`. -/
theorem conv19_zero : conv19 0 = 487051360 := by
  unfold conv19
  simp only [add_zero]
  have hfib :
      ∑ u : ZMod 19 × ZMod 19, g19 u * g19 u =
        ∑ r : ZMod 19, ∑ u ∈ Finset.univ.filter (fun p => norm19 p = r), g19 u * g19 u := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := norm19) (fun _ _ => mem_univ _)]
  rw [hfib]
  have hterm : ∀ r : ZMod 19,
      ∑ u ∈ Finset.univ.filter (fun p : ZMod 19 × ZMod 19 => norm19 p = r), g19 u * g19 u =
      if r = 0 then g19Shell 0 * g19Shell 0 else 20 * (g19Shell r * g19Shell r) := by
    intro r
    by_cases hr : r = 0
    · subst hr
      have heq : (Finset.univ.filter fun p : ZMod 19 × ZMod 19 => norm19 p = 0) = {0} := by
        ext p; simp [norm19_eq_zero_iff]
      simp only [↓reduceIte, heq, Finset.sum_singleton, g19, (norm19_eq_zero_iff 0).mpr rfl]
    · simp only [hr, ↓reduceIte]
      have hconst :
          ∑ u ∈ Finset.univ.filter (fun p : ZMod 19 × ZMod 19 => norm19 p = r), g19 u * g19 u =
          ∑ _u ∈ Finset.univ.filter (fun p : ZMod 19 × ZMod 19 => norm19 p = r),
            g19Shell r * g19Shell r :=
        Finset.sum_congr rfl fun u hu => by simp [g19, (mem_filter.mp hu).2]
      rw [hconst, Finset.sum_const, ud19_shell_card r hr, nsmul_eq_mul]
      simp only [Nat.cast_ofNat]
  rw [Finset.sum_congr rfl (fun r _ => hterm r), sum_zmod19_eq_range]
  decide

/-- Pure-`Nat`/`Int` folded formula for `F_r` (`1 ≤ r ≤ 18`) exploiting `b ↔ -b` symmetry
(190 integer multiplications per shell). -/
def conv19Nat (r : Nat) : Int :=
  ((List.range 19).map fun a =>
    let a1 := (a + 1) % 19
    let s0 := (a * a) % 19
    let t0 := (a1 * a1) % 19
    g19Table ((r * s0) % 19) * g19Table ((r * t0) % 19) +
    2 * ((List.range 9).map fun j =>
      let b := j + 1
      let b2 := (b * b) % 19
      g19Table ((r * (s0 + b2)) % 19) * g19Table ((r * (t0 + b2)) % 19)).sum).sum

theorem sum_zmod19_sq_fold (f : ZMod 19 → Int) :
    ∑ b : ZMod 19, f (b ^ 2) =
      f 0 + 2 * ((List.range 9).map fun j => f (((j + 1 : ℕ) : ZMod 19) ^ 2)).sum := by
  rw [sum_zmod19_eq_range (fun b => f (b ^ 2))]
  have h10 : (((10 : ℕ) : ZMod 19) ^ 2) = ((9 : ℕ) : ZMod 19) ^ 2 := by decide
  have h11 : (((11 : ℕ) : ZMod 19) ^ 2) = ((8 : ℕ) : ZMod 19) ^ 2 := by decide
  have h12 : (((12 : ℕ) : ZMod 19) ^ 2) = ((7 : ℕ) : ZMod 19) ^ 2 := by decide
  have h13 : (((13 : ℕ) : ZMod 19) ^ 2) = ((6 : ℕ) : ZMod 19) ^ 2 := by decide
  have h14 : (((14 : ℕ) : ZMod 19) ^ 2) = ((5 : ℕ) : ZMod 19) ^ 2 := by decide
  have h15 : (((15 : ℕ) : ZMod 19) ^ 2) = ((4 : ℕ) : ZMod 19) ^ 2 := by decide
  have h16 : (((16 : ℕ) : ZMod 19) ^ 2) = ((3 : ℕ) : ZMod 19) ^ 2 := by decide
  have h17 : (((17 : ℕ) : ZMod 19) ^ 2) = ((2 : ℕ) : ZMod 19) ^ 2 := by decide
  have h18 : (((18 : ℕ) : ZMod 19) ^ 2) = ((1 : ℕ) : ZMod 19) ^ 2 := by decide
  have h0 : (((0 : ℕ) : ZMod 19) ^ 2) = 0 := by decide
  simp only [List.range_succ, List.range_zero, List.map_append, List.map_cons, List.map_nil,
    List.sum_append, List.sum_cons, List.sum_nil, add_zero, zero_add]
  rw [h0, h10, h11, h12, h13, h14, h15, h16, h17, h18]
  ring

/-- Algebraic `SO₂(𝔽₁₉)` shell reduction: for every `z ∈ 𝔽₁₉²` with `norm19 z ≠ 0`,
`conv19 z` depends ONLY on `norm19 z` and equals `conv19Nat (norm19 z).val`. -/
theorem conv19_eq_conv19Nat (z : ZMod 19 × ZMod 19) (hz : norm19 z ≠ 0) :
    conv19 z = conv19Nat (norm19 z).val := by
  unfold conv19
  have hreidx :
      ∑ u : ZMod 19 × ZMod 19, g19 u * g19 (u + z) =
      ∑ v : ZMod 19 × ZMod 19, g19 (cmul19 z v) * g19 (cmul19 z v + z) := by
    refine (Fintype.sum_bijective (cmul19 z) ?_ _ _ (fun _ => rfl)).symm
    refine ⟨?_, ?_⟩
    · intro v₁ v₂ h
      have := congrArg (cmul19 (cinv19 z)) h
      rwa [cmul19_cinv19_left z v₁ hz, cmul19_cinv19_left z v₂ hz] at this
    · intro u
      exact ⟨cmul19 (cinv19 z) u, cmul19_cinv19_right z u hz⟩
  rw [hreidx]
  have hsimpl :
      ∑ v : ZMod 19 × ZMod 19, g19 (cmul19 z v) * g19 (cmul19 z v + z) =
      ∑ a : ZMod 19, ∑ b : ZMod 19,
        g19Shell (norm19 z * (a ^ 2 + b ^ 2)) * g19Shell (norm19 z * ((a + 1) ^ 2 + b ^ 2)) := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    have hadd : cmul19 z (a, b) + z = cmul19 z (a + 1, b) := by
      have h1 : cmul19 z (a + 1, b) = cmul19 z ((a, b) + (1, 0)) := by
        congr 1; ext <;> simp
      rw [h1, cmul19_add, cmul19_one]
    rw [hadd, g19, g19, norm19_cmul, norm19_cmul]
    simp [norm19]
  rw [hsimpl]
  set r := norm19 z
  let rn : Nat := r.val
  have hr_cast : (rn : ZMod 19) = r := ZMod.natCast_zmod_val r
  have hfold : ∀ a : ZMod 19,
      ∑ b : ZMod 19,
        g19Shell (r * (a ^ 2 + b ^ 2)) * g19Shell (r * ((a + 1) ^ 2 + b ^ 2)) =
      g19Shell (r * a ^ 2) * g19Shell (r * (a + 1) ^ 2) +
      2 * ((List.range 9).map fun j =>
        g19Shell (r * (a ^ 2 + ((j + 1 : ℕ) : ZMod 19) ^ 2)) *
        g19Shell (r * ((a + 1) ^ 2 + ((j + 1 : ℕ) : ZMod 19) ^ 2))).sum := by
    intro a
    have h := sum_zmod19_sq_fold
      (fun t => g19Shell (r * (a ^ 2 + t)) * g19Shell (r * ((a + 1) ^ 2 + t)))
    simpa only [add_zero] using h
  rw [Finset.sum_congr rfl (fun a _ => hfold a), sum_zmod19_eq_range]
  change _ = conv19Nat rn
  unfold conv19Nat
  congr 1
  refine List.map_congr_left fun a _ => ?_
  have hshell_nat : ∀ m : Nat, g19Shell (m : ZMod 19) = g19Table (m % 19) := by
    intro m; simp [g19Shell, ZMod.val_natCast]
  have hterm1 : g19Shell (r * (a : ZMod 19) ^ 2) = g19Table ((rn * ((a * a) % 19)) % 19) := by
    rw [← hr_cast, sq]
    have heq : (rn : ZMod 19) * ((a : ZMod 19) * (a : ZMod 19)) =
        ((rn * ((a * a) % 19) : ℕ) : ZMod 19) := by
      rw [Nat.cast_mul, ZMod.natCast_mod, Nat.cast_mul]
    rw [heq, hshell_nat]
  have hterm2 : g19Shell (r * ((a : ZMod 19) + 1) ^ 2) =
      g19Table ((rn * (((a + 1) % 19) * ((a + 1) % 19) % 19)) % 19) := by
    rw [← hr_cast, sq]
    have heq : (rn : ZMod 19) * (((a : ZMod 19) + 1) * ((a : ZMod 19) + 1)) =
        ((rn * (((a + 1) % 19) * ((a + 1) % 19) % 19) : ℕ) : ZMod 19) := by
      rw [Nat.cast_mul, ZMod.natCast_mod, Nat.cast_mul, ZMod.natCast_mod, Nat.cast_add, Nat.cast_one]
    rw [heq, hshell_nat]
  rw [hterm1, hterm2]
  congr 1
  congr 1
  congr 1
  refine List.map_congr_left fun j _ => ?_
  have hb1 : g19Shell (r * ((a : ZMod 19) ^ 2 + ((j + 1 : ℕ) : ZMod 19) ^ 2)) =
      g19Table ((rn * ((a * a) % 19 + ((j + 1) * (j + 1)) % 19)) % 19) := by
    rw [← hr_cast, sq, sq]
    have heq : (rn : ZMod 19) * ((a : ZMod 19) * (a : ZMod 19) +
          ((j + 1 : ℕ) : ZMod 19) * ((j + 1 : ℕ) : ZMod 19)) =
        ((rn * ((a * a) % 19 + ((j + 1) * (j + 1)) % 19) : ℕ) : ZMod 19) := by
      simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_one, ZMod.natCast_mod]
    rw [heq, hshell_nat]
  have hb2 : g19Shell (r * (((a : ZMod 19) + 1) ^ 2 + ((j + 1 : ℕ) : ZMod 19) ^ 2)) =
      g19Table ((rn * ((((a + 1) % 19) * ((a + 1) % 19)) % 19 + ((j + 1) * (j + 1)) % 19)) % 19) := by
    rw [← hr_cast, sq, sq]
    have heq : (rn : ZMod 19) * (((a : ZMod 19) + 1) * ((a : ZMod 19) + 1) +
          ((j + 1 : ℕ) : ZMod 19) * ((j + 1 : ℕ) : ZMod 19)) =
        ((rn * ((((a + 1) % 19) * ((a + 1) % 19)) % 19 + ((j + 1) * (j + 1)) % 19) : ℕ) : ZMod 19) := by
      simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_one, ZMod.natCast_mod]
    rw [heq, hshell_nat]
  rw [hb1, hb2]

theorem conv19_eq_of_norm19_eq {z₁ z₂ : ZMod 19 × ZMod 19} (h : norm19 z₁ = norm19 z₂) :
    conv19 z₁ = conv19 z₂ := by
  by_cases hz : norm19 z₁ = 0
  · have hz1 : z₁ = 0 := (norm19_eq_zero_iff z₁).mp hz
    have hz2 : z₂ = 0 := (norm19_eq_zero_iff z₂).mp (h.symm.trans hz)
    rw [hz1, hz2]
  · rw [conv19_eq_conv19Nat z₁ hz, conv19_eq_conv19Nat z₂ (h ▸ hz), h]

theorem conv19Nat_le_18315 : ∀ r ∈ List.range' 2 17, conv19Nat r ≤ 18315 := by
  decide

/-- On every non-identity, non-unit norm shell `r ∈ {2..18}` of `𝔽₁₉²`, `F(z) ≤ 18315`. -/
theorem conv19_le_18315 (z : ZMod 19 × ZMod 19) (h0 : norm19 z ≠ 0) (h1 : norm19 z ≠ 1) :
    conv19 z ≤ 18315 := by
  rw [conv19_eq_conv19Nat z h0]
  have hlt : (norm19 z).val < 19 := ZMod.val_lt _
  have hne0 : (norm19 z).val ≠ 0 := fun hv => h0 (by
    rw [← ZMod.natCast_zmod_val (norm19 z), hv]; rfl)
  have hne1 : (norm19 z).val ≠ 1 := fun hv => h1 (by
    rw [← ZMod.natCast_zmod_val (norm19 z), hv]; rfl)
  have hmem : (norm19 z).val ∈ List.range' 2 17 := by
    rw [List.mem_range']
    refine ⟨(norm19 z).val - 2, by omega, by omega⟩
  exact conv19Nat_le_18315 _ hmem

/-- **Theorem 1.2(3) (Pure-Integer `SO₂(𝔽₁₉)` Shell Proof):**
Every independent set `I` of `UD(𝔽₁₉²)` has cardinality **`I.card ≤ 99`**. -/
theorem ud19_alpha_le_99 (I : Finset (ZMod 19 × ZMod 19)) (hI : IsIndepSet UD19 I) :
    I.card ≤ 99 := by
  by_cases hk0 : I.card = 0
  · omega
  let h : (ZMod 19 × ZMod 19) → ℤ := fun x => ∑ u ∈ I, g19 (x - u)
  -- 1. Linear sum: `∑_x h(x) = |I| * 42040`.
  have hsum_h : ∑ x : ZMod 19 × ZMod 19, h x = (I.card : ℤ) * 42040 := by
    calc ∑ x : ZMod 19 × ZMod 19, ∑ u ∈ I, g19 (x - u)
        = ∑ u ∈ I, ∑ x : ZMod 19 × ZMod 19, g19 (x - u) := Finset.sum_comm
      _ = ∑ _u ∈ I, (42040 : ℤ) := by
          refine Finset.sum_congr rfl fun u _ => ?_
          have hshift : ∑ x : ZMod 19 × ZMod 19, g19 (x - u) =
              ∑ x : ZMod 19 × ZMod 19, g19 x := by
            refine Fintype.sum_bijective (fun x => x - u) ?_ _ _ (fun _ => rfl)
            exact ⟨sub_left_injective, fun y => ⟨y + u, by ext <;> simp⟩⟩
          rw [hshift, sum_g19]
      _ = (I.card : ℤ) * 42040 := by simp
  -- 2. Integer Cauchy–Schwarz: `(∑_x h(x))^2 ≤ 361 * ∑_x h(x)^2`.
  have hcs : (∑ x : ZMod 19 × ZMod 19, h x) ^ 2 ≤
      361 * ∑ x : ZMod 19 × ZMod 19, (h x) ^ 2 := by
    have hnonneg : (0 : ℤ) ≤
        ∑ x : ZMod 19 × ZMod 19, ∑ y : ZMod 19 × ZMod 19, (h x - h y) ^ 2 :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hexpand :
        ∑ x : ZMod 19 × ZMod 19, ∑ y : ZMod 19 × ZMod 19, (h x - h y) ^ 2 =
        2 * (361 * ∑ x : ZMod 19 × ZMod 19, (h x) ^ 2 -
          (∑ x : ZMod 19 × ZMod 19, h x) ^ 2) := by
      have hcard : (Fintype.card (ZMod 19 × ZMod 19) : ℤ) = 361 := by
        simp [Fintype.card_prod, ZMod.card]
      have h1 : ∀ x y : ZMod 19 × ZMod 19,
          (h x - h y) ^ 2 = (h x) ^ 2 + (h y) ^ 2 - 2 * (h x * h y) := fun x y => by ring
      simp_rw [h1, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
        Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.sum_mul, hcard]
      rw [← Finset.mul_sum]
      ring
    linarith
  -- 3. Expand quadratic sum into self-convolution: `∑_x h(x)^2 = ∑_{u, v ∈ I} conv19 (u - v)`.
  have hquad : ∑ x : ZMod 19 × ZMod 19, (h x) ^ 2 =
      ∑ u ∈ I, ∑ v ∈ I, conv19 (u - v) := by
    have hsq : ∀ x : ZMod 19 × ZMod 19,
        (h x) ^ 2 = ∑ u ∈ I, ∑ v ∈ I, g19 (x - u) * g19 (x - v) := by
      intro x
      simp only [h, sq, Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_comm
    simp_rw [hsq]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ => ?_
    unfold conv19
    have hshift : ∑ x : ZMod 19 × ZMod 19, g19 (x - u) * g19 (x - v) =
        ∑ w : ZMod 19 × ZMod 19, g19 w * g19 (w + (u - v)) := by
      refine Fintype.sum_bijective (fun x => x - u)
        ⟨sub_left_injective, fun y => ⟨y + u, by ext <;> simp⟩⟩ _ _ ?_
      intro x
      have heq : x - v = (x - u) + (u - v) := by ext <;> simp
      rw [heq]
    exact hshift
  -- 4. Upper bound diagonal (`F(0) = 487051360`) and off-diagonal (`F(u - v) ≤ 18315`).
  have hub : ∑ u ∈ I, ∑ v ∈ I, conv19 (u - v) ≤
      (I.card : ℤ) * 487051360 + (I.card : ℤ) * ((I.card : ℤ) - 1) * 18315 := by
    have hsplit : ∀ u ∈ I,
        ∑ v ∈ I, conv19 (u - v) ≤ 487051360 + ((I.card : ℤ) - 1) * 18315 := by
      intro u hu
      rw [← Finset.add_sum_erase I (fun v => conv19 (u - v)) hu, sub_self, conv19_zero]
      have hoff : ∑ v ∈ I.erase u, conv19 (u - v) ≤ ((I.erase u).card : ℤ) * 18315 := by
        calc ∑ v ∈ I.erase u, conv19 (u - v)
            ≤ ∑ _v ∈ I.erase u, (18315 : ℤ) := by
              refine Finset.sum_le_sum fun v hv => ?_
              have hne : v ≠ u := (mem_erase.mp hv).1
              have hvI : v ∈ I := (mem_erase.mp hv).2
              have h0 : norm19 (u - v) ≠ 0 := by
                intro h
                exact hne (sub_eq_zero.mp ((norm19_eq_zero_iff (u - v)).mp h)).symm
              have h1 : norm19 (u - v) ≠ 1 := fun h => hI hu hvI h
              exact conv19_le_18315 (u - v) h0 h1
          _ = ((I.erase u).card : ℤ) * 18315 := by simp
      have hcard_er : ((I.erase u).card : ℤ) = (I.card : ℤ) - 1 := by
        rw [Finset.card_erase_of_mem hu]
        have hpos : 1 ≤ I.card := Finset.card_pos.mpr ⟨u, hu⟩
        omega
      linarith
    calc ∑ u ∈ I, ∑ v ∈ I, conv19 (u - v)
        ≤ ∑ _u ∈ I, (487051360 + ((I.card : ℤ) - 1) * 18315) := Finset.sum_le_sum hsplit
      _ = (I.card : ℤ) * 487051360 + (I.card : ℤ) * ((I.card : ℤ) - 1) * 18315 := by
          simp; ring
  -- 5. Combine integer inequalities and cancel `k = I.card ≥ 1`.
  have hcomb : ((I.card : ℤ) * 42040) ^ 2 ≤
      361 * ((I.card : ℤ) * 487051360 + (I.card : ℤ) * ((I.card : ℤ) - 1) * 18315) := by
    rw [← hsum_h, ← hquad] at *
    linarith
  have hk_pos : (0 : ℤ) < (I.card : ℤ) := by omega
  have hle99 : (I.card : ℤ) ≤ 99 := by nlinarith
  omega

/-- Every fractional coloring of `UD(𝔽₁₉²)` has total weight at least `361 / 99 > 7 / 2`. -/
theorem ud19_chi_f_ge_361_99 (fc : FractionalColoring UD19) :
    (361 : ℚ) / 99 ≤ fc.totalWeight := by
  have hd := fractional_weak_duality fc (FractionalClique.ofUniformAlpha 99 (by decide) ud19_alpha_le_99)
  rw [FractionalClique.ofUniformAlpha_totalWeight] at hd
  have h361 : Fintype.card (ZMod 19 × ZMod 19) = 361 := by
    simp [Fintype.card_prod, ZMod.card]
  rw [h361] at hd
  exact_mod_cast hd

theorem ud19_exceeds_seven_halves : (7 : ℚ) / 2 < 361 / 99 := by
  norm_num

end FiniteFieldUD19

end HadwigerNelson
