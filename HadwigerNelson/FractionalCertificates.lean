/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import HadwigerNelson.Basic
public import HadwigerNelson.AlgebraicUnitGraphs

public import Mathlib.Tactic.NormNum

/-!
# Exact Primal-Dual Fractional Chromatic Certificates: `G₂₆` (`39/11`) & `G_{FU,57}` (`311/86` vs `32/9`)

Pure-kernel Lean 4 formalization of **Theorem 2.4** and **Theorem 2.5** of the companion paper:

1. **Theorem 2.4 (`G₂₆` — Compact 26-Vertex Witness Above `7/2`):**
   - Exact `BiquadK = ℚ(√3, √11)` coordinates (`D = 12` integer-scaled `BiquadZ`) certified as an
     induced Euclidean unit-distance graph on `26` vertices and `68` edges, lifted unconditionally
     to `ℝ × ℝ` via `BiquadK.toReal_injective` (`g26_in_real`).
   - Matching 26-set primal fractional coloring (denominator `132`, numerator sum `468`) and
     16-leaf pure-kernel dual `IndepBoundTree` (`W = 39`, `α_w = 11`), proving exact
     **`HasFractionalChromaticNumber G26 (39 / 11)`** (`g26_chi_f_exact`, surpassing Moser `7/2`).

2. **Theorem 2.5 (Exact 3-Layer Ablation of Inward-Hinge `G_{FU,57}` & Outward-Hinge Dichotomy):**
   - **Layer 1 (`G_FU57_comb`, `57` vertices, `114` edges):** exact `HasFractionalChromaticNumber`
     `= 7 / 2` (`fu57_comb_chi_f_exact`, matching `Theorem 3.2`'s `(7:2)`-coloring and an embedded
     Moser spindle).
   - **Layer 2 (`G_FU57_par`, `57` vertices, `177` edges):** exact 47-set primal + 22-leaf dual
     (`W = 96`, `α_w = 27`), proving exact **`HasFractionalChromaticNumber G_FU57_par (32 / 9)`**
     (`fu57_par_chi_f_exact`).
   - **Layer 3 (`G_FU57`, inward-hinge full induced UDG, `57` vertices, `198` edges):** induced
     embedding in `BiquadK ↪ ℝ²` (`fu57_in_real`), exact 50-set primal + pure-kernel dual
     (`W = 933`, `α_w = 258`), proving exact **`HasFractionalChromaticNumber G_FU57 (311 / 86)`**
     (`fu57_full_chi_f_exact`) — establishing that the 21 accidental cross-orientation edges
     strictly raise `χ_f` by `311 / 86 - 32 / 9 = 47 / 774`!
   - **Outward-hinge `C₃`-symmetric sibling (`G_FU57_out`, `57` vertices, `198` edges):** induced
     embedding in `BiquadK ↪ ℝ²` (`fu57_out_real`), exact 20-set primal + 35-leaf dual
     (`W = 96`, `α_w = 27`), proving exact **`HasFractionalChromaticNumber G_FU57_out (32 / 9)`**
     (`fu57_out_chi_f_exact`).
-/

@[expose] public section

namespace HadwigerNelson

/-- Fast adjacency-list boolean oracle `v ∈ nbrs u`. -/
def adjListBool (nbrs : Nat → List Nat) (u v : Nat) : Bool :=
  (nbrs u).contains v

/-- Construct a Mathlib `SimpleGraph (Fin n)` from a symmetric, irreflexive adjacency-list oracle. -/
def graphOfAdjList (n : ℕ) (nbrs : Nat → List Nat)
    (hsymm : ∀ u v : Fin n, adjListBool nbrs u.val v.val = adjListBool nbrs v.val u.val)
    (hirr : ∀ u : Fin n, adjListBool nbrs u.val u.val = false) : SimpleGraph (Fin n) where
  Adj u v := adjListBool nbrs u.val v.val = true
  symm := ⟨fun u v h => by rwa [hsymm u v] at h⟩
  loopless := ⟨fun u h => by rw [hirr u] at h; exact Bool.false_ne_true h⟩

theorem graphOfAdjList_adj {n : ℕ} {nbrs : Nat → List Nat}
    {hsymm : ∀ u v : Fin n, adjListBool nbrs u.val v.val = adjListBool nbrs v.val u.val}
    {hirr : ∀ u : Fin n, adjListBool nbrs u.val u.val = false} (u v : Fin n) :
    adjListBool nbrs u.val v.val = true ↔ (graphOfAdjList n nbrs hsymm hirr).Adj u v :=
  Iff.rfl

instance instDecidableRelGraphOfAdjList (n : ℕ) (nbrs : Nat → List Nat)
    (hsymm : ∀ u v : Fin n, adjListBool nbrs u.val v.val = adjListBool nbrs v.val u.val)
    (hirr : ∀ u : Fin n, adjListBool nbrs u.val u.val = false) :
    DecidableRel (graphOfAdjList n nbrs hsymm hirr).Adj :=
  fun u v => inferInstanceAs (Decidable (adjListBool nbrs u.val v.val = true))

/-- Fast pure-kernel boolean symmetry checker for an adjacency-list oracle on `0 .. n-1`. -/
def checkAdjSymm (n : ℕ) (nbrs : Nat → List Nat) : Bool :=
  (List.range n).all fun u =>
    (List.range n).all fun v =>
      adjListBool nbrs u v == adjListBool nbrs v u

theorem checkAdjSymm_sound {n : ℕ} {nbrs : Nat → List Nat}
    (h : checkAdjSymm n nbrs = true) :
    ∀ u v : Fin n, adjListBool nbrs u.val v.val = adjListBool nbrs v.val u.val := by
  intro u v
  simp only [checkAdjSymm, List.all_eq_true, beq_iff_eq] at h
  exact h u.val (List.mem_range.mpr u.isLt) v.val (List.mem_range.mpr v.isLt)

/-- Fast pure-kernel boolean irreflexivity checker for an adjacency-list oracle on `0 .. n-1`. -/
def checkAdjIrr (n : ℕ) (nbrs : Nat → List Nat) : Bool :=
  (List.range n).all fun u => !(adjListBool nbrs u u)

theorem checkAdjIrr_sound {n : ℕ} {nbrs : Nat → List Nat}
    (h : checkAdjIrr n nbrs = true) :
    ∀ u : Fin n, adjListBool nbrs u.val u.val = false := by
  intro u
  simp only [checkAdjIrr, List.all_eq_true, Bool.not_eq_true'] at h
  exact h u.val (List.mem_range.mpr u.isLt)

/-- Fast pure-kernel boolean subgraph checker (`nbrs1 ⊆ nbrs2`) on `0 .. n-1`. -/
def checkAdjSub (n : ℕ) (nbrs1 nbrs2 : Nat → List Nat) : Bool :=
  (List.range n).all fun u =>
    (nbrs1 u).all fun v => adjListBool nbrs2 u v

theorem checkAdjSub_sound {n : ℕ} {nbrs1 nbrs2 : Nat → List Nat}
    (h : checkAdjSub n nbrs1 nbrs2 = true) :
    ∀ u v : Fin n, adjListBool nbrs1 u.val v.val = true → adjListBool nbrs2 u.val v.val = true := by
  intro u v huv
  simp only [checkAdjSub, List.all_eq_true] at h
  have hu := h u.val (List.mem_range.mpr u.isLt)
  have hmem : v.val ∈ nbrs1 u.val := by simpa [adjListBool] using huv
  exact hu v.val hmem

/-- Reduce a `Fin n` sum of `Nat` weights to a fast `List.range n` list sum. -/
theorem sum_fin_nat_eq_range (n : ℕ) (f : ℕ → ℕ) :
    (∑ v : Fin n, f v.val) = ((List.range n).map f).sum := by
  rw [Fin.sum_univ_eq_sum_range]
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, List.range_succ, List.map_append, List.sum_append,
      List.map_singleton, List.sum_singleton, ih]

/-! ## 1. Theorem 2.4: Compact 26-Vertex, 68-Edge Witness `G₂₆` (`χ_f = 39 / 11`) -/

section WitnessG26

def g26Nbrs : Nat → List Nat
  | 0 => [1, 3, 9, 10]
  | 1 => [0, 2, 3, 4, 12, 13, 25]
  | 2 => [1, 4, 5, 19]
  | 3 => [0, 1, 4, 6, 15, 16, 18]
  | 4 => [1, 2, 3, 5, 6, 7, 11, 20, 21]
  | 5 => [2, 4, 7, 8, 14]
  | 6 => [3, 4, 7, 23, 24]
  | 7 => [4, 5, 6, 8, 17]
  | 8 => [5, 7, 22]
  | 9 => [0, 10, 11, 12, 15]
  | 10 => [0, 9, 11, 13, 16]
  | 11 => [4, 9, 10, 14, 17]
  | 12 => [1, 9, 13, 14, 15, 20]
  | 13 => [1, 10, 12, 14, 16, 21, 24]
  | 14 => [5, 11, 12, 13, 17, 22]
  | 15 => [3, 9, 12, 16, 17, 18, 19, 20]
  | 16 => [3, 10, 13, 15, 17, 21]
  | 17 => [7, 11, 14, 15, 16, 22]
  | 18 => [3, 15, 19, 24]
  | 19 => [2, 15, 18]
  | 20 => [4, 12, 15, 21, 22]
  | 21 => [4, 13, 16, 20, 22]
  | 22 => [8, 14, 17, 20, 21]
  | 23 => [6, 24, 25]
  | 24 => [6, 13, 18, 23, 25]
  | 25 => [1, 23, 24]
  | _ => []

theorem g26Nbrs_symm : ∀ u v : Fin 26, adjListBool g26Nbrs u.val v.val = adjListBool g26Nbrs v.val u.val :=
  checkAdjSymm_sound (by decide)

theorem g26Nbrs_irr : ∀ u : Fin 26, adjListBool g26Nbrs u.val u.val = false :=
  checkAdjIrr_sound (by decide)

/-- The compact 26-vertex, 68-edge induced unit-distance graph `G₂₆`. -/
abbrev G26 : SimpleGraph (Fin 26) :=
  graphOfAdjList 26 g26Nbrs g26Nbrs_symm g26Nbrs_irr

def ptsG26_Z12 (v : Fin 26) : BiquadZ × BiquadZ :=
  match v.val with
  | 0 => (⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩)
  | 1 => (⟨12, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩)
  | 2 => (⟨24, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩)
  | 3 => (⟨6, 0, 0, 0⟩, ⟨0, 6, 0, 0⟩)
  | 4 => (⟨18, 0, 0, 0⟩, ⟨0, 6, 0, 0⟩)
  | 5 => (⟨30, 0, 0, 0⟩, ⟨0, 6, 0, 0⟩)
  | 6 => (⟨12, 0, 0, 0⟩, ⟨0, 12, 0, 0⟩)
  | 7 => (⟨24, 0, 0, 0⟩, ⟨0, 12, 0, 0⟩)
  | 8 => (⟨36, 0, 0, 0⟩, ⟨0, 12, 0, 0⟩)
  | 9 => (⟨10, 0, 0, 0⟩, ⟨0, 0, 2, 0⟩)
  | 10 => (⟨5, 0, 0, -1⟩, ⟨0, 5, 1, 0⟩)
  | 11 => (⟨15, 0, 0, -1⟩, ⟨0, 5, 3, 0⟩)
  | 12 => (⟨22, 0, 0, 0⟩, ⟨0, 0, 2, 0⟩)
  | 13 => (⟨17, 0, 0, -1⟩, ⟨0, 5, 1, 0⟩)
  | 14 => (⟨27, 0, 0, -1⟩, ⟨0, 5, 3, 0⟩)
  | 15 => (⟨16, 0, 0, 0⟩, ⟨0, 6, 2, 0⟩)
  | 16 => (⟨11, 0, 0, -1⟩, ⟨0, 11, 1, 0⟩)
  | 17 => (⟨21, 0, 0, -1⟩, ⟨0, 11, 3, 0⟩)
  | 18 => (⟨11, 0, 0, 1⟩, ⟨0, 1, 1, 0⟩)
  | 19 => (⟨21, 0, 0, 1⟩, ⟨0, 1, 3, 0⟩)
  | 20 => (⟨28, 0, 0, 0⟩, ⟨0, 6, 2, 0⟩)
  | 21 => (⟨23, 0, 0, -1⟩, ⟨0, 11, 1, 0⟩)
  | 22 => (⟨33, 0, 0, -1⟩, ⟨0, 11, 3, 0⟩)
  | 23 => (⟨7, 0, 0, 1⟩, ⟨0, 7, -1, 0⟩)
  | 24 => (⟨17, 0, 0, 1⟩, ⟨0, 7, 1, 0⟩)
  | _ => (⟨12, 0, 0, 2⟩, ⟨0, 2, 0, 0⟩)

theorem check_ptsG26_Z12 :
    BiquadZ.checkInducedBiquadZ 26 12 (adjListBool g26Nbrs) ptsG26_Z12 = true := by
  decide

/-- Exact induced unit-distance embedding of `G₂₆` in `ℚ(√3, √11)²`. -/
theorem g26_in_BiquadK :
    IsInducedUnitDistanceEmbedding G26
      (fun v => ((ptsG26_Z12 v).1.toBiquadK 12, (ptsG26_Z12 v).2.toBiquadK 12)) :=
  BiquadZ.isInducedUDG_of_biquadZ (by decide) (adjListBool g26Nbrs) graphOfAdjList_adj
    ptsG26_Z12 check_ptsG26_Z12

/-- Unconditional induced Euclidean unit-distance embedding of `G₂₆` in `ℝ × ℝ`. -/
theorem g26_in_real :
    IsInducedUnitDistanceEmbedding G26
      (fun v => (BiquadK.toReal ((ptsG26_Z12 v).1.toBiquadK 12),
                 BiquadK.toReal ((ptsG26_Z12 v).2.toBiquadK 12))) :=
  BiquadZ.isInducedUDG_real_of_biquadZ (by decide) (adjListBool g26Nbrs) graphOfAdjList_adj
    ptsG26_Z12 check_ptsG26_Z12

def g26PrimalSets : List (List Nat × Nat) := [
  ([2, 6, 8, 9, 13, 17, 18, 20, 25], 11),
  ([1, 7, 10, 14, 15, 21, 23], 19),
  ([1, 5, 6, 11, 15, 22], 16),
  ([0, 4, 12, 16, 18, 22, 23], 34),
  ([2, 3, 7, 9, 13, 22, 25], 4),
  ([0, 2, 6, 8, 11, 12, 18, 21, 25], 12),
  ([4, 8, 10, 12, 17, 18, 25], 22),
  ([2, 3, 7, 10, 14, 20, 24], 31),
  ([1, 5, 6, 11, 16, 19, 22], 16),
  ([2, 3, 8, 9, 13, 17, 20, 25], 12),
  ([0, 4, 8, 13, 15, 25], 8),
  ([1, 5, 6, 9, 17, 18, 21], 13),
  ([3, 5, 10, 12, 17, 19, 21, 24], 60),
  ([0, 2, 7, 11, 13, 15, 22, 23], 12),
  ([4, 8, 9, 14, 16, 18, 23], 29),
  ([1, 6, 8, 9, 14, 16, 19, 20], 12),
  ([1, 7, 9, 14, 16, 19, 20, 24], 41),
  ([1, 5, 6, 11, 15, 21], 15),
  ([0, 2, 6, 11, 13, 15, 22, 25], 12),
  ([0, 4, 8, 12, 17, 19, 23], 3),
  ([0, 5, 6, 11, 13, 15, 22, 25], 12),
  ([4, 8, 9, 13, 17, 18, 23], 10),
  ([0, 4, 13, 15, 22, 25], 26),
  ([0, 2, 6, 8, 11, 15, 21, 25], 12),
  ([2, 3, 7, 11, 13, 20, 23], 25),
  ([0, 2, 6, 8, 12, 17, 18, 21, 25], 1)
]

theorem check_g26Primal :
    checkPrimalCert 26 (adjListBool g26Nbrs) 132 g26PrimalSets = true := by
  decide

def g26Weights : Nat → Nat
  | 0 => 1
  | 1 => 3
  | 2 => 2
  | 3 => 3
  | 4 => 5
  | 5 => 2
  | 6 => 2
  | 7 => 2
  | 8 => 1
  | 9 => 1
  | 10 => 1
  | 11 => 1
  | 12 => 1
  | 13 => 1
  | 14 => 1
  | 15 => 2
  | 16 => 1
  | 17 => 1
  | 18 => 1
  | 19 => 1
  | 20 => 1
  | 21 => 1
  | 22 => 1
  | 23 => 1
  | 24 => 1
  | 25 => 1
  | _ => 0

def g26DualTree : IndepBoundTree :=
  .branch 4
    (.cover 1 [.tri 1 0 9 10, .tri 1 12 13 14, .tri 1 15 16 17, .tri 1 15 18 19, .tri 1 23 24 25, .edge 1 8 22])
    (.branch 3
      (.cover 1 [.tri 1 5 7 8, .tri 1 9 10 11, .tri 1 12 13 14, .tri 1 20 21 22, .tri 1 23 24 25, .edge 1 2 5, .edge 1 2 19, .edge 1 7 17])
      (.branch 13
        (.branch 7
          (.cover 1 [.tri 1 15 18 19, .edge 1 0 9, .edge 1 15 20, .edge 1 23 25, .singleton 2 2, .singleton 1 11, .singleton 1 22])
          (.cover 1 [.tri 1 15 18 19, .edge 1 0 9, .edge 2 2 5, .edge 1 6 23, .edge 1 8 22, .edge 1 11 17, .edge 1 15 20, .singleton 1 6, .singleton 1 25]))
        (.branch 15
          (.branch 5
            (.cover 1 [.tri 1 6 23 24, .edge 1 0 1, .edge 1 1 25, .edge 1 10 11, .edge 1 21 22, .singleton 1 1, .singleton 1 6])
            (.branch 1
              (.cover 1 [.tri 1 6 23 24, .edge 1 6 7, .edge 1 7 8, .edge 1 10 11, .edge 1 14 22, .singleton 1 21])
              (.cover 1 [.tri 1 6 23 24, .edge 1 0 10, .edge 1 6 7, .edge 1 7 8, .edge 1 11 14, .edge 1 21 22, .singleton 2 2, .singleton 1 25])))
          (.branch 1
            (.branch 7
              (.cover 1 [.tri 1 9 10 11, .tri 1 20 21 22, .edge 1 18 19, .edge 1 23 24, .singleton 1 14, .singleton 1 16])
              (.branch 22
                (.cover 1 [.tri 1 6 23 24, .tri 1 9 10 11, .edge 1 18 19, .singleton 2 5, .singleton 1 6, .singleton 1 16])
                (.cover 1 [.tri 1 6 23 24, .tri 1 9 10 11, .edge 1 5 8, .edge 1 5 14, .edge 1 16 17, .edge 1 18 19, .edge 1 20 21, .singleton 1 6])))
            (.branch 5
              (.cover 1 [.tri 1 0 9 10, .tri 1 6 23 24, .tri 1 20 21 22, .edge 1 11 17, .edge 1 18 19, .singleton 1 6, .singleton 1 12, .singleton 1 16, .singleton 1 25])
              (.branch 17
                (.cover 1 [.tri 1 0 9 10, .tri 1 6 23 24, .edge 1 2 19, .edge 1 12 20, .singleton 1 2, .singleton 1 6, .singleton 1 8, .singleton 1 18, .singleton 1 21, .singleton 1 25])
                (.branch 24
                  (.cover 1 [.tri 1 0 9 10, .tri 1 20 21 22, .edge 1 2 19, .edge 1 7 8, .edge 1 11 14, .singleton 1 2, .singleton 1 7, .singleton 1 12, .singleton 1 16])
                  (.branch 9
                    (.cover 1 [.tri 1 20 21 22, .edge 1 2 19, .edge 2 6 7, .edge 1 23 25, .singleton 1 2, .singleton 1 8, .singleton 1 14, .singleton 1 16, .singleton 1 18])
                    (.branch 22
                      (.cover 1 [.edge 1 0 10, .edge 1 2 19, .edge 2 6 7, .edge 1 23 25, .singleton 1 2, .singleton 1 11, .singleton 1 12, .singleton 1 16, .singleton 1 18])
                      (.cover 1 [.edge 1 0 10, .edge 1 2 19, .edge 2 6 7, .edge 1 11 14, .edge 1 12 20, .edge 1 16 21, .edge 1 23 25, .singleton 1 2, .singleton 1 8, .singleton 1 18]))))))))))

theorem check_g26Dual :
    checkIndepBound (adjListBool g26Nbrs) g26Weights (List.range 26) 11 g26DualTree = true := by
  decide

/-- **Theorem 2.4:** Exact fractional chromatic number **`χ_f(G₂₆) = 39 / 11 > 7 / 2`**. -/
theorem g26_chi_f_exact : HasFractionalChromaticNumber G26 (39 / 11) := by
  refine hasFractionalChromaticNumber_of_primal_dual
    (fractionalColoringOfCert (G := G26) (adjListBool g26Nbrs) graphOfAdjList_adj
      132 g26PrimalSets check_g26Primal) ?_
    (fractionalCliqueOfTree (G := G26) (adjListBool g26Nbrs) graphOfAdjList_adj
      g26Weights 11 (by decide) g26DualTree check_g26Dual) ?_
  · rw [fractionalColoringOfCert_totalWeight]
    have hnum : (g26PrimalSets.map Prod.snd).sum = 468 := by decide
    rw [hnum]; norm_num
  · rw [fractionalCliqueOfTree_totalWeight]
    have hsum : (∑ v : Fin 26, g26Weights v.val) = 39 := by rw [sum_fin_nat_eq_range]; decide
    rw [hsum]; norm_num

end WitnessG26

/-! ## 2. Theorem 2.5: 3-Layer Ablation of Inward-Hinge `G_{FU,57}` (`7/2 → 32/9 → 311/86`) -/

section FisherUllman57Inward

def fu57CombNbrs : Nat → List Nat
  | 0 => [1, 2, 3, 23, 42, 43]
  | 1 => [0, 3, 4, 26, 33, 34]
  | 2 => [0, 3, 5, 6, 14, 35, 45, 46]
  | 3 => [0, 1, 2, 4, 6, 7, 17, 39, 40, 51, 52]
  | 4 => [1, 3, 7, 8, 20, 30, 31, 44]
  | 5 => [2, 6, 9, 41, 48, 49]
  | 6 => [2, 3, 5, 7, 9, 10, 21, 22, 32, 54, 55]
  | 7 => [3, 4, 6, 8, 10, 11, 24, 25, 36, 37, 47]
  | 8 => [4, 7, 11, 27, 28, 53]
  | 9 => [5, 6, 10, 12, 13, 38]
  | 10 => [6, 7, 9, 11, 15, 16, 29, 50]
  | 11 => [7, 8, 10, 18, 19, 56]
  | 12 => [9, 13, 14]
  | 13 => [9, 12, 14]
  | 14 => [2, 12, 13]
  | 15 => [10, 16, 17]
  | 16 => [10, 15, 17]
  | 17 => [3, 15, 16]
  | 18 => [11, 19, 20]
  | 19 => [11, 18, 20]
  | 20 => [4, 18, 19]
  | 21 => [6, 22, 23]
  | 22 => [6, 21, 23]
  | 23 => [0, 21, 22]
  | 24 => [7, 25, 26]
  | 25 => [7, 24, 26]
  | 26 => [1, 24, 25]
  | 27 => [8, 28, 29]
  | 28 => [8, 27, 29]
  | 29 => [10, 27, 28]
  | 30 => [4, 31, 32]
  | 31 => [4, 30, 32]
  | 32 => [6, 30, 31]
  | 33 => [1, 34, 35]
  | 34 => [1, 33, 35]
  | 35 => [2, 33, 34]
  | 36 => [7, 37, 38]
  | 37 => [7, 36, 38]
  | 38 => [9, 36, 37]
  | 39 => [3, 40, 41]
  | 40 => [3, 39, 41]
  | 41 => [5, 39, 40]
  | 42 => [0, 43, 44]
  | 43 => [0, 42, 44]
  | 44 => [4, 42, 43]
  | 45 => [2, 46, 47]
  | 46 => [2, 45, 47]
  | 47 => [7, 45, 46]
  | 48 => [5, 49, 50]
  | 49 => [5, 48, 50]
  | 50 => [10, 48, 49]
  | 51 => [3, 52, 53]
  | 52 => [3, 51, 53]
  | 53 => [8, 51, 52]
  | 54 => [6, 55, 56]
  | 55 => [6, 54, 56]
  | 56 => [11, 54, 55]
  | _ => []

theorem fu57CombNbrs_symm :
    ∀ u v : Fin 57, adjListBool fu57CombNbrs u.val v.val = adjListBool fu57CombNbrs v.val u.val :=
  checkAdjSymm_sound (by decide)

theorem fu57CombNbrs_irr : ∀ u : Fin 57, adjListBool fu57CombNbrs u.val u.val = false :=
  checkAdjIrr_sound (by decide)

/-- Layer 1 (`114` edges): pure combinatorial spindle core `G_{comb, 114}` of `G_{FU, 57}`. -/
abbrev G_FU57_comb : SimpleGraph (Fin 57) :=
  graphOfAdjList 57 fu57CombNbrs fu57CombNbrs_symm fu57CombNbrs_irr

def fu57CombPrimalSets : List (List Nat × Nat) := [
  ([3, 5, 8, 10, 14, 20, 23, 26, 32, 35, 38, 44, 47, 56], 1),
  ([0, 4, 6, 11, 12, 17, 24, 29, 33, 36, 41, 45, 50, 53], 1),
  ([1, 2, 7, 9, 15, 18, 21, 27, 30, 39, 42, 48, 51, 54], 1),
  ([0, 5, 7, 13, 16, 19, 21, 26, 28, 31, 34, 38, 39, 44, 45, 50, 52, 55], 1),
  ([1, 6, 8, 13, 16, 19, 23, 24, 29, 30, 35, 37, 40, 43, 46, 49, 51, 56], 1),
  ([2, 4, 10, 12, 17, 18, 22, 25, 27, 32, 33, 37, 40, 42, 47, 48, 52, 55], 1),
  ([3, 9, 11, 14, 15, 20, 22, 25, 28, 31, 34, 36, 41, 43, 46, 49, 53, 54], 1)
]

theorem check_fu57CombPrimal :
    checkPrimalCert 57 (adjListBool fu57CombNbrs) 2 fu57CombPrimalSets = true := by
  decide

def fu57CombWeights : Nat → Nat
  | 0 => 1
  | 1 => 0
  | 2 => 1
  | 3 => 1
  | 4 => 0
  | 5 => 0
  | 6 => 1
  | 7 => 0
  | 8 => 0
  | 9 => 0
  | 10 => 0
  | 11 => 0
  | 12 => 0
  | 13 => 0
  | 14 => 0
  | 15 => 0
  | 16 => 0
  | 17 => 0
  | 18 => 0
  | 19 => 0
  | 20 => 0
  | 21 => 1
  | 22 => 1
  | 23 => 1
  | 24 => 0
  | 25 => 0
  | 26 => 0
  | 27 => 0
  | 28 => 0
  | 29 => 0
  | 30 => 0
  | 31 => 0
  | 32 => 0
  | 33 => 0
  | 34 => 0
  | 35 => 0
  | 36 => 0
  | 37 => 0
  | 38 => 0
  | 39 => 0
  | 40 => 0
  | 41 => 0
  | 42 => 0
  | 43 => 0
  | 44 => 0
  | 45 => 0
  | 46 => 0
  | 47 => 0
  | 48 => 0
  | 49 => 0
  | 50 => 0
  | 51 => 0
  | 52 => 0
  | 53 => 0
  | 54 => 0
  | 55 => 0
  | 56 => 0
  | _ => 0

def fu57CombDualTree : IndepBoundTree :=
  .branch 6
    (.cover 1 [.edge 1 0 23])
    (.cover 1 [.tri 1 0 2 3, .tri 1 21 22 23])

theorem check_fu57CombDual :
    checkIndepBound (adjListBool fu57CombNbrs) fu57CombWeights (List.range 57) 2 fu57CombDualTree = true := by
  decide

/-- **Theorem 2.5(1):** Layer 1 `G_{comb, 114}` has exact `χ_f = 7 / 2`. -/
theorem fu57_comb_chi_f_exact : HasFractionalChromaticNumber G_FU57_comb (7 / 2) := by
  refine hasFractionalChromaticNumber_of_primal_dual
    (fractionalColoringOfCert (G := G_FU57_comb) (adjListBool fu57CombNbrs) graphOfAdjList_adj
      2 fu57CombPrimalSets check_fu57CombPrimal) ?_
    (fractionalCliqueOfTree (G := G_FU57_comb) (adjListBool fu57CombNbrs) graphOfAdjList_adj
      fu57CombWeights 2 (by decide) fu57CombDualTree check_fu57CombDual) ?_
  · rw [fractionalColoringOfCert_totalWeight]
    have hnum : (fu57CombPrimalSets.map Prod.snd).sum = 7 := by decide
    rw [hnum]; norm_num
  · rw [fractionalCliqueOfTree_totalWeight]
    have hsum : (∑ v : Fin 57, fu57CombWeights v.val) = 7 := by rw [sum_fin_nat_eq_range]; decide
    rw [hsum]; norm_num

def fu57ParNbrs : Nat → List Nat
  | 0 => [1, 2, 3, 23, 42, 43]
  | 1 => [0, 3, 4, 26, 33, 34]
  | 2 => [0, 3, 5, 6, 14, 35, 45, 46]
  | 3 => [0, 1, 2, 4, 6, 7, 17, 39, 40, 51, 52]
  | 4 => [1, 3, 7, 8, 20, 30, 31, 44]
  | 5 => [2, 6, 9, 41, 48, 49]
  | 6 => [2, 3, 5, 7, 9, 10, 21, 22, 32, 54, 55]
  | 7 => [3, 4, 6, 8, 10, 11, 24, 25, 36, 37, 47]
  | 8 => [4, 7, 11, 27, 28, 53]
  | 9 => [5, 6, 10, 12, 13, 38]
  | 10 => [6, 7, 9, 11, 15, 16, 29, 50]
  | 11 => [7, 8, 10, 18, 19, 56]
  | 12 => [9, 13, 14, 15, 21]
  | 13 => [9, 12, 14, 16, 22]
  | 14 => [2, 12, 13, 17, 23]
  | 15 => [10, 12, 16, 17, 18, 21, 24]
  | 16 => [10, 13, 15, 17, 19, 22, 25]
  | 17 => [3, 14, 15, 16, 20, 23, 26]
  | 18 => [11, 15, 19, 20, 24]
  | 19 => [11, 16, 18, 20, 25]
  | 20 => [4, 17, 18, 19, 26]
  | 21 => [6, 12, 15, 22, 23, 24]
  | 22 => [6, 13, 16, 21, 23, 25]
  | 23 => [0, 14, 17, 21, 22, 26]
  | 24 => [7, 15, 18, 21, 25, 26]
  | 25 => [7, 16, 19, 22, 24, 26]
  | 26 => [1, 17, 20, 23, 24, 25]
  | 27 => [8, 28, 29, 30, 36]
  | 28 => [8, 27, 29, 31, 37]
  | 29 => [10, 27, 28, 32, 38]
  | 30 => [4, 27, 31, 32, 33, 36, 39]
  | 31 => [4, 28, 30, 32, 34, 37, 40]
  | 32 => [6, 29, 30, 31, 35, 38, 41]
  | 33 => [1, 30, 34, 35, 39]
  | 34 => [1, 31, 33, 35, 40]
  | 35 => [2, 32, 33, 34, 41]
  | 36 => [7, 27, 30, 37, 38, 39]
  | 37 => [7, 28, 31, 36, 38, 40]
  | 38 => [9, 29, 32, 36, 37, 41]
  | 39 => [3, 30, 33, 36, 40, 41]
  | 40 => [3, 31, 34, 37, 39, 41]
  | 41 => [5, 32, 35, 38, 39, 40]
  | 42 => [0, 43, 44, 45, 51]
  | 43 => [0, 42, 44, 46, 52]
  | 44 => [4, 42, 43, 47, 53]
  | 45 => [2, 42, 46, 47, 48, 51, 54]
  | 46 => [2, 43, 45, 47, 49, 52, 55]
  | 47 => [7, 44, 45, 46, 50, 53, 56]
  | 48 => [5, 45, 49, 50, 54]
  | 49 => [5, 46, 48, 50, 55]
  | 50 => [10, 47, 48, 49, 56]
  | 51 => [3, 42, 45, 52, 53, 54]
  | 52 => [3, 43, 46, 51, 53, 55]
  | 53 => [8, 44, 47, 51, 52, 56]
  | 54 => [6, 45, 48, 51, 55, 56]
  | 55 => [6, 46, 49, 52, 54, 56]
  | 56 => [11, 47, 50, 53, 54, 55]
  | _ => []

theorem fu57ParNbrs_symm :
    ∀ u v : Fin 57, adjListBool fu57ParNbrs u.val v.val = adjListBool fu57ParNbrs v.val u.val :=
  checkAdjSymm_sound (by decide)

theorem fu57ParNbrs_irr : ∀ u : Fin 57, adjListBool fu57ParNbrs u.val u.val = false :=
  checkAdjIrr_sound (by decide)

/-- Layer 2 (`177` edges): intra-direction parallel-spindle graph `G_{par, 177}`. -/
abbrev G_FU57_par : SimpleGraph (Fin 57) :=
  graphOfAdjList 57 fu57ParNbrs fu57ParNbrs_symm fu57ParNbrs_irr

def fu57ParPrimalSets : List (List Nat × Nat) := [
  ([0, 4, 6, 11, 12, 16, 24, 27, 34, 38, 39, 46, 48, 51], 375),
  ([0, 4, 6, 11, 12, 16, 26, 27, 34, 37, 41, 46, 50, 51], 1692),
  ([0, 4, 6, 11, 12, 17, 24, 27, 35, 38, 39, 45, 50, 53], 287),
  ([0, 4, 6, 11, 12, 17, 25, 29, 34, 36, 41, 47, 49, 51], 592),
  ([0, 4, 6, 11, 13, 17, 24, 28, 33, 36, 41, 47, 48, 51], 707),
  ([0, 4, 6, 11, 13, 17, 24, 28, 35, 36, 40, 46, 50, 51], 4),
  ([0, 4, 6, 11, 13, 17, 24, 28, 35, 38, 39, 46, 48, 53], 850),
  ([0, 4, 6, 11, 13, 17, 25, 28, 33, 38, 40, 47, 49, 52], 475),
  ([0, 4, 6, 11, 14, 15, 25, 29, 33, 36, 40, 46, 48, 51], 1266),
  ([0, 5, 7, 14, 15, 19, 22, 26, 28, 30, 35, 38, 40, 44, 45, 52, 56], 1562),
  ([0, 5, 7, 14, 15, 19, 22, 26, 28, 30, 35, 38, 40, 44, 50, 52, 54], 1562),
  ([0, 5, 7, 14, 16, 18, 21, 26, 27, 31, 35, 38, 39, 46, 50, 53, 54], 1562),
  ([0, 6, 8, 12, 17, 18, 25, 29, 31, 33, 36, 41, 44, 46, 48, 51, 56], 1559),
  ([0, 6, 8, 13, 15, 19, 26, 29, 30, 34, 37, 41, 44, 45, 49, 52, 56], 3),
  ([0, 7, 9, 14, 15, 19, 22, 26, 28, 30, 34, 41, 44, 45, 49, 52, 56], 3),
  ([0, 7, 9, 14, 16, 18, 21, 26, 27, 32, 33, 40, 44, 46, 48, 51, 56], 1559),
  ([1, 2, 7, 9, 15, 20, 23, 27, 32, 39, 42, 50, 53, 54], 287),
  ([1, 2, 7, 9, 16, 18, 21, 27, 31, 39, 42, 49, 53, 54], 375),
  ([1, 2, 7, 9, 16, 18, 21, 29, 30, 40, 44, 48, 51, 55], 1266),
  ([1, 2, 7, 9, 16, 18, 23, 28, 32, 39, 43, 50, 53, 54], 850),
  ([1, 2, 7, 9, 16, 20, 21, 27, 31, 41, 42, 49, 52, 56], 1692),
  ([1, 2, 7, 9, 16, 20, 21, 28, 32, 39, 43, 50, 51, 55], 4),
  ([1, 2, 7, 9, 17, 18, 21, 28, 32, 39, 43, 48, 51, 56], 707),
  ([1, 2, 7, 9, 17, 19, 21, 27, 32, 40, 44, 49, 51, 56], 592),
  ([1, 2, 7, 9, 17, 19, 22, 28, 32, 40, 43, 48, 53, 55], 475),
  ([1, 5, 7, 13, 15, 19, 23, 28, 30, 35, 38, 40, 43, 45, 50, 53, 55], 1562),
  ([1, 6, 8, 12, 16, 20, 23, 24, 31, 35, 38, 39, 44, 46, 48, 51, 56], 1562),
  ([1, 6, 8, 13, 15, 20, 23, 25, 29, 30, 37, 41, 44, 45, 49, 52, 56], 1562),
  ([1, 6, 8, 13, 15, 20, 23, 25, 29, 35, 37, 39, 44, 45, 49, 52, 56], 1562),
  ([1, 6, 11, 13, 15, 20, 23, 25, 28, 30, 35, 38, 40, 43, 45, 49, 53], 1562),
  ([2, 4, 10, 12, 17, 19, 22, 24, 27, 32, 34, 37, 39, 42, 47, 49, 52, 54], 5637),
  ([2, 4, 10, 13, 17, 18, 21, 25, 28, 32, 33, 36, 40, 43, 47, 48, 51, 55], 2173),
  ([3, 5, 8, 10, 12, 19, 22, 26, 31, 35, 36, 42, 46, 56], 1692),
  ([3, 5, 8, 10, 12, 19, 23, 24, 31, 33, 36, 42, 46, 54], 375),
  ([3, 5, 8, 10, 12, 20, 23, 24, 30, 35, 38, 42, 47, 54], 287),
  ([3, 5, 8, 10, 13, 18, 21, 26, 32, 33, 36, 43, 47, 54], 707),
  ([3, 5, 8, 10, 13, 18, 23, 25, 32, 34, 37, 43, 47, 55], 475),
  ([3, 5, 8, 10, 13, 20, 21, 25, 31, 35, 36, 43, 47, 54], 4),
  ([3, 5, 8, 10, 13, 20, 23, 24, 31, 33, 38, 43, 47, 54], 850),
  ([3, 5, 8, 10, 14, 18, 21, 25, 31, 33, 36, 44, 45, 55], 1266),
  ([3, 5, 8, 10, 14, 19, 21, 26, 32, 34, 36, 42, 47, 55], 592),
  ([3, 5, 11, 13, 15, 20, 23, 25, 28, 30, 34, 38, 43, 45, 50, 53, 55], 1562),
  ([3, 8, 9, 14, 15, 19, 22, 26, 29, 30, 34, 37, 41, 43, 45, 49, 56], 3),
  ([3, 8, 9, 14, 16, 18, 21, 26, 29, 31, 33, 36, 41, 42, 47, 48, 55], 1559),
  ([3, 9, 11, 14, 15, 22, 26, 29, 30, 34, 37, 41, 43, 45, 50, 53, 55], 1562),
  ([3, 9, 11, 14, 20, 22, 24, 29, 30, 34, 37, 41, 43, 45, 50, 53, 55], 1562),
  ([3, 9, 11, 16, 20, 23, 24, 29, 31, 33, 36, 41, 42, 46, 50, 53, 54], 1562)
]

theorem check_fu57ParPrimal :
    checkPrimalCert 57 (adjListBool fu57ParNbrs) 14058 fu57ParPrimalSets = true := by
  decide

def fu57ParWeights : Nat → Nat
  | 0 => 3
  | 1 => 3
  | 2 => 4
  | 3 => 7
  | 4 => 4
  | 5 => 3
  | 6 => 7
  | 7 => 7
  | 8 => 3
  | 9 => 3
  | 10 => 4
  | 11 => 3
  | 12 => 1
  | 13 => 1
  | 14 => 1
  | 15 => 1
  | 16 => 1
  | 17 => 1
  | 18 => 1
  | 19 => 1
  | 20 => 1
  | 21 => 1
  | 22 => 1
  | 23 => 1
  | 24 => 1
  | 25 => 1
  | 26 => 1
  | 27 => 1
  | 28 => 1
  | 29 => 1
  | 30 => 1
  | 31 => 1
  | 32 => 1
  | 33 => 1
  | 34 => 1
  | 35 => 1
  | 36 => 1
  | 37 => 1
  | 38 => 1
  | 39 => 1
  | 40 => 1
  | 41 => 1
  | 42 => 1
  | 43 => 1
  | 44 => 1
  | 45 => 1
  | 46 => 1
  | 47 => 1
  | 48 => 1
  | 49 => 1
  | 50 => 1
  | 51 => 1
  | 52 => 1
  | 53 => 1
  | 54 => 1
  | 55 => 1
  | 56 => 1
  | _ => 0

def fu57ParDualTree : IndepBoundTree :=
  .branch 3
    (.branch 10
      (.cover 1 [.tri 1 5 48 49, .tri 1 8 27 28, .tri 1 12 13 14, .tri 1 18 19 20, .tri 1 21 22 23, .tri 1 24 25 26, .tri 1 30 31 32, .tri 1 33 34 35, .tri 1 36 37 38, .tri 1 42 43 44, .tri 1 45 46 47, .tri 1 54 55 56, .edge 1 5 41, .edge 1 8 53, .singleton 1 5, .singleton 1 8])
      (.branch 5
        (.branch 8
          (.cover 1 [.tri 1 12 13 14, .tri 1 15 18 24, .tri 1 16 19 25, .tri 1 21 22 23, .tri 1 29 32 38, .tri 1 33 34 35, .tri 1 42 43 44, .tri 1 45 46 47, .tri 1 54 55 56, .edge 1 20 26, .edge 1 30 31, .edge 1 36 37, .singleton 1 50])
          (.cover 1 [.tri 1 11 18 19, .tri 1 12 13 14, .tri 1 15 21 24, .tri 1 16 22 25, .tri 1 27 28 29, .tri 1 30 31 32, .tri 1 33 34 35, .tri 1 36 37 38, .tri 1 42 43 44, .tri 1 45 46 47, .tri 1 54 55 56, .edge 1 20 26, .singleton 2 11, .singleton 1 23, .singleton 1 50, .singleton 1 53]))
        (.branch 8
          (.cover 1 [.tri 1 9 12 13, .tri 1 15 18 24, .tri 1 16 19 25, .tri 1 21 22 23, .tri 1 29 32 38, .tri 1 33 34 35, .tri 1 42 43 44, .tri 1 45 46 47, .tri 1 48 49 50, .tri 1 54 55 56, .edge 1 20 26, .edge 1 30 31, .edge 1 36 37, .singleton 2 9, .singleton 1 14, .singleton 1 41])
          (.cover 1 [.tri 1 9 12 13, .tri 1 11 18 19, .tri 1 15 21 24, .tri 1 16 22 25, .tri 1 27 28 29, .tri 1 30 31 32, .tri 1 33 34 35, .tri 1 36 37 38, .tri 1 42 43 44, .tri 1 45 46 47, .tri 1 48 49 50, .tri 1 54 55 56, .edge 1 14 23, .edge 1 20 26, .singleton 2 9, .singleton 2 11, .singleton 1 41, .singleton 1 53]))))
    (.branch 6
      (.branch 4
        (.cover 1 [.tri 1 0 42 43, .tri 1 11 18 19, .tri 1 12 13 14, .tri 1 15 16 17, .tri 1 24 25 26, .tri 1 27 28 29, .tri 1 33 34 35, .tri 1 36 37 38, .tri 1 39 40 41, .tri 1 45 46 47, .tri 1 48 49 50, .tri 1 51 52 53, .edge 1 0 23, .edge 1 11 56, .singleton 1 0, .singleton 1 11])
        (.branch 0
          (.branch 8
            (.cover 1 [.tri 1 12 13 14, .tri 1 15 16 17, .tri 1 18 19 20, .tri 1 24 25 26, .tri 1 30 33 39, .tri 1 31 34 40, .tri 1 36 37 38, .tri 1 45 46 47, .tri 1 48 49 50, .edge 1 35 41, .edge 1 51 52, .singleton 1 29, .singleton 1 44, .singleton 1 56])
            (.cover 1 [.tri 1 11 18 19, .tri 1 12 13 14, .tri 1 15 16 17, .tri 1 24 25 26, .tri 1 27 28 29, .tri 1 30 33 39, .tri 1 31 34 40, .tri 1 36 37 38, .tri 1 44 47 53, .tri 1 48 49 50, .edge 1 11 56, .edge 1 35 41, .edge 1 45 46, .edge 1 51 52, .singleton 1 11, .singleton 1 20]))
          (.branch 8
            (.cover 1 [.tri 1 1 33 34, .tri 1 12 13 14, .tri 1 15 16 17, .tri 1 18 19 20, .tri 1 24 25 26, .tri 1 30 36 39, .tri 1 31 37 40, .tri 1 42 43 44, .tri 1 45 46 47, .tri 1 48 49 50, .edge 1 29 38, .edge 1 35 41, .edge 1 51 52, .singleton 2 1, .singleton 1 23, .singleton 1 56])
            (.cover 1 [.tri 1 1 33 34, .tri 1 11 18 19, .tri 1 12 13 14, .tri 1 15 16 17, .tri 1 24 25 26, .tri 1 27 28 29, .tri 1 30 36 39, .tri 1 31 37 40, .tri 1 42 43 44, .tri 1 45 46 47, .tri 1 48 49 50, .tri 1 51 52 53, .edge 1 11 56, .edge 1 35 41, .singleton 2 1, .singleton 1 11, .singleton 1 20, .singleton 1 23, .singleton 1 38]))))
      (.branch 7
        (.branch 2
          (.cover 1 [.tri 1 1 33 34, .tri 1 9 12 13, .tri 1 15 16 17, .tri 1 18 19 20, .tri 1 21 22 23, .tri 1 27 28 29, .tri 1 30 31 32, .tri 1 39 40 41, .tri 1 42 43 44, .tri 1 48 49 50, .tri 1 51 52 53, .tri 1 54 55 56, .edge 1 1 26, .edge 1 9 38, .singleton 1 1, .singleton 1 9])
          (.branch 0
            (.branch 5
              (.cover 1 [.tri 1 12 13 14, .tri 1 15 16 17, .tri 1 18 19 20, .tri 1 27 28 29, .tri 1 30 31 32, .tri 1 33 34 35, .tri 1 45 51 54, .tri 1 46 52 55, .edge 1 21 22, .edge 1 39 40, .edge 1 44 53, .edge 1 50 56, .singleton 1 26, .singleton 1 38])
              (.cover 1 [.tri 1 9 12 13, .tri 1 15 16 17, .tri 1 18 19 20, .tri 1 27 28 29, .tri 1 30 31 32, .tri 1 33 34 35, .tri 1 39 40 41, .tri 1 45 48 54, .tri 1 46 49 55, .tri 1 51 52 53, .edge 1 9 38, .edge 1 21 22, .edge 1 50 56, .singleton 1 9, .singleton 1 14, .singleton 1 26, .singleton 1 44]))
            (.branch 5
              (.cover 1 [.tri 1 1 33 34, .tri 1 12 13 14, .tri 1 15 16 17, .tri 1 18 19 20, .tri 1 21 22 23, .tri 1 27 28 29, .tri 1 30 31 32, .tri 1 42 43 44, .tri 1 45 51 54, .tri 1 46 52 55, .edge 1 1 26, .edge 1 39 40, .edge 1 50 56, .singleton 1 1, .singleton 1 35, .singleton 1 38, .singleton 1 53])
              (.cover 1 [.tri 1 1 33 34, .tri 1 9 12 13, .tri 1 14 17 23, .tri 1 18 19 20, .tri 1 27 28 29, .tri 1 30 31 32, .tri 1 39 40 41, .tri 1 42 43 44, .tri 1 45 48 54, .tri 1 46 49 55, .tri 1 51 52 53, .edge 1 1 26, .edge 1 9 38, .edge 1 15 16, .edge 1 21 22, .edge 1 50 56, .singleton 1 1, .singleton 1 9, .singleton 1 35]))))
        (.branch 2
          (.branch 4
            (.branch 10
              (.cover 1 [.tri 1 17 23 26, .tri 1 32 38 41, .tri 1 47 53 56, .edge 1 12 13, .edge 1 18 19, .edge 1 21 22, .edge 1 24 25, .edge 1 27 28, .edge 1 33 34, .edge 1 36 37, .edge 1 39 40, .edge 1 42 43, .edge 1 48 49, .edge 1 51 52, .edge 1 54 55])
              (.cover 1 [.tri 1 9 12 13, .tri 1 11 18 19, .tri 1 15 16 17, .tri 1 21 22 23, .tri 1 24 25 26, .tri 1 27 28 29, .tri 1 32 38 41, .tri 1 47 50 56, .tri 1 51 52 53, .edge 1 33 34, .edge 1 36 37, .edge 1 39 40, .edge 1 42 43, .edge 1 48 49, .edge 1 54 55, .singleton 2 9, .singleton 2 11]))
            (.branch 10
              (.cover 1 [.tri 1 1 33 34, .tri 1 8 27 28, .tri 1 17 20 26, .tri 1 21 22 23, .tri 1 30 31 32, .tri 1 36 37 38, .tri 1 39 40 41, .tri 1 42 43 44, .tri 1 47 53 56, .edge 1 12 13, .edge 1 18 19, .edge 1 24 25, .edge 1 48 49, .edge 1 51 52, .edge 1 54 55, .singleton 2 1, .singleton 2 8])
              (.cover 1 [.tri 1 1 33 34, .tri 1 8 27 28, .tri 1 9 12 13, .tri 1 11 18 19, .tri 1 15 16 17, .tri 1 21 22 23, .tri 1 24 25 26, .tri 1 29 32 38, .tri 1 30 36 39, .tri 1 31 37 40, .tri 1 42 43 44, .tri 1 47 50 56, .tri 1 51 52 53, .edge 2 8 11, .edge 1 48 49, .edge 1 54 55, .singleton 2 1, .singleton 2 9, .singleton 1 20, .singleton 1 41])))
          (.branch 4
            (.cover 1 [.tri 1 0 42 43, .tri 1 5 48 49, .tri 1 9 12 13, .tri 1 10 15 16, .tri 1 11 18 19, .tri 1 14 17 23, .tri 1 24 25 26, .tri 1 27 28 29, .tri 1 32 35 41, .tri 1 36 37 38, .tri 1 45 46 47, .tri 1 51 52 53, .tri 1 54 55 56, .edge 2 5 9, .edge 2 10 11, .edge 1 10 50, .edge 1 21 22, .edge 1 33 34, .edge 1 39 40, .singleton 2 0])
            (.branch 10
              (.cover 1 [.tri 1 0 42 43, .tri 1 1 33 34, .tri 1 5 48 49, .tri 1 8 27 28, .tri 1 12 13 14, .tri 1 17 20 26, .tri 1 21 22 23, .tri 1 30 31 32, .tri 1 36 37 38, .tri 1 39 40 41, .tri 1 44 47 53, .tri 1 45 51 54, .tri 1 46 52 55, .edge 2 0 1, .edge 1 18 19, .edge 1 24 25, .singleton 2 5, .singleton 2 8, .singleton 1 35, .singleton 1 56])
              (.cover 1 [.tri 1 0 42 43, .tri 1 1 33 34, .tri 1 5 48 49, .tri 1 8 27 28, .tri 1 9 12 13, .tri 1 11 18 19, .tri 1 14 17 23, .tri 1 15 21 24, .tri 1 16 22 25, .tri 1 29 32 38, .tri 1 30 36 39, .tri 1 31 37 40, .tri 1 44 47 53, .tri 1 45 51 54, .tri 1 46 52 55, .edge 2 0 1, .edge 2 5 9, .edge 2 8 11, .edge 1 20 26, .edge 1 35 41, .edge 1 50 56]))))))

theorem check_fu57ParDual :
    checkIndepBound (adjListBool fu57ParNbrs) fu57ParWeights (List.range 57) 27 fu57ParDualTree = true := by
  decide

/-- **Theorem 2.5(2):** Layer 2 `G_{par, 177}` has exact `χ_f = 32 / 9`. -/
theorem fu57_par_chi_f_exact : HasFractionalChromaticNumber G_FU57_par (32 / 9) := by
  refine hasFractionalChromaticNumber_of_primal_dual
    (fractionalColoringOfCert (G := G_FU57_par) (adjListBool fu57ParNbrs) graphOfAdjList_adj
      14058 fu57ParPrimalSets check_fu57ParPrimal) ?_
    (fractionalCliqueOfTree (G := G_FU57_par) (adjListBool fu57ParNbrs) graphOfAdjList_adj
      fu57ParWeights 27 (by decide) fu57ParDualTree check_fu57ParDual) ?_
  · rw [fractionalColoringOfCert_totalWeight]
    have hnum : (fu57ParPrimalSets.map Prod.snd).sum = 49984 := by decide
    rw [hnum]; norm_num
  · rw [fractionalCliqueOfTree_totalWeight]
    have hsum : (∑ v : Fin 57, fu57ParWeights v.val) = 96 := by rw [sum_fin_nat_eq_range]; decide
    rw [hsum]; norm_num

def fu57FullNbrs : Nat → List Nat
  | 0 => [1, 2, 3, 23, 42, 43]
  | 1 => [0, 3, 4, 26, 33, 34]
  | 2 => [0, 3, 5, 6, 14, 35, 45, 46]
  | 3 => [0, 1, 2, 4, 6, 7, 17, 39, 40, 51, 52]
  | 4 => [1, 3, 7, 8, 20, 30, 31, 44]
  | 5 => [2, 6, 9, 41, 48, 49]
  | 6 => [2, 3, 5, 7, 9, 10, 21, 22, 32, 54, 55]
  | 7 => [3, 4, 6, 8, 10, 11, 24, 25, 36, 37, 47]
  | 8 => [4, 7, 11, 27, 28, 53]
  | 9 => [5, 6, 10, 12, 13, 38]
  | 10 => [6, 7, 9, 11, 15, 16, 29, 50]
  | 11 => [7, 8, 10, 18, 19, 56]
  | 12 => [9, 13, 14, 15, 21]
  | 13 => [9, 12, 14, 16, 22, 37, 46]
  | 14 => [2, 12, 13, 17, 23]
  | 15 => [10, 12, 16, 17, 18, 21, 24, 39, 48]
  | 16 => [10, 13, 15, 17, 19, 22, 25, 28, 52]
  | 17 => [3, 14, 15, 16, 20, 23, 26]
  | 18 => [11, 15, 19, 20, 24, 30, 54]
  | 19 => [11, 16, 18, 20, 25]
  | 20 => [4, 17, 18, 19, 26]
  | 21 => [6, 12, 15, 22, 23, 24]
  | 22 => [6, 13, 16, 21, 23, 25, 31, 43, 54]
  | 23 => [0, 14, 17, 21, 22, 26]
  | 24 => [7, 15, 18, 21, 25, 26, 33, 37, 45]
  | 25 => [7, 16, 19, 22, 24, 26]
  | 26 => [1, 17, 20, 23, 24, 25]
  | 27 => [8, 28, 29, 30, 36]
  | 28 => [8, 16, 27, 29, 31, 37, 52]
  | 29 => [10, 27, 28, 32, 38]
  | 30 => [4, 18, 27, 31, 32, 33, 36, 39, 54]
  | 31 => [4, 22, 28, 30, 32, 34, 37, 40, 43]
  | 32 => [6, 29, 30, 31, 35, 38, 41]
  | 33 => [1, 24, 30, 34, 35, 39, 45]
  | 34 => [1, 31, 33, 35, 40]
  | 35 => [2, 32, 33, 34, 41]
  | 36 => [7, 27, 30, 37, 38, 39]
  | 37 => [7, 13, 24, 28, 31, 36, 38, 40, 46]
  | 38 => [9, 29, 32, 36, 37, 41]
  | 39 => [3, 15, 30, 33, 36, 40, 41, 48, 52]
  | 40 => [3, 31, 34, 37, 39, 41]
  | 41 => [5, 32, 35, 38, 39, 40]
  | 42 => [0, 43, 44, 45, 51]
  | 43 => [0, 22, 31, 42, 44, 46, 52]
  | 44 => [4, 42, 43, 47, 53]
  | 45 => [2, 24, 33, 42, 46, 47, 48, 51, 54]
  | 46 => [2, 13, 37, 43, 45, 47, 49, 52, 55]
  | 47 => [7, 44, 45, 46, 50, 53, 56]
  | 48 => [5, 15, 39, 45, 49, 50, 54]
  | 49 => [5, 46, 48, 50, 55]
  | 50 => [10, 47, 48, 49, 56]
  | 51 => [3, 42, 45, 52, 53, 54]
  | 52 => [3, 16, 28, 39, 43, 46, 51, 53, 55]
  | 53 => [8, 44, 47, 51, 52, 56]
  | 54 => [6, 18, 22, 30, 45, 48, 51, 55, 56]
  | 55 => [6, 46, 49, 52, 54, 56]
  | 56 => [11, 47, 50, 53, 54, 55]
  | _ => []

theorem fu57FullNbrs_symm :
    ∀ u v : Fin 57, adjListBool fu57FullNbrs u.val v.val = adjListBool fu57FullNbrs v.val u.val :=
  checkAdjSymm_sound (by decide)

theorem fu57FullNbrs_irr : ∀ u : Fin 57, adjListBool fu57FullNbrs u.val u.val = false :=
  checkAdjIrr_sound (by decide)

/-- Layer 3 (`198` edges): full induced inward-hinge Fisher–Ullman UDG `G_{FU, 57}`. -/
abbrev G_FU57 : SimpleGraph (Fin 57) :=
  graphOfAdjList 57 fu57FullNbrs fu57FullNbrs_symm fu57FullNbrs_irr

def ptsFU57_in_Z12 (v : Fin 57) : BiquadZ × BiquadZ :=
  match v.val with
  | 0 => (⟨12, 0, 0, 0⟩, ⟨0, 12, 0, 0⟩)
  | 1 => (⟨24, 0, 0, 0⟩, ⟨0, 12, 0, 0⟩)
  | 2 => (⟨6, 0, 0, 0⟩, ⟨0, 6, 0, 0⟩)
  | 3 => (⟨18, 0, 0, 0⟩, ⟨0, 6, 0, 0⟩)
  | 4 => (⟨30, 0, 0, 0⟩, ⟨0, 6, 0, 0⟩)
  | 5 => (⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩)
  | 6 => (⟨12, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩)
  | 7 => (⟨24, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩)
  | 8 => (⟨36, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩)
  | 9 => (⟨6, 0, 0, 0⟩, ⟨0, -6, 0, 0⟩)
  | 10 => (⟨18, 0, 0, 0⟩, ⟨0, -6, 0, 0⟩)
  | 11 => (⟨30, 0, 0, 0⟩, ⟨0, -6, 0, 0⟩)
  | 12 => (⟨1, 0, 0, -1⟩, ⟨0, -1, -1, 0⟩)
  | 13 => (⟨11, 0, 0, -1⟩, ⟨0, -1, 1, 0⟩)
  | 14 => (⟨6, 0, 0, -2⟩, ⟨0, 4, 0, 0⟩)
  | 15 => (⟨13, 0, 0, -1⟩, ⟨0, -1, -1, 0⟩)
  | 16 => (⟨23, 0, 0, -1⟩, ⟨0, -1, 1, 0⟩)
  | 17 => (⟨18, 0, 0, -2⟩, ⟨0, 4, 0, 0⟩)
  | 18 => (⟨25, 0, 0, -1⟩, ⟨0, -1, -1, 0⟩)
  | 19 => (⟨35, 0, 0, -1⟩, ⟨0, -1, 1, 0⟩)
  | 20 => (⟨30, 0, 0, -2⟩, ⟨0, 4, 0, 0⟩)
  | 21 => (⟨7, 0, 0, -1⟩, ⟨0, 5, -1, 0⟩)
  | 22 => (⟨17, 0, 0, -1⟩, ⟨0, 5, 1, 0⟩)
  | 23 => (⟨12, 0, 0, -2⟩, ⟨0, 10, 0, 0⟩)
  | 24 => (⟨19, 0, 0, -1⟩, ⟨0, 5, -1, 0⟩)
  | 25 => (⟨29, 0, 0, -1⟩, ⟨0, 5, 1, 0⟩)
  | 26 => (⟨24, 0, 0, -2⟩, ⟨0, 10, 0, 0⟩)
  | 27 => (⟨31, 0, 0, 1⟩, ⟨0, -5, -1, 0⟩)
  | 28 => (⟨26, 0, 0, 0⟩, ⟨0, 0, -2, 0⟩)
  | 29 => (⟨21, 0, 0, 1⟩, ⟨0, -5, -3, 0⟩)
  | 30 => (⟨25, 0, 0, 1⟩, ⟨0, 1, -1, 0⟩)
  | 31 => (⟨20, 0, 0, 0⟩, ⟨0, 6, -2, 0⟩)
  | 32 => (⟨15, 0, 0, 1⟩, ⟨0, 1, -3, 0⟩)
  | 33 => (⟨19, 0, 0, 1⟩, ⟨0, 7, -1, 0⟩)
  | 34 => (⟨14, 0, 0, 0⟩, ⟨0, 12, -2, 0⟩)
  | 35 => (⟨9, 0, 0, 1⟩, ⟨0, 7, -3, 0⟩)
  | 36 => (⟨19, 0, 0, 1⟩, ⟨0, -5, -1, 0⟩)
  | 37 => (⟨14, 0, 0, 0⟩, ⟨0, 0, -2, 0⟩)
  | 38 => (⟨9, 0, 0, 1⟩, ⟨0, -5, -3, 0⟩)
  | 39 => (⟨13, 0, 0, 1⟩, ⟨0, 1, -1, 0⟩)
  | 40 => (⟨8, 0, 0, 0⟩, ⟨0, 6, -2, 0⟩)
  | 41 => (⟨3, 0, 0, 1⟩, ⟨0, 1, -3, 0⟩)
  | 42 => (⟨22, 0, 0, 0⟩, ⟨0, 12, 2, 0⟩)
  | 43 => (⟨17, 0, 0, 1⟩, ⟨0, 7, 1, 0⟩)
  | 44 => (⟨27, 0, 0, 1⟩, ⟨0, 7, 3, 0⟩)
  | 45 => (⟨16, 0, 0, 0⟩, ⟨0, 6, 2, 0⟩)
  | 46 => (⟨11, 0, 0, 1⟩, ⟨0, 1, 1, 0⟩)
  | 47 => (⟨21, 0, 0, 1⟩, ⟨0, 1, 3, 0⟩)
  | 48 => (⟨10, 0, 0, 0⟩, ⟨0, 0, 2, 0⟩)
  | 49 => (⟨5, 0, 0, 1⟩, ⟨0, -5, 1, 0⟩)
  | 50 => (⟨15, 0, 0, 1⟩, ⟨0, -5, 3, 0⟩)
  | 51 => (⟨28, 0, 0, 0⟩, ⟨0, 6, 2, 0⟩)
  | 52 => (⟨23, 0, 0, 1⟩, ⟨0, 1, 1, 0⟩)
  | 53 => (⟨33, 0, 0, 1⟩, ⟨0, 1, 3, 0⟩)
  | 54 => (⟨22, 0, 0, 0⟩, ⟨0, 0, 2, 0⟩)
  | 55 => (⟨17, 0, 0, 1⟩, ⟨0, -5, 1, 0⟩)
  | _ => (⟨27, 0, 0, 1⟩, ⟨0, -5, 3, 0⟩)

theorem check_ptsFU57_in_Z12 :
    BiquadZ.checkInducedBiquadZ 57 12 (adjListBool fu57FullNbrs) ptsFU57_in_Z12 = true := by
  decide

/-- Unconditional induced Euclidean unit-distance embedding of inward-hinge `G_{FU, 57}` in `ℝ × ℝ`. -/
theorem fu57_in_real :
    IsInducedUnitDistanceEmbedding G_FU57
      (fun v => (BiquadK.toReal ((ptsFU57_in_Z12 v).1.toBiquadK 12),
                 BiquadK.toReal ((ptsFU57_in_Z12 v).2.toBiquadK 12))) :=
  BiquadZ.isInducedUDG_real_of_biquadZ (by decide) (adjListBool fu57FullNbrs) graphOfAdjList_adj
    ptsFU57_in_Z12 check_ptsFU57_in_Z12

theorem fu57_layer_subgraphs : G_FU57_comb ≤ G_FU57_par ∧ G_FU57_par ≤ G_FU57 :=
  ⟨checkAdjSub_sound (by decide), checkAdjSub_sound (by decide)⟩

def fu57FullPrimalSets : List (List Nat × Nat) := [
  ([0, 4, 5, 10, 12, 17, 19, 22, 24, 28, 34, 38, 39, 46, 51, 56], 4),
  ([0, 4, 6, 11, 12, 16, 24, 27, 34, 38, 39, 46, 50, 51], 37),
  ([0, 4, 6, 11, 12, 17, 25, 27, 33, 37, 41, 47, 48, 52], 36),
  ([0, 4, 6, 11, 13, 17, 24, 28, 34, 38, 39, 47, 49, 51], 24),
  ([0, 4, 6, 11, 14, 15, 25, 27, 34, 37, 41, 45, 49, 52], 31),
  ([0, 4, 6, 12, 17, 18, 25, 27, 33, 37, 41, 48, 52, 56], 4),
  ([0, 5, 7, 13, 15, 19, 26, 27, 31, 33, 38, 44, 50, 52, 54], 28),
  ([0, 5, 7, 14, 15, 19, 22, 26, 30, 35, 38, 40, 44, 45, 52, 56], 38),
  ([0, 5, 7, 14, 16, 21, 26, 27, 31, 35, 38, 39, 46, 50, 53, 54], 38),
  ([0, 6, 8, 13, 17, 18, 25, 29, 31, 33, 36, 41, 44, 48, 52, 56], 10),
  ([0, 6, 8, 14, 15, 19, 26, 29, 30, 34, 37, 41, 44, 45, 49, 52, 56], 19),
  ([0, 6, 8, 14, 15, 20, 25, 29, 30, 34, 37, 41, 44, 45, 49, 52, 56], 23),
  ([0, 7, 9, 14, 15, 19, 22, 26, 29, 30, 34, 41, 44, 45, 49, 52, 56], 19),
  ([0, 7, 9, 14, 15, 19, 22, 26, 29, 30, 35, 40, 44, 45, 49, 52, 56], 23),
  ([0, 7, 9, 14, 18, 22, 26, 28, 32, 33, 40, 44, 46, 48, 51, 56], 10),
  ([1, 2, 7, 9, 15, 19, 22, 29, 30, 40, 42, 49, 52, 56], 31),
  ([1, 2, 7, 9, 16, 20, 21, 27, 31, 39, 42, 49, 53, 54], 37),
  ([1, 2, 7, 9, 17, 18, 22, 27, 32, 40, 42, 48, 52, 56], 36),
  ([1, 2, 7, 9, 17, 19, 21, 28, 32, 39, 43, 49, 53, 54], 24),
  ([1, 2, 7, 13, 17, 19, 21, 28, 38, 39, 43, 49, 53, 54], 4),
  ([1, 2, 8, 10, 13, 19, 23, 24, 31, 36, 41, 42, 47, 49, 52, 54], 4),
  ([1, 5, 7, 12, 16, 20, 23, 27, 31, 35, 38, 39, 42, 46, 50, 53, 54], 13),
  ([1, 5, 7, 13, 17, 18, 21, 28, 35, 38, 39, 43, 45, 50, 53, 55], 14),
  ([1, 5, 7, 14, 16, 20, 21, 27, 31, 35, 38, 39, 42, 46, 50, 53, 54], 25),
  ([1, 6, 8, 12, 16, 18, 23, 29, 35, 37, 39, 43, 45, 49, 56], 28),
  ([1, 6, 8, 12, 16, 20, 23, 24, 31, 35, 38, 39, 44, 46, 51, 56], 38),
  ([1, 6, 8, 15, 20, 23, 25, 29, 30, 37, 41, 44, 45, 49, 52, 56], 38),
  ([1, 6, 11, 12, 16, 20, 23, 24, 27, 31, 35, 38, 39, 42, 46, 50, 53], 13),
  ([1, 6, 11, 12, 16, 20, 23, 24, 27, 31, 35, 38, 39, 44, 46, 50, 51], 25),
  ([1, 6, 11, 13, 20, 23, 24, 28, 30, 35, 38, 40, 43, 47, 48, 51], 14),
  ([2, 4, 9, 11, 16, 21, 26, 27, 32, 34, 37, 39, 43, 49, 53, 54], 4),
  ([2, 4, 10, 13, 17, 18, 21, 25, 28, 32, 33, 36, 40, 43, 47, 48, 51, 55], 188),
  ([2, 4, 10, 13, 19, 23, 24, 28, 34, 38, 39, 43, 49, 53, 54], 12),
  ([2, 7, 9, 18, 22, 26, 27, 32, 33, 40, 42, 48, 52, 56], 4),
  ([3, 5, 8, 10, 12, 18, 22, 26, 32, 33, 37, 42, 47, 55], 36),
  ([3, 5, 8, 10, 12, 19, 22, 26, 30, 34, 37, 44, 45, 55], 31),
  ([3, 5, 8, 10, 12, 19, 23, 24, 31, 35, 36, 42, 46, 54], 37),
  ([3, 5, 8, 10, 13, 19, 23, 24, 32, 34, 36, 43, 47, 54], 24),
  ([3, 5, 10, 13, 19, 23, 24, 28, 32, 34, 36, 43, 53, 54], 4),
  ([3, 5, 11, 12, 16, 20, 23, 24, 27, 31, 35, 38, 42, 46, 50, 53, 54], 13),
  ([3, 5, 11, 12, 16, 20, 23, 24, 29, 31, 35, 36, 42, 46, 50, 53, 54], 25),
  ([3, 5, 11, 13, 15, 20, 23, 25, 28, 32, 33, 36, 43, 50, 53, 54], 14),
  ([3, 8, 9, 14, 15, 19, 22, 26, 29, 30, 34, 37, 41, 44, 45, 49, 56], 19),
  ([3, 8, 9, 14, 15, 19, 22, 26, 29, 30, 34, 37, 41, 44, 45, 50, 55], 23),
  ([3, 8, 9, 14, 16, 18, 21, 26, 29, 33, 37, 41, 43, 47, 48, 55], 10),
  ([3, 8, 10, 12, 18, 22, 26, 33, 37, 41, 42, 47, 48, 55], 4),
  ([3, 9, 11, 14, 15, 22, 26, 29, 30, 34, 37, 41, 45, 50, 53, 55], 38),
  ([3, 9, 11, 14, 20, 22, 24, 28, 30, 34, 41, 42, 46, 48, 53], 28),
  ([3, 9, 11, 16, 20, 23, 24, 29, 31, 36, 41, 42, 46, 50, 53, 54], 38),
  ([4, 6, 11, 13, 23, 24, 28, 34, 38, 39, 43, 47, 49, 51], 4)
]

theorem check_fu57FullPrimal :
    checkPrimalCert 57 (adjListBool fu57FullNbrs) 344 fu57FullPrimalSets = true := by
  decide

def fu57FullWeights : Nat → Nat
  | 0 => 17
  | 1 => 18
  | 2 => 29
  | 3 => 66
  | 4 => 29
  | 5 => 18
  | 6 => 66
  | 7 => 66
  | 8 => 17
  | 9 => 17
  | 10 => 29
  | 11 => 18
  | 12 => 5
  | 13 => 17
  | 14 => 3
  | 15 => 19
  | 16 => 19
  | 17 => 6
  | 18 => 16
  | 19 => 4
  | 20 => 2
  | 21 => 8
  | 22 => 28
  | 23 => 6
  | 24 => 30
  | 25 => 10
  | 26 => 8
  | 27 => 5
  | 28 => 17
  | 29 => 3
  | 30 => 19
  | 31 => 19
  | 32 => 6
  | 33 => 16
  | 34 => 4
  | 35 => 2
  | 36 => 8
  | 37 => 28
  | 38 => 6
  | 39 => 30
  | 40 => 10
  | 41 => 8
  | 42 => 5
  | 43 => 17
  | 44 => 3
  | 45 => 19
  | 46 => 19
  | 47 => 6
  | 48 => 16
  | 49 => 4
  | 50 => 2
  | 51 => 8
  | 52 => 28
  | 53 => 6
  | 54 => 30
  | 55 => 10
  | 56 => 8
  | _ => 0

theorem checkIndepBound_branch_eq {adj : Nat → Nat → Bool} {w : Nat → Nat}
    {active : List Nat} {budget v : Nat} {withV withoutV : IndepBoundTree}
    (active1 active2 : List Nat) (budget1 : Nat)
    (hwv : w v ≤ budget)
    (hact1 : active.filter (fun u => u != v && !adj v u) = active1)
    (hb1 : budget - w v = budget1)
    (hact2 : active.filter (fun u => u != v) = active2)
    (h1 : checkIndepBound adj w active1 budget1 withV = true)
    (h2 : checkIndepBound adj w active2 budget withoutV = true) :
    checkIndepBound adj w active budget (.branch v withV withoutV) = true := by
  simp only [checkIndepBound, hact1, hb1, hact2, h1, h2, decide_eq_true hwv, Bool.and_self]

def fu57FullDualSub_0 : IndepBoundTree :=
  .branch 8
    (.branch 24
      (.branch 54
        (.branch 46
          (.cover 1 [.edge 3 12 14, .edge 2 19 20, .edge 6 31 32, .edge 4 31 34, .edge 6 36 38, .edge 3 42 44, .singleton 2 12, .singleton 2 19, .singleton 6 23, .singleton 9 31, .singleton 2 35, .singleton 2 36, .singleton 2 42])
          (.branch 31
            (.cover 1 [.tri 3 12 13 14, .edge 2 12 13, .edge 2 19 20, .edge 6 36 38, .edge 3 42 44, .singleton 12 13, .singleton 2 19, .singleton 6 23, .singleton 2 35, .singleton 2 36, .singleton 2 42, .singleton 6 47])
            (.cover 1 [.tri 3 12 13 14, .tri 3 42 43 44, .edge 2 12 13, .edge 2 19 20, .edge 2 32 35, .edge 4 32 38, .edge 2 36 38, .edge 2 42 43, .singleton 12 13, .singleton 2 19, .singleton 6 23, .singleton 4 34, .singleton 6 36, .singleton 12 43, .singleton 6 47])))
        (.branch 22
          (.cover 1 [.edge 3 12 14, .edge 2 19 20, .edge 6 30 32, .edge 8 30 36, .edge 2 34 35, .edge 3 42 44, .edge 6 46 47, .edge 10 46 55, .singleton 2 12, .singleton 2 19, .singleton 5 30, .singleton 2 34, .singleton 6 38, .singleton 2 42, .singleton 3 46, .singleton 8 56])
          (.cover 1 [.tri 6 30 31 32, .tri 3 12 13 14, .tri 3 42 43 44, .edge 2 12 13, .edge 12 13 46, .edge 2 19 20, .edge 13 30 31, .edge 2 34 35, .edge 6 36 38, .edge 2 42 43, .edge 7 43 46, .edge 6 47 56, .edge 2 55 56, .singleton 2 19, .singleton 6 23, .singleton 2 34, .singleton 2 36, .singleton 5 43, .singleton 8 55])))
      (.branch 54
        (.branch 37
          (.cover 1 [.tri 3 42 43 44, .tri 2 33 34 35, .edge 3 12 14, .edge 2 12 21, .edge 2 19 20, .edge 2 19 25, .edge 6 21 23, .edge 8 25 26, .edge 2 33 34, .edge 2 42 43, .singleton 6 32, .singleton 12 33, .singleton 12 43, .singleton 6 47])
          (.cover 1 [.tri 3 12 13 14, .tri 3 42 43 44, .tri 2 33 34 35, .edge 2 12 13, .edge 12 13 46, .edge 2 19 20, .edge 2 19 25, .edge 6 21 23, .edge 8 25 26, .edge 6 31 32, .edge 2 31 34, .edge 11 31 43, .edge 6 36 38, .edge 2 42 43, .edge 1 43 46, .edge 6 46 47, .singleton 2 21, .singleton 14 33, .singleton 2 36]))
        (.cover 1 [.tri 17 13 37 46, .tri 17 22 31 43, .tri 6 21 22 23, .tri 2 30 31 32, .tri 6 36 37 38, .tri 2 45 46 47, .tri 2 18 19 20, .tri 2 33 34 35, .edge 3 12 14, .edge 2 12 21, .edge 2 18 19, .edge 12 18 30, .edge 5 22 25, .edge 5 25 26, .edge 4 30 32, .edge 1 30 33, .edge 2 33 34, .edge 11 33 45, .edge 2 36 37, .edge 3 42 44, .edge 2 42 45, .edge 4 45 47, .edge 8 55 56, .singleton 3 26, .singleton 3 37, .singleton 2 55])))
    (.branch 24
      (.branch 54
        (.cover 1 [.tri 3 12 13 14, .tri 3 42 43 44, .edge 2 12 13, .edge 12 13 46, .edge 2 19 20, .edge 5 27 28, .edge 12 28 31, .edge 6 31 32, .edge 1 31 34, .edge 2 34 35, .edge 6 36 38, .edge 2 42 43, .edge 7 43 46, .edge 6 47 53, .singleton 2 19, .singleton 6 23, .singleton 1 34, .singleton 2 36, .singleton 5 43])
        (.branch 22
          (.cover 1 [.tri 6 47 53 56, .tri 5 27 30 36, .edge 3 12 14, .edge 2 19 20, .edge 6 30 32, .edge 3 30 36, .edge 2 34 35, .edge 3 42 44, .edge 10 46 55, .singleton 2 12, .singleton 2 19, .singleton 17 28, .singleton 5 30, .singleton 2 34, .singleton 6 38, .singleton 2 42, .singleton 9 46, .singleton 2 56])
          (.cover 1 [.tri 6 30 31 32, .tri 6 47 53 56, .tri 5 27 30 36, .tri 3 12 13 14, .tri 3 42 43 44, .edge 2 12 13, .edge 12 13 46, .edge 2 19 20, .edge 13 28 31, .edge 3 30 36, .edge 2 34 35, .edge 2 42 43, .edge 7 43 46, .edge 2 55 56, .singleton 2 19, .singleton 6 23, .singleton 4 28, .singleton 5 30, .singleton 2 34, .singleton 6 38, .singleton 5 43, .singleton 8 55])))
      (.branch 54
        (.cover 1 [.tri 17 13 37 46, .tri 11 28 31 37, .tri 3 42 43 44, .tri 2 33 34 35, .edge 3 12 14, .edge 2 12 21, .edge 2 19 20, .edge 2 19 25, .edge 6 21 23, .edge 8 25 26, .edge 5 27 28, .edge 1 28 31, .edge 6 31 32, .edge 1 31 34, .edge 1 33 34, .edge 6 36 38, .edge 2 42 43, .edge 2 43 46, .edge 6 47 53, .singleton 13 33, .singleton 2 36, .singleton 10 43])
        (.branch 37
          (.cover 1 [.tri 6 21 22 23, .tri 6 47 53 56, .tri 3 42 43 44, .tri 2 18 19 20, .tri 2 33 34 35, .edge 3 12 14, .edge 2 12 21, .edge 2 18 19, .edge 12 18 30, .edge 10 22 25, .edge 12 22 43, .edge 5 27 30, .edge 2 30 32, .edge 2 33 34, .edge 12 33 45, .edge 2 42 43, .edge 2 55 56, .singleton 8 26, .singleton 4 32, .singleton 7 45, .singleton 8 55])
          (.cover 1 [.tri 17 22 31 43, .tri 6 21 22 23, .tri 2 30 31 32, .tri 6 45 46 47, .tri 5 27 30 36, .tri 3 12 13 14, .tri 2 18 19 20, .tri 2 33 34 35, .edge 2 12 13, .edge 5 13 22, .edge 7 13 46, .edge 2 18 19, .edge 12 18 30, .edge 8 25 26, .edge 4 32 38, .edge 2 33 34, .edge 12 33 45, .edge 2 36 38, .edge 3 42 44, .edge 1 42 45, .edge 6 46 55, .edge 6 53 56, .edge 2 55 56, .singleton 2 21, .singleton 2 25, .singleton 17 28, .singleton 1 36, .singleton 1 42, .singleton 2 55]))))

def fu57FullDualSub_1 : IndepBoundTree :=
  .branch 8
    (.branch 54
      (.cover 1 [.tri 17 13 37 46, .tri 8 24 25 26, .tri 6 32 38 41, .tri 3 42 43 44, .tri 2 33 34 35, .edge 3 12 14, .edge 2 12 21, .edge 2 19 20, .edge 2 19 25, .edge 6 21 23, .edge 14 24 33, .edge 8 24 37, .edge 2 31 34, .edge 3 31 37, .edge 14 31 43, .edge 2 46 47, .singleton 8 36, .singleton 2 41, .singleton 2 42, .singleton 4 47, .singleton 4 49])
      (.branch 24
        (.branch 22
          (.cover 1 [.tri 6 32 38 41, .tri 4 46 49 55, .edge 3 12 14, .edge 2 19 20, .edge 8 30 36, .edge 2 34 35, .edge 3 42 44, .edge 6 46 47, .edge 6 46 55, .singleton 2 12, .singleton 2 19, .singleton 11 30, .singleton 2 34, .singleton 2 41, .singleton 2 42, .singleton 3 46, .singleton 16 48, .singleton 8 56])
          (.cover 1 [.tri 6 30 31 32, .tri 4 46 49 55, .tri 3 12 13 14, .tri 3 42 43 44, .edge 2 12 13, .edge 12 13 46, .edge 2 19 20, .edge 13 30 31, .edge 2 34 35, .edge 6 36 38, .edge 2 42 43, .edge 3 43 46, .edge 6 47 56, .edge 2 55 56, .singleton 2 19, .singleton 6 23, .singleton 2 34, .singleton 2 36, .singleton 8 41, .singleton 9 43, .singleton 16 48, .singleton 4 55]))
        (.branch 22
          (.branch 37
            (.branch 45
              (.cover 1 [.tri 2 18 19 20, .tri 2 32 35 41, .edge 3 12 14, .edge 2 18 19, .edge 12 18 30, .edge 4 30 32, .edge 4 49 55, .edge 6 55 56, .singleton 2 12, .singleton 8 26, .singleton 3 30, .singleton 4 34, .singleton 6 41, .singleton 3 44, .singleton 2 56])
              (.branch 30
                (.cover 1 [.edge 3 12 14, .edge 2 19 20, .edge 2 34 35, .edge 3 42 44, .edge 6 47 56, .edge 4 48 49, .edge 2 55 56, .singleton 2 12, .singleton 2 19, .singleton 8 26, .singleton 2 34, .singleton 8 41, .singleton 2 42, .singleton 12 48, .singleton 8 55])
                (.cover 1 [.tri 2 18 19 20, .tri 2 32 35 41, .edge 3 12 14, .edge 2 18 19, .edge 4 32 41, .edge 4 33 34, .edge 3 42 44, .edge 6 47 56, .edge 4 48 49, .edge 2 55 56, .singleton 2 12, .singleton 12 18, .singleton 8 26, .singleton 12 33, .singleton 2 41, .singleton 2 42, .singleton 12 48, .singleton 8 55])))
            (.cover 1 [.tri 6 32 38 41, .tri 6 45 46 47, .tri 4 46 49 55, .tri 2 18 19 20, .tri 2 33 34 35, .edge 3 12 14, .edge 2 18 19, .edge 12 18 30, .edge 7 30 33, .edge 2 33 34, .edge 5 33 45, .edge 3 42 44, .edge 2 42 45, .edge 6 45 46, .edge 3 46 55, .edge 3 55 56, .singleton 2 12, .singleton 8 26, .singleton 8 36, .singleton 2 41, .singleton 16 48, .singleton 5 56]))
          (.branch 37
            (.cover 1 [.tri 3 42 43 44, .tri 2 18 19 20, .tri 2 32 35 41, .edge 3 12 14, .edge 2 12 21, .edge 2 18 19, .edge 12 18 30, .edge 6 21 23, .edge 8 25 26, .edge 4 30 32, .edge 3 30 33, .edge 4 33 34, .edge 9 33 45, .edge 2 42 43, .edge 6 45 47, .edge 4 45 48, .edge 4 48 49, .edge 8 55 56, .singleton 2 25, .singleton 6 41, .singleton 12 43, .singleton 8 48, .singleton 2 55])
            (.cover 1 [.tri 6 30 31 32, .tri 6 45 46 47, .tri 4 46 49 55, .tri 3 12 13 14, .tri 3 42 43 44, .tri 2 18 19 20, .tri 2 33 34 35, .edge 2 12 13, .edge 9 13 46, .edge 2 18 19, .edge 12 18 30, .edge 6 21 23, .edge 8 25 26, .edge 1 30 31, .edge 2 31 34, .edge 10 31 43, .edge 13 33 45, .edge 6 36 38, .edge 2 42 43, .edge 6 55 56, .singleton 3 13, .singleton 2 21, .singleton 2 25, .singleton 1 33, .singleton 2 36, .singleton 8 41, .singleton 2 43, .singleton 16 48, .singleton 2 56])))))
    (.branch 54
      (.cover 1 [.tri 17 13 37 46, .tri 11 28 31 37, .tri 8 24 25 26, .tri 6 32 38 41, .tri 3 42 43 44, .tri 2 33 34 35, .edge 3 12 14, .edge 2 12 21, .edge 2 19 20, .edge 2 19 25, .edge 6 21 23, .edge 14 24 33, .edge 5 27 28, .edge 1 28 31, .edge 2 31 34, .edge 5 31 43, .edge 2 42 43, .edge 2 43 46, .edge 6 47 53, .singleton 8 24, .singleton 8 36, .singleton 2 41, .singleton 5 43, .singleton 4 49])
      (.branch 24
        (.branch 22
          (.cover 1 [.tri 6 32 38 41, .tri 6 47 53 56, .tri 5 27 30 36, .tri 4 46 49 55, .edge 3 12 14, .edge 2 19 20, .edge 3 30 36, .edge 2 34 35, .edge 3 42 44, .edge 6 46 55, .singleton 2 12, .singleton 2 19, .singleton 17 28, .singleton 11 30, .singleton 2 34, .singleton 2 41, .singleton 2 42, .singleton 9 46, .singleton 16 48, .singleton 2 56])
          (.cover 1 [.tri 6 30 31 32, .tri 6 47 53 56, .tri 5 27 30 36, .tri 4 46 49 55, .tri 3 12 13 14, .tri 3 42 43 44, .edge 2 12 13, .edge 12 13 46, .edge 2 19 20, .edge 13 28 31, .edge 3 30 36, .edge 2 34 35, .edge 6 38 41, .edge 2 42 43, .edge 3 43 46, .edge 2 55 56, .singleton 2 19, .singleton 6 23, .singleton 4 28, .singleton 5 30, .singleton 2 34, .singleton 2 41, .singleton 9 43, .singleton 16 48, .singleton 4 55]))
        (.cover 1 [.tri 17 13 37 46, .tri 17 22 31 43, .tri 2 28 31 37, .tri 6 21 22 23, .tri 6 32 38 41, .tri 2 45 46 47, .tri 4 47 53 56, .tri 5 27 30 36, .tri 2 18 19 20, .tri 2 33 34 35, .edge 3 12 14, .edge 2 12 21, .edge 2 18 19, .edge 12 18 30, .edge 5 22 25, .edge 5 25 26, .edge 9 28 37, .edge 2 30 33, .edge 2 33 34, .edge 10 33 45, .edge 3 42 44, .edge 2 42 45, .edge 5 45 48, .edge 4 48 49, .edge 2 53 56, .edge 2 55 56, .singleton 3 26, .singleton 6 28, .singleton 3 36, .singleton 2 41, .singleton 7 48, .singleton 8 55])))

def fu57FullDualSub_2 : IndepBoundTree :=
  .branch 11
    (.branch 24
      (.branch 54
        (.branch 31
          (.cover 1 [.tri 3 12 13 14, .tri 3 44 47 53, .edge 2 12 13, .edge 12 13 16, .edge 3 27 29, .edge 2 27 36, .edge 6 36 38, .edge 3 46 47, .singleton 7 16, .singleton 2 20, .singleton 6 23, .singleton 2 35, .singleton 5 42, .singleton 16 46, .singleton 2 50, .singleton 3 53])
          (.cover 1 [.tri 3 12 13 14, .tri 3 27 28 29, .tri 3 42 43 44, .edge 2 12 13, .edge 12 13 16, .edge 7 16 28, .edge 2 27 28, .edge 2 32 35, .edge 4 32 38, .edge 2 36 38, .edge 2 42 43, .edge 12 43 46, .edge 6 46 47, .singleton 2 20, .singleton 6 23, .singleton 5 28, .singleton 4 34, .singleton 6 36, .singleton 1 46, .singleton 2 50, .singleton 6 53]))
        (.cover 1 [.tri 17 13 16 22, .tri 11 22 31 43, .tri 6 30 31 32, .tri 5 27 30 36, .tri 3 42 43 44, .edge 3 12 14, .edge 2 16 28, .edge 3 28 29, .edge 2 28 31, .edge 3 30 36, .edge 2 34 35, .edge 2 42 43, .edge 1 43 46, .edge 6 46 47, .edge 10 46 55, .singleton 2 12, .singleton 2 20, .singleton 6 23, .singleton 10 28, .singleton 5 30, .singleton 2 34, .singleton 6 38, .singleton 2 46, .singleton 2 50, .singleton 6 53]))
      (.branch 54
        (.branch 37
          (.cover 1 [.tri 5 12 15 21, .tri 3 42 43 44, .tri 2 33 34 35, .edge 3 14 23, .edge 14 15 16, .edge 5 16 25, .edge 2 20 26, .edge 3 21 23, .edge 5 25 26, .edge 3 27 29, .edge 2 33 34, .edge 2 42 43, .edge 2 47 50, .edge 4 47 53, .singleton 1 26, .singleton 2 27, .singleton 6 32, .singleton 12 33, .singleton 12 43, .singleton 2 53])
          (.branch 16
            (.cover 1 [.tri 3 29 32 38, .tri 3 42 43 44, .tri 2 33 34 35, .edge 3 12 14, .edge 2 12 21, .edge 2 20 26, .edge 6 21 23, .edge 5 27 36, .edge 3 31 32, .edge 2 31 34, .edge 14 31 43, .edge 3 36 38, .edge 6 46 47, .singleton 6 26, .singleton 14 33, .singleton 2 42, .singleton 13 46, .singleton 2 50, .singleton 6 53])
            (.branch 31
              (.cover 1 [.tri 5 12 15 21, .tri 3 44 47 53, .edge 3 13 14, .edge 14 13 46, .edge 3 15 21, .edge 2 20 26, .edge 6 23 26, .edge 3 27 29, .edge 2 27 36, .edge 2 33 35, .edge 6 36 38, .edge 3 46 47, .singleton 11 15, .singleton 10 25, .singleton 14 33, .singleton 5 42, .singleton 2 46, .singleton 2 50, .singleton 3 53])
              (.cover 1 [.tri 5 12 15 21, .tri 3 27 28 29, .tri 3 42 43 44, .tri 2 33 34 35, .edge 3 13 14, .edge 14 13 46, .edge 3 15 21, .edge 2 20 26, .edge 6 23 26, .edge 2 27 28, .edge 6 32 38, .edge 2 33 34, .edge 2 42 43, .edge 5 43 46, .edge 2 47 50, .edge 4 47 53, .singleton 11 15, .singleton 10 25, .singleton 12 28, .singleton 12 33, .singleton 8 36, .singleton 7 43, .singleton 2 53]))))
        (.branch 22
          (.cover 1 [.tri 6 36 37 38, .tri 6 45 46 47, .tri 2 27 30 36, .tri 3 27 28 29, .tri 2 33 34 35, .edge 3 12 14, .edge 2 12 15, .edge 2 20 26, .edge 14 28 37, .edge 6 30 32, .edge 11 30 33, .edge 2 33 34, .edge 1 33 45, .edge 8 37 46, .edge 3 42 44, .edge 2 42 45, .edge 5 45 46, .singleton 17 15, .singleton 6 26, .singleton 5 45, .singleton 2 50, .singleton 6 53, .singleton 10 55])
          (.cover 1 [.tri 17 13 37 46, .tri 11 28 31 37, .tri 6 30 31 32, .tri 2 45 46 47, .tri 5 12 15 21, .tri 5 27 30 36, .tri 3 42 43 44, .tri 2 33 34 35, .edge 3 14 23, .edge 14 15 16, .edge 5 16 25, .edge 2 20 26, .edge 3 21 23, .edge 5 25 26, .edge 3 28 29, .edge 2 28 31, .edge 8 30 33, .edge 2 33 34, .edge 4 33 45, .edge 3 36 38, .edge 2 42 43, .edge 4 45 47, .singleton 1 26, .singleton 1 28, .singleton 3 38, .singleton 12 43, .singleton 9 45, .singleton 2 50, .singleton 6 53, .singleton 10 55]))))
    (.branch 8
      (.branch 24
        (.cover 1 [.tri 17 13 16 22, .tri 11 22 31 43, .tri 8 54 55 56, .tri 6 30 31 32, .tri 3 42 43 44, .edge 3 12 14, .edge 2 16 19, .edge 2 19 20, .edge 3 29 38, .edge 2 30 31, .edge 8 30 36, .edge 3 30 54, .edge 2 34 35, .edge 2 42 43, .edge 1 43 46, .edge 6 46 47, .edge 2 46 55, .singleton 2 12, .singleton 6 23, .singleton 2 34, .singleton 3 38, .singleton 10 46, .singleton 2 50, .singleton 19 54])
        (.branch 54
          (.cover 1 [.tri 17 13 37 46, .tri 6 36 37 38, .tri 5 12 15 21, .tri 4 16 19 25, .tri 3 42 43 44, .tri 2 33 34 35, .edge 3 14 23, .edge 14 15 16, .edge 1 16 25, .edge 2 20 26, .edge 3 21 23, .edge 5 25 26, .edge 3 29 32, .edge 3 31 32, .edge 2 31 34, .edge 5 31 37, .edge 9 31 43, .edge 2 42 43, .edge 2 43 46, .edge 2 47 50, .singleton 1 26, .singleton 14 33, .singleton 2 36, .singleton 1 43, .singleton 4 47])
          (.cover 1 [.tri 17 13 16 22, .tri 11 22 31 43, .tri 6 30 31 32, .tri 6 36 37 38, .tri 6 45 46 47, .tri 5 12 15 21, .tri 2 16 19 25, .tri 3 42 43 44, .tri 2 18 19 20, .tri 2 33 34 35, .edge 3 14 23, .edge 14 15 18, .edge 3 21 23, .edge 8 25 26, .edge 2 30 31, .edge 11 30 33, .edge 2 33 34, .edge 1 33 45, .edge 2 36 37, .edge 13 37 46, .edge 2 42 43, .edge 2 50 56, .edge 6 55 56, .singleton 3 29, .singleton 7 37, .singleton 1 43, .singleton 12 45, .singleton 4 55])))
      (.cover 2 [.tri 17 13 16 22, .tri 8 13 37 46, .tri 17 22 31 43, .tri 10 28 31 37, .tri 16 15 18 24, .tri 8 18 30 54, .tri 16 24 33 45, .tri 10 16 22 25, .tri 8 15 21 24, .tri 5 24 25 26, .tri 8 54 55 56, .tri 4 21 22 23, .tri 5 30 31 32, .tri 6 36 37 38, .tri 6 45 46 47, .tri 3 47 53 56, .tri 2 12 15 21, .tri 5 27 30 36, .tri 2 16 19 25, .tri 3 12 13 14, .tri 2 27 28 29, .tri 2 29 32 38, .tri 3 42 43 44, .tri 1 44 47 53, .tri 2 18 19 20, .tri 2 33 34 35, .tri 1 47 50 56, .tri 6 13 16 22, .tri 2 22 31 43, .tri 4 28 31 37, .tri 6 15 18 24, .tri 9 24 33 45, .tri 4 54 55 56, .tri 4 36 37 38, .tri 1 45 46 47, .tri 2 12 15 21, .tri 1 27 30 36, .tri 3 16 19 25, .tri 2 27 28 29, .tri 2 42 43 44, .tri 2 33 34 35, .edge 3 12 14, .edge 1 19 20, .edge 1 20 26, .edge 8 23 26, .edge 16 28 37, .edge 5 30 32, .edge 3 30 33, .edge 11 30 54, .edge 8 37 46, .edge 5 42 43, .edge 5 43 46, .edge 6 45 46, .edge 4 46 55, .edge 4 54 55, .singleton 4 15, .singleton 2 26, .singleton 4 34, .singleton 3 50, .singleton 8 53, .singleton 25 54]))

def fu57FullDualSub_3 : IndepBoundTree :=
  .branch 24
    (.branch 54
      (.cover 1 [.tri 3 27 28 29, .tri 3 42 43 44, .tri 2 32 35 41, .edge 3 14 23, .edge 14 16 28, .edge 2 27 36, .edge 4 31 32, .edge 4 31 34, .edge 11 31 43, .edge 2 42 43, .edge 1 43 46, .edge 6 46 47, .edge 4 46 49, .singleton 5 16, .singleton 2 20, .singleton 3 23, .singleton 6 36, .singleton 6 41, .singleton 8 46, .singleton 2 50, .singleton 6 53])
      (.branch 22
        (.cover 1 [.tri 5 27 30 36, .tri 4 46 49 55, .tri 3 44 47 53, .tri 2 32 35 41, .edge 3 28 29, .edge 4 30 32, .edge 3 30 36, .edge 3 46 47, .edge 6 46 55, .edge 2 48 50, .singleton 3 14, .singleton 2 20, .singleton 14 28, .singleton 7 30, .singleton 4 34, .singleton 6 41, .singleton 5 42, .singleton 6 46, .singleton 14 48, .singleton 3 53])
        (.cover 1 [.tri 6 30 31 32, .tri 5 27 30 36, .tri 4 46 49 55, .tri 3 42 43 44, .edge 3 14 23, .edge 17 16 28, .edge 8 30 31, .edge 4 31 34, .edge 1 31 43, .edge 2 35 41, .edge 2 42 43, .edge 11 43 46, .edge 4 46 47, .edge 2 47 50, .singleton 2 16, .singleton 2 20, .singleton 3 23, .singleton 3 29, .singleton 3 36, .singleton 6 41, .singleton 16 48, .singleton 6 53, .singleton 6 55])))
    (.branch 54
      (.branch 37
        (.branch 16
          (.cover 1 [.tri 3 42 43 44, .tri 2 32 35 41, .edge 3 14 23, .edge 2 20 26, .edge 3 21 23, .edge 3 27 29, .edge 4 32 41, .edge 4 33 34, .edge 2 42 43, .edge 2 47 50, .edge 4 47 53, .singleton 5 21, .singleton 6 26, .singleton 2 27, .singleton 12 33, .singleton 2 41, .singleton 12 43, .singleton 4 49, .singleton 2 53])
          (.cover 1 [.tri 3 42 43 44, .tri 2 32 35 41, .edge 3 14 23, .edge 8 15 21, .edge 2 20 26, .edge 3 23 26, .edge 3 25 26, .edge 3 27 29, .edge 4 32 41, .edge 4 33 34, .edge 2 42 43, .edge 2 47 50, .edge 4 47 53, .singleton 11 15, .singleton 7 25, .singleton 2 27, .singleton 12 33, .singleton 2 41, .singleton 12 43, .singleton 4 49, .singleton 2 53]))
        (.branch 31
          (.branch 16
            (.cover 1 [.tri 3 44 47 53, .edge 3 14 23, .edge 2 20 26, .edge 3 21 23, .edge 3 27 29, .edge 2 27 36, .edge 2 33 35, .edge 3 46 47, .edge 4 46 49, .singleton 5 21, .singleton 6 26, .singleton 14 33, .singleton 6 36, .singleton 8 41, .singleton 5 42, .singleton 12 46, .singleton 2 50, .singleton 3 53])
            (.cover 1 [.tri 3 44 47 53, .edge 3 14 23, .edge 8 15 21, .edge 2 20 26, .edge 3 23 26, .edge 3 25 26, .edge 3 27 29, .edge 2 27 36, .edge 2 33 35, .edge 3 46 47, .edge 4 46 49, .singleton 11 15, .singleton 7 25, .singleton 14 33, .singleton 6 36, .singleton 8 41, .singleton 5 42, .singleton 12 46, .singleton 2 50, .singleton 3 53]))
          (.cover 1 [.tri 3 27 28 29, .tri 3 42 43 44, .tri 2 32 35 41, .edge 3 14 23, .edge 19 15 16, .edge 2 20 26, .edge 3 21 23, .edge 6 25 26, .edge 2 27 28, .edge 4 32 41, .edge 4 33 34, .edge 2 42 43, .edge 12 43 46, .edge 6 46 47, .edge 1 46 49, .edge 2 49 50, .singleton 5 21, .singleton 4 25, .singleton 12 28, .singleton 12 33, .singleton 8 36, .singleton 2 41, .singleton 1 49, .singleton 6 53])))
      (.branch 22
        (.branch 37
          (.cover 1 [.tri 3 44 47 53, .tri 2 32 35 41, .tri 2 48 49 50, .edge 14 15 48, .edge 2 20 26, .edge 3 27 29, .edge 2 27 30, .edge 4 30 32, .edge 13 30 33, .edge 3 33 34, .edge 5 42 45, .edge 3 45 47, .edge 2 49 55, .singleton 3 14, .singleton 5 15, .singleton 6 26, .singleton 1 34, .singleton 6 41, .singleton 11 45, .singleton 3 53, .singleton 8 55])
          (.cover 1 [.tri 6 45 46 47, .tri 5 27 30 36, .tri 4 46 49 55, .tri 2 32 35 41, .edge 16 15 48, .edge 2 20 26, .edge 3 28 29, .edge 4 30 32, .edge 10 30 33, .edge 4 33 34, .edge 2 33 45, .edge 3 42 44, .edge 2 42 45, .edge 9 45 46, .singleton 3 14, .singleton 3 15, .singleton 6 26, .singleton 14 28, .singleton 3 36, .singleton 6 41, .singleton 2 50, .singleton 6 53, .singleton 6 55]))
        (.branch 37
          (.branch 45
            (.branch 16
              (.cover 1 [.tri 2 32 35 41, .edge 3 14 23, .edge 2 20 26, .edge 3 21 23, .edge 3 27 29, .edge 2 27 30, .edge 4 30 32, .edge 3 43 44, .edge 2 49 50, .edge 2 49 55, .singleton 5 21, .singleton 6 26, .singleton 13 30, .singleton 4 34, .singleton 6 41, .singleton 14 43, .singleton 6 53, .singleton 8 55])
              (.cover 1 [.tri 2 32 35 41, .edge 3 14 23, .edge 8 15 21, .edge 2 20 26, .edge 3 23 26, .edge 3 25 26, .edge 3 27 29, .edge 2 27 30, .edge 4 30 32, .edge 3 43 44, .edge 2 49 50, .edge 2 49 55, .singleton 11 15, .singleton 7 25, .singleton 13 30, .singleton 4 34, .singleton 6 41, .singleton 14 43, .singleton 6 53, .singleton 8 55]))
            (.cover 1 [.tri 3 42 43 44, .tri 2 32 35 41, .tri 2 48 49 50, .edge 3 14 23, .edge 19 15 16, .edge 2 20 26, .edge 3 21 23, .edge 6 25 26, .edge 3 27 29, .edge 2 27 30, .edge 4 30 32, .edge 13 30 33, .edge 3 33 34, .edge 2 42 43, .edge 6 47 53, .edge 2 48 49, .singleton 5 21, .singleton 4 25, .singleton 1 34, .singleton 6 41, .singleton 12 43, .singleton 12 48, .singleton 10 55]))
          (.cover 1 [.tri 6 30 31 32, .tri 6 45 46 47, .tri 5 27 30 36, .tri 4 46 49 55, .tri 3 42 43 44, .tri 2 33 34 35, .edge 3 14 23, .edge 19 15 16, .edge 2 20 26, .edge 3 21 23, .edge 6 25 26, .edge 3 28 29, .edge 13 28 31, .edge 8 30 33, .edge 2 33 34, .edge 4 33 45, .edge 2 42 43, .edge 9 43 46, .edge 9 45 48, .edge 2 48 50, .singleton 5 21, .singleton 4 25, .singleton 1 28, .singleton 3 36, .singleton 8 41, .singleton 3 43, .singleton 5 48, .singleton 6 53, .singleton 6 55]))))

def fu57FullDualSub_4 : IndepBoundTree :=
  .branch 24
    (.cover 2 [.tri 17 13 16 22, .tri 17 22 31 43, .tri 6 30 31 32, .tri 3 32 38 41, .tri 5 27 30 36, .tri 4 46 49 55, .tri 3 12 13 14, .tri 2 27 28 29, .tri 1 29 32 38, .tri 3 42 43 44, .tri 1 44 47 53, .tri 1 32 35 41, .tri 2 48 49 50, .tri 14 13 16 22, .tri 8 22 31 43, .tri 1 30 31 32, .tri 3 27 30 36, .tri 2 46 49 55, .tri 2 42 43 44, .edge 3 12 14, .edge 7 16 28, .edge 3 28 29, .edge 6 28 31, .edge 8 30 36, .edge 15 30 54, .edge 3 34 35, .edge 8 38 41, .edge 4 42 43, .edge 11 46 47, .edge 14 46 55, .edge 2 48 50, .edge 28 48 54, .singleton 4 12, .singleton 4 20, .singleton 12 23, .singleton 16 28, .singleton 5 34, .singleton 4 41, .singleton 1 42, .singleton 7 46, .singleton 11 53, .singleton 17 54])
    (.cover 2 [.tri 17 13 16 22, .tri 8 13 37 46, .tri 17 22 31 43, .tri 10 28 31 37, .tri 16 45 48 54, .tri 10 16 22 25, .tri 6 21 22 23, .tri 5 30 31 32, .tri 3 32 38 41, .tri 4 36 37 38, .tri 6 45 46 47, .tri 5 12 15 21, .tri 5 27 30 36, .tri 4 46 49 55, .tri 2 12 13 14, .tri 2 27 28 29, .tri 2 29 32 38, .tri 3 42 43 44, .tri 1 44 47 53, .tri 1 32 35 41, .tri 1 33 34 35, .tri 2 48 49 50, .tri 6 13 16 22, .tri 1 13 37 46, .tri 6 28 31 37, .tri 14 45 48 54, .tri 1 32 38 41, .tri 2 36 37 38, .tri 2 45 46 47, .tri 3 12 15 21, .tri 3 27 30 36, .tri 2 46 49 55, .tri 2 42 43 44, .tri 2 33 34 35, .edge 4 14 23, .edge 5 15 16, .edge 2 15 21, .edge 4 20 26, .edge 2 23 26, .edge 10 25 26, .edge 2 28 29, .edge 14 28 37, .edge 25 30 33, .edge 4 33 34, .edge 2 36 37, .edge 9 37 46, .edge 5 42 43, .edge 6 43 46, .edge 2 47 50, .edge 1 47 53, .edge 14 54 55, .singleton 23 15, .singleton 1 34, .singleton 11 41, .singleton 1 43, .singleton 10 53, .singleton 16 54])

def fu57FullDualSub_5 : IndepBoundTree :=
  .branch 8
    (.branch 9
      (.branch 24
        (.cover 1 [.tri 17 22 31 43, .tri 8 54 55 56, .tri 2 30 31 32, .tri 2 46 49 55, .tri 2 32 35 41, .tri 2 48 49 50, .edge 3 14 23, .edge 4 16 19, .edge 11 16 22, .edge 2 29 32, .edge 8 30 36, .edge 9 30 54, .edge 3 42 44, .edge 6 46 47, .edge 13 48 54, .singleton 4 16, .singleton 2 20, .singleton 3 23, .singleton 1 29, .singleton 4 34, .singleton 6 41, .singleton 2 42, .singleton 11 46, .singleton 1 48])
        (.branch 54
          (.cover 1 [.tri 4 16 19 25, .tri 3 42 43 44, .tri 2 32 35 41, .edge 3 14 23, .edge 15 15 16, .edge 4 15 21, .edge 2 20 26, .edge 3 21 23, .edge 6 25 26, .edge 3 29 32, .edge 1 31 32, .edge 4 31 34, .edge 14 31 37, .edge 8 36 37, .edge 6 37 46, .edge 2 42 43, .edge 12 43 46, .edge 1 46 47, .edge 2 47 50, .singleton 1 21, .singleton 16 33, .singleton 6 41, .singleton 3 47, .singleton 4 49])
          (.branch 22
            (.cover 1 [.tri 6 45 46 47, .tri 4 46 49 55, .tri 2 18 19 20, .tri 2 32 35 41, .edge 14 15 18, .edge 5 15 48, .edge 3 29 32, .edge 1 30 32, .edge 16 30 33, .edge 2 30 36, .edge 6 36 37, .edge 9 37 46, .edge 3 42 44, .edge 2 42 45, .edge 11 45 48, .edge 2 50 56, .edge 6 55 56, .singleton 3 14, .singleton 2 19, .singleton 8 26, .singleton 4 34, .singleton 13 37, .singleton 6 41])
            (.branch 37
              (.branch 15
                (.cover 1 [.tri 3 42 43 44, .tri 2 32 35 41, .tri 2 47 50 56, .edge 3 14 23, .edge 2 19 20, .edge 2 19 25, .edge 3 23 26, .edge 5 25 26, .edge 3 29 32, .edge 1 30 32, .edge 16 30 33, .edge 2 42 43, .edge 4 45 47, .edge 4 49 55, .edge 6 55 56, .singleton 3 25, .singleton 2 30, .singleton 4 34, .singleton 6 41, .singleton 12 43, .singleton 15 45])
                (.branch 45
                  (.cover 1 [.tri 4 16 19 25, .tri 2 32 35 41, .edge 3 14 23, .edge 6 16 25, .edge 2 18 20, .edge 14 18 30, .edge 3 21 23, .edge 3 29 32, .edge 1 30 32, .edge 3 43 44, .edge 2 49 50, .edge 2 49 55, .edge 8 55 56, .singleton 9 16, .singleton 5 21, .singleton 8 26, .singleton 4 30, .singleton 4 34, .singleton 6 41, .singleton 14 43])
                  (.branch 30
                    (.cover 1 [.tri 4 16 19 25, .tri 3 42 43 44, .tri 2 47 50 56, .edge 3 14 23, .edge 6 16 25, .edge 2 20 26, .edge 3 21 23, .edge 2 34 35, .edge 2 42 43, .edge 4 47 56, .edge 4 48 49, .edge 2 55 56, .singleton 9 16, .singleton 5 21, .singleton 6 26, .singleton 3 29, .singleton 2 34, .singleton 8 41, .singleton 12 43, .singleton 12 48, .singleton 8 55])
                    (.cover 1 [.tri 4 16 19 25, .tri 3 42 43 44, .tri 2 32 35 41, .tri 2 47 50 56, .edge 3 14 23, .edge 6 16 25, .edge 2 18 20, .edge 3 21 23, .edge 3 29 32, .edge 1 32 41, .edge 4 33 34, .edge 2 42 43, .edge 4 47 56, .edge 4 48 49, .edge 2 55 56, .singleton 9 16, .singleton 14 18, .singleton 5 21, .singleton 8 26, .singleton 12 33, .singleton 5 41, .singleton 12 43, .singleton 12 48, .singleton 8 55]))))
              (.cover 1 [.tri 6 30 31 32, .tri 6 45 46 47, .tri 4 16 19 25, .tri 4 46 49 55, .tri 3 42 43 44, .tri 2 33 34 35, .edge 3 14 23, .edge 15 15 16, .edge 4 15 18, .edge 2 18 20, .edge 10 18 30, .edge 3 21 23, .edge 6 25 26, .edge 3 30 31, .edge 2 31 34, .edge 8 31 43, .edge 13 33 45, .edge 2 42 43, .edge 4 43 46, .edge 5 46 55, .edge 2 48 50, .edge 1 55 56, .singleton 5 21, .singleton 2 26, .singleton 3 29, .singleton 1 33, .singleton 8 36, .singleton 8 41, .singleton 14 48, .singleton 7 56])))))
      (.branch 24
        (.cover 1 [.tri 17 13 16 22, .tri 11 22 31 43, .tri 8 54 55 56, .tri 6 30 31 32, .tri 2 46 49 55, .tri 3 42 43 44, .tri 2 48 49 50, .edge 3 12 14, .edge 2 16 19, .edge 2 19 20, .edge 3 29 38, .edge 2 30 31, .edge 8 30 36, .edge 3 30 54, .edge 2 34 35, .edge 3 38 41, .edge 2 42 43, .edge 1 43 46, .edge 6 46 47, .edge 14 48 54, .singleton 2 12, .singleton 6 23, .singleton 2 34, .singleton 5 41, .singleton 10 46, .singleton 5 54])
        (.cover 2 [.tri 17 13 16 22, .tri 8 13 37 46, .tri 17 22 31 43, .tri 16 18 30 54, .tri 16 45 48 54, .tri 10 16 22 25, .tri 8 54 55 56, .tri 6 21 22 23, .tri 6 30 31 32, .tri 3 32 38 41, .tri 4 36 37 38, .tri 6 45 46 47, .tri 5 12 15 21, .tri 4 16 19 25, .tri 4 46 49 55, .tri 2 12 13 14, .tri 1 29 32 38, .tri 3 42 43 44, .tri 2 18 19 20, .tri 1 32 35 41, .tri 1 33 34 35, .tri 2 47 50 56, .tri 1 48 49 50, .tri 6 13 16 22, .tri 1 13 37 46, .tri 14 18 30 54, .tri 6 45 48 54, .tri 1 30 31 32, .tri 4 36 37 38, .tri 4 45 46 47, .tri 3 12 15 21, .tri 1 16 19 25, .tri 3 46 49 55, .tri 3 42 43 44, .tri 2 33 34 35, .edge 4 14 23, .edge 2 15 21, .edge 9 15 48, .edge 1 19 20, .edge 1 20 26, .edge 2 23 26, .edge 5 25 26, .edge 1 30 31, .edge 5 31 34, .edge 8 31 37, .edge 6 33 45, .edge 8 36 37, .edge 12 37 46, .edge 4 42 43, .edge 1 50 56, .edge 5 55 56, .singleton 19 15, .singleton 8 26, .singleton 5 29, .singleton 23 33, .singleton 11 37, .singleton 12 41, .singleton 7 43])))
    (.branch 9
      (.branch 24
        (.cover 1 [.tri 17 22 31 43, .tri 8 54 55 56, .tri 2 30 31 32, .tri 5 27 30 36, .tri 2 46 49 55, .tri 3 44 47 53, .tri 2 32 35 41, .tri 2 48 49 50, .edge 3 14 23, .edge 4 16 19, .edge 11 16 22, .edge 4 16 28, .edge 3 28 29, .edge 2 30 32, .edge 3 30 36, .edge 7 30 54, .edge 3 46 47, .edge 14 48 54, .singleton 2 20, .singleton 3 23, .singleton 10 28, .singleton 4 34, .singleton 6 41, .singleton 5 42, .singleton 14 46, .singleton 3 53, .singleton 1 54])
        (.cover 2 [.tri 17 22 31 43, .tri 10 28 31 37, .tri 16 18 30 54, .tri 16 45 48 54, .tri 10 16 22 25, .tri 8 54 55 56, .tri 6 21 22 23, .tri 5 30 31 32, .tri 6 45 46 47, .tri 3 47 53 56, .tri 5 27 30 36, .tri 4 16 19 25, .tri 4 46 49 55, .tri 2 27 28 29, .tri 3 42 43 44, .tri 1 44 47 53, .tri 2 18 19 20, .tri 2 32 35 41, .tri 1 33 34 35, .tri 1 47 50 56, .tri 1 48 49 50, .tri 6 22 31 43, .tri 12 18 30 54, .tri 8 45 48 54, .tri 6 16 22 25, .tri 6 21 22 23, .tri 1 45 46 47, .tri 3 46 49 55, .tri 3 27 28 29, .tri 2 42 43 44, .tri 2 18 19 20, .tri 1 32 35 41, .edge 18 15 16, .edge 4 15 21, .edge 7 15 48, .edge 5 22 43, .edge 1 28 29, .edge 18 28 37, .edge 4 32 41, .edge 7 33 34, .edge 7 33 45, .edge 11 36 37, .edge 17 37 46, .edge 1 42 43, .edge 5 46 55, .edge 2 50 56, .edge 2 53 56, .singleton 6 14, .singleton 9 15, .singleton 16 26, .singleton 17 33, .singleton 9 41, .singleton 4 42, .singleton 2 46, .singleton 6 53]))
      (.cover 1 [.tri 17 13 16 22, .tri 11 22 31 43, .tri 8 28 31 37, .tri 16 15 18 24, .tri 14 24 33 45, .tri 5 45 48 54, .tri 8 54 55 56, .tri 6 32 38 41, .tri 3 12 15 21, .tri 5 27 30 36, .tri 2 16 19 25, .tri 2 46 49 55, .tri 3 42 43 44, .tri 2 33 34 35, .tri 2 48 49 50, .edge 2 12 14, .edge 1 14 23, .edge 2 19 20, .edge 5 21 23, .edge 8 25 26, .edge 3 28 29, .edge 6 28 37, .edge 3 30 36, .edge 11 30 54, .edge 14 37 46, .edge 2 42 43, .edge 1 43 46, .edge 2 46 47, .edge 4 47 53, .edge 6 48 54, .singleton 2 34, .singleton 2 41, .singleton 3 48, .singleton 2 53]))

def fu57FullDualSub_6 : IndepBoundTree :=
  .branch 0
    (.branch 39
      (.branch 24
        (.branch 16
          (.cover 1 [.edge 3 12 14, .edge 3 27 29, .edge 2 34 35, .edge 6 46 47, .edge 4 46 49, .edge 6 51 53, .singleton 2 12, .singleton 2 27, .singleton 2 34, .singleton 6 38, .singleton 9 46, .singleton 2 50, .singleton 2 51])
          (.cover 1 [.tri 3 12 13 14, .tri 3 27 28 29, .edge 2 12 13, .edge 12 13 46, .edge 2 27 28, .edge 2 34 35, .edge 6 46 47, .edge 1 46 49, .edge 2 49 50, .edge 6 51 53, .singleton 6 17, .singleton 12 28, .singleton 2 34, .singleton 6 38, .singleton 1 49, .singleton 2 51]))
        (.branch 37
          (.cover 1 [.edge 3 12 14, .edge 6 16 17, .edge 10 16 25, .edge 3 27 29, .edge 2 34 35, .edge 6 45 47, .edge 8 45 51, .edge 2 49 50, .singleton 2 12, .singleton 3 16, .singleton 8 26, .singleton 2 27, .singleton 2 34, .singleton 5 45, .singleton 2 49, .singleton 6 53])
          (.cover 1 [.tri 6 45 46 47, .tri 3 12 13 14, .tri 3 27 28 29, .edge 2 12 13, .edge 12 13 16, .edge 6 16 17, .edge 1 16 25, .edge 8 25 26, .edge 2 27 28, .edge 2 34 35, .edge 13 45 46, .edge 2 49 50, .edge 6 51 53, .singleton 1 25, .singleton 12 28, .singleton 2 34, .singleton 6 38, .singleton 2 49, .singleton 2 51])))
      (.branch 24
        (.cover 1 [.tri 17 16 28 52, .tri 6 51 52 53, .tri 3 12 13 14, .tri 2 48 49 50, .edge 2 12 13, .edge 2 13 16, .edge 10 13 46, .edge 3 27 29, .edge 2 27 36, .edge 2 34 35, .edge 2 34 40, .edge 6 36 38, .edge 8 40 41, .edge 6 46 47, .edge 2 46 49, .edge 1 46 52, .edge 2 51 52, .singleton 6 17, .singleton 14 48, .singleton 2 52])
        (.cover 1 [.tri 17 13 37 46, .tri 17 16 28 52, .tri 2 15 16 17, .tri 6 36 37 38, .tri 2 45 46 47, .tri 6 51 52 53, .tri 2 33 34 35, .tri 2 48 49 50, .edge 3 12 14, .edge 2 12 15, .edge 4 15 17, .edge 11 15 48, .edge 8 25 26, .edge 3 27 29, .edge 2 27 36, .edge 2 33 34, .edge 12 33 45, .edge 5 37 40, .edge 5 40 41, .edge 4 45 47, .edge 1 45 48, .edge 2 48 49, .edge 2 51 52, .singleton 2 25, .singleton 3 41, .singleton 3 52])))
    (.branch 39
      (.branch 24
        (.branch 46
          (.cover 1 [.tri 3 14 17 23, .tri 3 27 28 29, .edge 3 16 17, .edge 14 16 28, .edge 2 34 35, .edge 5 42 51, .edge 3 51 53, .singleton 5 12, .singleton 2 16, .singleton 3 23, .singleton 2 27, .singleton 2 34, .singleton 6 38, .singleton 2 50, .singleton 3 53])
          (.branch 16
            (.cover 1 [.edge 3 12 14, .edge 3 27 29, .edge 2 34 35, .edge 5 42 43, .edge 2 47 50, .edge 4 47 53, .edge 2 51 53, .singleton 2 12, .singleton 6 23, .singleton 2 27, .singleton 2 34, .singleton 6 38, .singleton 12 43, .singleton 4 49, .singleton 6 51])
            (.cover 1 [.tri 3 12 13 14, .tri 3 27 28 29, .edge 2 12 13, .edge 6 17 23, .edge 2 27 28, .edge 2 34 35, .edge 5 42 43, .edge 2 47 50, .edge 4 47 53, .edge 2 51 53, .singleton 12 13, .singleton 12 28, .singleton 2 34, .singleton 6 38, .singleton 12 43, .singleton 4 49, .singleton 6 51])))
        (.cover 1 [.tri 17 13 37 46, .tri 6 17 23 26, .tri 2 45 46 47, .tri 5 42 45 51, .tri 3 27 28 29, .edge 3 12 14, .edge 10 16 25, .edge 9 16 28, .edge 2 27 28, .edge 3 28 37, .edge 2 34 35, .edge 6 37 38, .edge 4 45 47, .edge 3 45 51, .edge 2 49 50, .singleton 2 12, .singleton 2 26, .singleton 2 34, .singleton 2 37, .singleton 17 43, .singleton 5 45, .singleton 2 49, .singleton 6 53]))
      (.branch 24
        (.cover 1 [.tri 17 16 28 52, .tri 11 43 46 52, .tri 3 12 13 14, .tri 2 48 49 50, .edge 2 12 13, .edge 2 13 16, .edge 8 13 46, .edge 6 17 23, .edge 3 27 29, .edge 2 27 36, .edge 2 34 35, .edge 2 34 40, .edge 6 36 38, .edge 8 40 41, .edge 5 42 43, .edge 6 47 53, .edge 2 48 49, .singleton 2 13, .singleton 1 43, .singleton 12 48, .singleton 8 51])
        (.branch 52
          (.cover 1 [.tri 6 17 23 26, .tri 6 36 37 38, .tri 3 12 13 14, .tri 2 33 34 35, .tri 2 48 49 50, .edge 2 12 13, .edge 12 13 37, .edge 14 15 48, .edge 2 25 26, .edge 3 27 29, .edge 2 27 36, .edge 2 33 34, .edge 12 33 45, .edge 10 37 40, .edge 5 42 45, .edge 2 45 47, .singleton 5 15, .singleton 8 25, .singleton 8 41, .singleton 4 47, .singleton 2 49])
          (.branch 37
            (.cover 1 [.tri 6 15 16 17, .tri 5 42 45 51, .tri 2 33 34 35, .tri 2 48 49 50, .edge 3 12 14, .edge 2 12 15, .edge 11 15 16, .edge 2 16 25, .edge 6 23 26, .edge 2 25 26, .edge 3 27 29, .edge 2 33 34, .edge 12 33 45, .edge 2 45 47, .edge 4 47 53, .edge 2 48 49, .edge 2 51 53, .singleton 6 25, .singleton 2 27, .singleton 8 41, .singleton 17 43, .singleton 12 48, .singleton 1 51])
            (.cover 1 [.tri 6 15 16 17, .tri 6 45 46 47, .tri 5 42 45 51, .tri 3 12 13 14, .tri 3 27 28 29, .tri 2 33 34 35, .tri 2 48 49 50, .edge 2 12 13, .edge 12 13 16, .edge 1 15 16, .edge 12 15 48, .edge 6 23 26, .edge 2 25 26, .edge 2 27 28, .edge 2 33 34, .edge 8 33 45, .edge 6 36 38, .edge 8 40 41, .edge 13 43 46, .edge 2 48 49, .edge 3 51 53, .singleton 8 25, .singleton 12 28, .singleton 4 33, .singleton 2 36, .singleton 2 40, .singleton 4 43, .singleton 3 53])))))

def fu57FullDualSub_7 : IndepBoundTree :=
  .branch 0
    (.branch 24
      (.cover 1 [.tri 17 16 28 52, .tri 8 39 40 41, .tri 6 47 53 56, .tri 3 12 13 14, .tri 2 48 49 50, .edge 2 12 13, .edge 2 13 16, .edge 10 13 46, .edge 3 27 29, .edge 2 27 36, .edge 2 34 35, .edge 2 34 40, .edge 6 36 38, .edge 14 39 48, .edge 8 39 52, .edge 2 46 49, .edge 3 46 52, .singleton 6 17, .singleton 4 19, .singleton 4 46, .singleton 8 51, .singleton 2 56])
      (.branch 39
        (.branch 37
          (.cover 1 [.tri 6 47 53 56, .tri 4 16 19 25, .edge 3 12 14, .edge 6 16 17, .edge 6 16 25, .edge 3 27 29, .edge 2 34 35, .edge 8 45 51, .edge 2 49 50, .singleton 2 12, .singleton 3 16, .singleton 16 18, .singleton 8 26, .singleton 2 27, .singleton 2 34, .singleton 11 45, .singleton 2 49, .singleton 2 56])
          (.cover 1 [.tri 6 45 46 47, .tri 4 16 19 25, .tri 3 12 13 14, .tri 3 27 28 29, .edge 2 12 13, .edge 12 13 16, .edge 3 16 17, .edge 3 17 26, .edge 5 25 26, .edge 2 27 28, .edge 2 34 35, .edge 13 45 46, .edge 2 49 50, .edge 6 51 53, .singleton 16 18, .singleton 1 25, .singleton 12 28, .singleton 2 34, .singleton 6 38, .singleton 2 49, .singleton 2 51, .singleton 8 56]))
        (.branch 37
          (.branch 52
            (.branch 15
              (.cover 1 [.tri 2 33 34 35, .tri 2 47 50 56, .edge 4 19 25, .edge 6 25 26, .edge 3 27 29, .edge 2 33 34, .edge 12 33 45, .edge 4 45 47, .singleton 3 14, .singleton 2 26, .singleton 2 27, .singleton 8 41, .singleton 3 45, .singleton 4 49, .singleton 6 56])
              (.branch 45
                (.cover 1 [.edge 3 12 14, .edge 6 17 26, .edge 4 18 19, .edge 2 25 26, .edge 3 27 29, .edge 2 34 35, .edge 2 49 50, .singleton 2 12, .singleton 12 18, .singleton 8 25, .singleton 2 27, .singleton 2 34, .singleton 8 41, .singleton 2 49, .singleton 8 56])
                (.cover 1 [.tri 2 33 34 35, .tri 2 47 50 56, .edge 3 12 14, .edge 6 17 26, .edge 4 18 19, .edge 2 25 26, .edge 3 27 29, .edge 2 33 34, .edge 4 47 56, .edge 4 48 49, .singleton 2 12, .singleton 12 18, .singleton 8 25, .singleton 2 27, .singleton 12 33, .singleton 8 41, .singleton 12 48, .singleton 2 56])))
            (.cover 1 [.tri 6 15 16 17, .tri 6 47 53 56, .tri 4 16 19 25, .tri 2 33 34 35, .tri 2 48 49 50, .edge 3 12 14, .edge 2 12 15, .edge 9 15 16, .edge 2 15 18, .edge 6 25 26, .edge 3 27 29, .edge 2 33 34, .edge 12 33 45, .edge 7 45 48, .edge 2 48 49, .singleton 14 18, .singleton 2 26, .singleton 2 27, .singleton 8 41, .singleton 5 48, .singleton 8 51, .singleton 2 56]))
          (.cover 1 [.tri 17 16 28 52, .tri 2 15 16 17, .tri 6 45 46 47, .tri 6 51 52 53, .tri 3 12 13 14, .tri 2 33 34 35, .tri 2 48 49 50, .edge 2 12 13, .edge 12 13 46, .edge 4 15 17, .edge 13 15 18, .edge 3 18 19, .edge 1 19 25, .edge 8 25 26, .edge 3 27 29, .edge 2 27 36, .edge 2 33 34, .edge 12 33 45, .edge 6 36 38, .edge 8 40 41, .edge 1 45 46, .edge 2 48 49, .edge 2 51 52, .singleton 1 25, .singleton 2 40, .singleton 12 48, .singleton 3 52, .singleton 8 56]))))
    (.branch 24
      (.cover 1 [.tri 17 16 28 52, .tri 11 43 46 52, .tri 8 39 40 41, .tri 6 47 53 56, .tri 3 12 13 14, .tri 2 48 49 50, .edge 2 12 13, .edge 2 13 16, .edge 8 13 46, .edge 6 17 23, .edge 3 27 29, .edge 2 27 36, .edge 2 34 35, .edge 2 34 40, .edge 6 36 38, .edge 14 39 48, .edge 5 42 43, .singleton 2 13, .singleton 4 19, .singleton 8 39, .singleton 1 43, .singleton 2 49, .singleton 8 51, .singleton 2 56])
      (.branch 39
        (.cover 1 [.tri 17 13 37 46, .tri 6 17 23 26, .tri 2 45 46 47, .tri 4 47 53 56, .tri 5 42 45 51, .tri 4 16 19 25, .tri 3 27 28 29, .edge 3 12 14, .edge 6 16 25, .edge 9 16 28, .edge 2 27 28, .edge 3 28 37, .edge 2 34 35, .edge 6 37 38, .edge 3 45 51, .edge 2 49 50, .edge 2 53 56, .singleton 2 12, .singleton 16 18, .singleton 2 26, .singleton 2 34, .singleton 2 37, .singleton 17 43, .singleton 9 45, .singleton 2 49, .singleton 2 56])
        (.cover 1 [.tri 17 13 37 46, .tri 17 16 28 52, .tri 2 43 46 52, .tri 2 15 16 17, .tri 4 17 23 26, .tri 6 36 37 38, .tri 6 47 53 56, .tri 5 42 45 51, .tri 2 33 34 35, .tri 2 48 49 50, .edge 3 12 14, .edge 2 12 15, .edge 15 15 18, .edge 1 18 19, .edge 3 19 25, .edge 2 23 26, .edge 2 25 26, .edge 3 27 29, .edge 2 27 36, .edge 2 33 34, .edge 12 33 45, .edge 5 37 40, .edge 5 40 41, .edge 9 43 52, .edge 2 45 48, .edge 2 48 49, .singleton 5 25, .singleton 3 41, .singleton 6 43, .singleton 10 48, .singleton 3 51, .singleton 2 56])))

def fu57FullDualSub_8 : IndepBoundTree :=
  .branch 39
    (.branch 24
      (.branch 46
        (.cover 1 [.tri 3 14 17 23, .tri 3 27 28 29, .edge 3 16 17, .edge 14 16 28, .edge 3 42 44, .edge 2 42 51, .edge 6 51 53, .singleton 5 12, .singleton 2 16, .singleton 2 20, .singleton 3 23, .singleton 2 27, .singleton 19 31, .singleton 2 35, .singleton 6 38, .singleton 2 50])
        (.cover 1 [.tri 3 12 13 14, .tri 3 27 28 29, .tri 3 42 43 44, .edge 2 12 13, .edge 12 13 16, .edge 6 16 17, .edge 1 16 28, .edge 2 27 28, .edge 11 28 31, .edge 8 31 43, .edge 2 42 43, .edge 2 47 50, .edge 4 47 53, .edge 2 51 53, .singleton 2 20, .singleton 6 23, .singleton 2 35, .singleton 6 38, .singleton 4 43, .singleton 4 49, .singleton 6 51]))
      (.cover 1 [.tri 17 13 37 46, .tri 11 28 31 37, .tri 2 45 46 47, .tri 5 42 45 51, .tri 3 14 17 23, .tri 3 27 28 29, .tri 3 44 47 53, .edge 3 16 17, .edge 10 16 25, .edge 3 16 28, .edge 8 31 43, .edge 1 45 47, .edge 3 45 51, .edge 2 49 50, .singleton 5 12, .singleton 3 16, .singleton 2 20, .singleton 3 23, .singleton 2 27, .singleton 2 35, .singleton 6 38, .singleton 9 43, .singleton 8 45, .singleton 2 49, .singleton 3 53]))
    (.branch 24
      (.cover 2 [.tri 17 16 28 52, .tri 17 43 46 52, .tri 6 51 52 53, .tri 5 27 30 36, .tri 3 12 13 14, .tri 1 14 17 23, .tri 2 27 28 29, .tri 3 42 43 44, .tri 1 44 47 53, .tri 2 48 49 50, .tri 15 16 28 52, .tri 1 43 46 52, .tri 3 27 30 36, .tri 2 12 13 14, .tri 2 42 43 44, .tri 2 48 49 50, .edge 5 12 13, .edge 6 13 16, .edge 18 13 46, .edge 4 17 20, .edge 7 17 23, .edge 4 29 38, .edge 30 30 31, .edge 8 31 40, .edge 4 35 41, .edge 8 36 38, .edge 12 40 41, .edge 5 42 43, .edge 2 43 46, .edge 5 47 53, .edge 4 48 49, .singleton 4 23, .singleton 4 43, .singleton 6 47, .singleton 24 48, .singleton 10 51])
      (.branch 37
        (.cover 1 [.tri 6 15 16 17, .tri 6 51 52 53, .tri 2 42 45 51, .tri 3 42 43 44, .tri 2 48 49 50, .edge 3 12 14, .edge 2 12 15, .edge 11 15 16, .edge 2 16 25, .edge 3 27 29, .edge 2 27 30, .edge 2 35 41, .edge 14 43 52, .edge 6 45 47, .edge 11 45 48, .edge 2 48 49, .singleton 2 20, .singleton 6 23, .singleton 8 25, .singleton 17 30, .singleton 6 41, .singleton 1 48, .singleton 8 52])
        (.cover 1 [.tri 17 16 28 52, .tri 11 43 46 52, .tri 2 15 16 17, .tri 6 45 46 47, .tri 5 27 30 36, .tri 5 42 45 51, .tri 3 12 13 14, .tri 2 48 49 50, .edge 2 12 13, .edge 2 13 46, .edge 4 15 17, .edge 13 15 48, .edge 3 29 38, .edge 14 30 31, .edge 5 31 40, .edge 2 35 41, .edge 3 36 38, .edge 5 40 41, .edge 3 43 44, .edge 1 45 48, .edge 3 45 51, .singleton 10 13, .singleton 2 20, .singleton 6 23, .singleton 10 25, .singleton 1 41, .singleton 3 43, .singleton 4 45, .singleton 2 49, .singleton 6 53])))

def fu57FullDualSub_9 : IndepBoundTree :=
  .branch 24
    (.cover 2 [.tri 3 12 13 14, .tri 1 14 17 23, .tri 3 42 43 44, .tri 2 47 50 56, .tri 2 12 13 14, .tri 3 42 43 44, .tri 2 47 50 56, .edge 5 12 13, .edge 24 13 16, .edge 11 16 17, .edge 3 16 19, .edge 4 19 20, .edge 6 29 38, .edge 28 31 43, .edge 4 42 51, .edge 8 46 47, .edge 8 46 49, .singleton 1 19, .singleton 11 23, .singleton 10 31, .singleton 4 35, .singleton 6 38, .singleton 22 46, .singleton 12 51, .singleton 12 56])
    (.branch 37
      (.cover 1 [.tri 5 42 45 51, .tri 4 16 19 25, .tri 3 14 17 23, .tri 2 47 50 56, .edge 3 16 17, .edge 6 16 25, .edge 2 18 20, .edge 3 43 44, .edge 4 45 47, .edge 3 45 51, .singleton 5 12, .singleton 6 16, .singleton 14 18, .singleton 3 23, .singleton 3 29, .singleton 2 35, .singleton 14 43, .singleton 7 45, .singleton 4 49, .singleton 6 56])
      (.cover 1 [.tri 6 45 46 47, .tri 5 42 45 51, .tri 4 16 19 25, .tri 3 12 13 14, .edge 2 12 13, .edge 12 13 16, .edge 3 16 17, .edge 2 17 20, .edge 1 17 23, .edge 3 29 38, .edge 17 31 43, .edge 8 45 46, .edge 4 46 49, .edge 2 50 56, .singleton 16 18, .singleton 5 23, .singleton 6 25, .singleton 2 31, .singleton 2 35, .singleton 3 38, .singleton 3 44, .singleton 1 46, .singleton 3 51, .singleton 6 56]))

def fu57FullDualSub_10 : IndepBoundTree :=
  .branch 24
    (.branch 52
      (.branch 31
        (.cover 1 [.tri 3 12 13 14, .tri 2 47 50 56, .edge 2 12 13, .edge 2 17 20, .edge 4 17 23, .edge 3 29 38, .edge 2 35 41, .edge 3 36 38, .edge 3 42 44, .edge 4 47 56, .edge 4 48 49, .singleton 12 13, .singleton 4 19, .singleton 2 23, .singleton 5 36, .singleton 6 41, .singleton 2 42, .singleton 12 48, .singleton 2 56])
        (.cover 1 [.tri 3 12 13 14, .tri 2 47 50 56, .edge 2 12 13, .edge 2 17 20, .edge 4 17 23, .edge 3 29 38, .edge 8 30 36, .edge 2 35 41, .edge 3 38 41, .edge 3 40 41, .edge 3 42 44, .edge 4 47 56, .edge 4 48 49, .singleton 12 13, .singleton 4 19, .singleton 2 23, .singleton 11 30, .singleton 7 40, .singleton 2 42, .singleton 12 48, .singleton 2 56]))
      (.branch 46
        (.branch 31
          (.cover 1 [.tri 3 14 17 23, .edge 3 16 17, .edge 4 16 19, .edge 3 29 38, .edge 2 35 41, .edge 3 36 38, .edge 3 42 44, .edge 2 42 51, .edge 2 48 50, .singleton 5 12, .singleton 12 16, .singleton 2 20, .singleton 3 23, .singleton 5 36, .singleton 6 41, .singleton 14 48, .singleton 6 51, .singleton 8 56])
          (.cover 1 [.tri 3 14 17 23, .edge 3 16 17, .edge 4 16 19, .edge 3 29 38, .edge 8 30 36, .edge 2 35 41, .edge 3 38 41, .edge 3 40 41, .edge 3 42 44, .edge 2 42 51, .edge 2 48 50, .singleton 5 12, .singleton 12 16, .singleton 2 20, .singleton 3 23, .singleton 11 30, .singleton 7 40, .singleton 14 48, .singleton 6 51, .singleton 8 56]))
        (.cover 1 [.tri 3 12 13 14, .tri 3 42 43 44, .tri 2 47 50 56, .edge 2 12 13, .edge 12 13 16, .edge 6 16 17, .edge 1 16 19, .edge 2 19 20, .edge 3 29 38, .edge 19 30 31, .edge 2 35 41, .edge 3 36 38, .edge 6 40 41, .edge 2 42 43, .edge 4 47 56, .edge 4 48 49, .singleton 1 19, .singleton 6 23, .singleton 5 36, .singleton 4 40, .singleton 12 43, .singleton 12 48, .singleton 8 51, .singleton 2 56])))
    (.branch 37
      (.branch 52
        (.branch 15
          (.cover 1 [.tri 2 47 50 56, .edge 3 14 23, .edge 2 19 20, .edge 2 19 25, .edge 2 35 41, .edge 3 42 44, .edge 2 42 45, .edge 4 45 47, .singleton 3 23, .singleton 8 25, .singleton 3 29, .singleton 19 30, .singleton 6 41, .singleton 13 45, .singleton 4 49, .singleton 6 56])
          (.cover 1 [.tri 3 14 17 23, .tri 2 18 19 20, .tri 2 47 50 56, .edge 3 17 23, .edge 2 18 19, .edge 12 18 30, .edge 2 35 41, .edge 3 42 44, .edge 2 42 45, .edge 4 45 47, .edge 13 45 48, .edge 3 48 49, .singleton 5 12, .singleton 10 25, .singleton 3 29, .singleton 7 30, .singleton 6 41, .singleton 1 49, .singleton 6 56]))
        (.cover 1 [.tri 6 15 16 17, .tri 5 42 45 51, .tri 4 16 19 25, .tri 2 47 50 56, .edge 3 12 14, .edge 2 12 15, .edge 9 15 16, .edge 2 15 18, .edge 2 18 20, .edge 12 18 30, .edge 2 35 41, .edge 3 43 44, .edge 4 45 47, .edge 10 45 48, .edge 4 48 49, .singleton 6 23, .singleton 6 25, .singleton 3 29, .singleton 7 30, .singleton 6 41, .singleton 14 43, .singleton 2 48, .singleton 3 51, .singleton 6 56]))
      (.branch 52
        (.branch 15
          (.branch 31
            (.cover 1 [.tri 2 47 50 56, .edge 3 13 14, .edge 2 19 20, .edge 2 19 25, .edge 3 29 38, .edge 2 35 41, .edge 3 36 38, .edge 3 42 44, .edge 2 42 45, .edge 4 45 47, .singleton 14 13, .singleton 6 23, .singleton 8 25, .singleton 5 36, .singleton 6 41, .singleton 13 45, .singleton 4 49, .singleton 6 56])
            (.cover 1 [.tri 2 47 50 56, .edge 3 13 14, .edge 2 19 20, .edge 2 19 25, .edge 3 29 38, .edge 8 30 36, .edge 2 35 41, .edge 3 38 41, .edge 3 40 41, .edge 3 42 44, .edge 2 42 45, .edge 4 45 47, .singleton 14 13, .singleton 6 23, .singleton 8 25, .singleton 11 30, .singleton 7 40, .singleton 13 45, .singleton 4 49, .singleton 6 56]))
          (.cover 1 [.tri 3 12 13 14, .tri 2 18 19 20, .tri 2 47 50 56, .edge 2 12 13, .edge 6 17 23, .edge 2 18 19, .edge 12 18 30, .edge 3 29 38, .edge 7 30 31, .edge 10 31 40, .edge 2 35 41, .edge 3 36 38, .edge 3 42 44, .edge 2 42 45, .edge 4 45 47, .edge 13 45 48, .edge 3 48 49, .singleton 12 13, .singleton 10 25, .singleton 2 31, .singleton 5 36, .singleton 6 41, .singleton 1 49, .singleton 6 56]))
        (.cover 1 [.tri 6 15 16 17, .tri 6 45 46 47, .tri 5 42 45 51, .tri 4 16 19 25, .tri 3 12 13 14, .tri 2 48 49 50, .edge 2 12 13, .edge 9 13 16, .edge 3 13 46, .edge 13 15 18, .edge 2 18 20, .edge 1 18 30, .edge 3 29 38, .edge 18 30 31, .edge 1 31 40, .edge 2 35 41, .edge 3 36 38, .edge 6 40 41, .edge 3 43 44, .edge 10 43 46, .edge 8 45 48, .edge 2 48 49, .singleton 6 23, .singleton 6 25, .singleton 5 36, .singleton 3 40, .singleton 4 43, .singleton 4 48, .singleton 3 51, .singleton 8 56])))

def fu57FullDualSub_11 : IndepBoundTree :=
  .branch 39
    (.cover 1 [.tri 17 13 37 46, .tri 11 28 31 37, .tri 2 45 46 47, .tri 4 47 53 56, .tri 5 42 45 51, .tri 4 16 19 25, .tri 3 14 17 23, .tri 3 27 28 29, .edge 3 16 17, .edge 6 16 25, .edge 3 16 28, .edge 2 18 20, .edge 14 18 24, .edge 12 24 45, .edge 8 31 43, .edge 3 43 44, .edge 2 49 50, .edge 2 51 53, .singleton 5 12, .singleton 3 16, .singleton 3 23, .singleton 4 24, .singleton 2 27, .singleton 2 35, .singleton 6 38, .singleton 6 43, .singleton 2 49, .singleton 1 51, .singleton 4 56])
    (.cover 1 [.tri 17 13 37 46, .tri 17 16 28 52, .tri 2 43 46 52, .tri 16 15 18 24, .tri 10 31 37 40, .tri 2 15 16 17, .tri 1 36 37 38, .tri 6 47 53 56, .tri 5 27 30 36, .tri 5 42 45 51, .tri 3 14 17 23, .tri 2 48 49 50, .edge 1 12 15, .edge 1 17 20, .edge 1 19 20, .edge 3 19 25, .edge 7 24 25, .edge 7 24 45, .edge 3 29 38, .edge 9 30 31, .edge 2 30 36, .edge 2 35 41, .edge 2 38 41, .edge 3 43 44, .edge 9 43 52, .edge 7 45 48, .edge 2 48 49, .singleton 4 12, .singleton 3 23, .singleton 3 30, .singleton 4 41, .singleton 3 43, .singleton 5 48, .singleton 3 51, .singleton 2 56])

def fu57FullDualSub_12 : IndepBoundTree :=
  .branch 0
    (.cover 1 [.tri 17 13 37 46, .tri 17 16 28 52, .tri 16 15 39 48, .tri 16 24 33 45, .tri 10 31 37 40, .tri 8 24 25 26, .tri 8 30 36 39, .tri 2 15 16 17, .tri 2 45 46 47, .tri 6 51 52 53, .edge 3 12 14, .edge 1 12 15, .edge 2 17 20, .edge 2 24 25, .edge 1 24 37, .edge 1 24 45, .edge 3 27 29, .edge 2 27 30, .edge 9 30 31, .edge 2 34 35, .edge 6 38 41, .edge 2 39 41, .edge 4 39 52, .edge 3 44 47, .edge 1 47 50, .edge 1 49 50, .edge 1 51 52, .singleton 1 12, .singleton 2 17, .singleton 2 24, .singleton 2 34, .singleton 3 49, .singleton 1 51])
    (.cover 2 [.tri 17 13 37 46, .tri 17 16 28 52, .tri 8 28 31 37, .tri 10 43 46 52, .tri 16 15 39 48, .tri 16 24 33 45, .tri 8 30 33 39, .tri 10 31 37 40, .tri 8 24 25 26, .tri 8 30 36 39, .tri 5 39 40 41, .tri 6 15 16 17, .tri 3 17 23 26, .tri 4 36 37 38, .tri 5 45 46 47, .tri 6 51 52 53, .tri 2 27 30 36, .tri 5 42 45 51, .tri 2 31 34 40, .tri 3 12 13 14, .tri 1 14 17 23, .tri 3 27 28 29, .tri 2 42 43 44, .tri 2 44 47 53, .tri 1 17 20 26, .tri 2 33 34 35, .tri 2 48 49 50, .tri 6 13 37 46, .tri 6 16 28 52, .tri 14 15 39 48, .tri 6 24 33 45, .tri 3 31 37 40, .tri 4 24 25 26, .tri 2 30 36 39, .tri 1 15 16 17, .tri 4 51 52 53, .tri 1 42 45 51, .tri 2 12 13 14, .tri 2 42 43 44, .edge 5 12 13, .edge 1 13 16, .edge 1 15 16, .edge 6 16 25, .edge 2 24 25, .edge 8 24 37, .edge 5 24 45, .edge 3 27 29, .edge 2 27 30, .edge 15 30 31, .edge 1 30 39, .edge 2 34 35, .edge 8 38 41, .edge 3 39 41, .edge 3 39 52, .edge 10 43 52, .edge 2 47 50, .singleton 3 20, .singleton 8 23, .singleton 11 24, .singleton 2 34, .singleton 10 43, .singleton 3 47, .singleton 6 49])

def fu57FullDualSub_13 : IndepBoundTree :=
  .branch 8
    (.branch 39
      (.branch 24
        (.cover 1 [.tri 3 12 13 14, .tri 2 47 50 56, .edge 2 12 13, .edge 12 13 16, .edge 6 16 17, .edge 1 16 19, .edge 2 19 20, .edge 3 29 38, .edge 4 31 34, .edge 3 44 47, .edge 1 46 47, .edge 4 46 49, .singleton 1 19, .singleton 15 31, .singleton 2 35, .singleton 3 38, .singleton 14 46, .singleton 8 51, .singleton 6 56])
        (.cover 1 [.tri 17 13 37 46, .tri 2 45 46 47, .tri 4 16 19 25, .tri 2 17 20 26, .tri 2 47 50 56, .edge 3 12 14, .edge 4 16 17, .edge 6 16 25, .edge 3 29 38, .edge 4 31 34, .edge 11 31 37, .edge 2 44 47, .edge 8 45 51, .singleton 2 12, .singleton 5 16, .singleton 16 18, .singleton 6 26, .singleton 4 31, .singleton 2 35, .singleton 3 38, .singleton 1 44, .singleton 9 45, .singleton 4 49, .singleton 6 56]))
      (.branch 24
        (.cover 1 [.tri 4 31 34 40, .tri 3 12 13 14, .tri 2 47 50 56, .edge 2 12 13, .edge 12 13 16, .edge 6 16 17, .edge 1 16 19, .edge 2 19 20, .edge 3 29 38, .edge 15 30 31, .edge 4 30 36, .edge 2 35 41, .edge 3 36 38, .edge 6 40 41, .edge 3 44 47, .edge 1 46 47, .edge 4 46 49, .edge 14 46 52, .edge 8 51 52, .singleton 1 19, .singleton 1 36, .singleton 16 48, .singleton 6 52, .singleton 6 56])
        (.branch 37
          (.branch 52
            (.branch 15
              (.cover 1 [.tri 2 33 34 35, .tri 2 47 50 56, .edge 2 19 20, .edge 2 19 25, .edge 8 25 26, .edge 14 30 33, .edge 3 44 47, .edge 1 45 47, .singleton 3 14, .singleton 3 29, .singleton 5 30, .singleton 2 34, .singleton 8 41, .singleton 18 45, .singleton 4 49, .singleton 6 56])
              (.cover 1 [.tri 2 17 20 26, .tri 2 33 34 35, .tri 2 47 50 56, .edge 3 12 14, .edge 4 17 26, .edge 4 18 19, .edge 12 18 30, .edge 2 25 26, .edge 7 30 33, .edge 2 33 34, .edge 5 33 45, .edge 3 44 47, .edge 1 45 47, .edge 13 45 48, .edge 3 48 49, .singleton 2 12, .singleton 8 25, .singleton 3 29, .singleton 8 41, .singleton 1 49, .singleton 6 56]))
            (.cover 1 [.tri 6 15 16 17, .tri 4 16 19 25, .tri 2 33 34 35, .tri 2 47 50 56, .edge 3 12 14, .edge 2 12 15, .edge 9 15 16, .edge 2 15 18, .edge 2 18 20, .edge 12 18 30, .edge 6 25 26, .edge 7 30 33, .edge 2 33 34, .edge 5 33 45, .edge 3 44 47, .edge 1 45 47, .edge 13 45 48, .edge 3 48 49, .singleton 2 26, .singleton 3 29, .singleton 8 41, .singleton 1 49, .singleton 8 51, .singleton 6 56]))
          (.branch 52
            (.branch 30
              (.cover 1 [.tri 3 12 13 14, .tri 2 17 20 26, .tri 2 47 50 56, .edge 2 12 13, .edge 4 15 17, .edge 15 15 48, .edge 4 19 25, .edge 6 25 26, .edge 3 29 38, .edge 2 34 35, .edge 2 34 40, .edge 3 38 41, .edge 5 40 41, .edge 3 44 47, .edge 1 45 47, .edge 1 45 48, .singleton 12 13, .singleton 3 40, .singleton 17 45, .singleton 4 49, .singleton 6 56])
              (.branch 15
                (.cover 1 [.tri 4 31 34 40, .tri 2 47 50 56, .edge 3 13 14, .edge 2 19 20, .edge 2 19 25, .edge 8 25 26, .edge 3 29 38, .edge 6 31 40, .edge 2 33 35, .edge 14 33 45, .edge 3 36 38, .edge 3 44 47, .edge 1 45 47, .singleton 14 13, .singleton 9 31, .singleton 5 36, .singleton 8 41, .singleton 4 45, .singleton 4 49, .singleton 6 56])
                (.branch 45
                  (.cover 1 [.tri 4 31 34 40, .tri 3 12 13 14, .tri 2 17 20 26, .edge 2 12 13, .edge 4 17 26, .edge 4 18 19, .edge 2 25 26, .edge 3 29 38, .edge 6 31 40, .edge 2 35 41, .edge 3 36 38, .edge 2 49 50, .singleton 12 13, .singleton 12 18, .singleton 8 25, .singleton 9 31, .singleton 5 36, .singleton 6 41, .singleton 3 44, .singleton 2 49, .singleton 8 56])
                  (.cover 1 [.tri 4 31 34 40, .tri 3 12 13 14, .tri 2 17 20 26, .tri 2 47 50 56, .edge 2 12 13, .edge 4 17 26, .edge 4 18 19, .edge 2 25 26, .edge 3 29 38, .edge 6 31 40, .edge 2 33 35, .edge 3 36 38, .edge 3 44 47, .edge 1 47 56, .edge 4 48 49, .singleton 12 13, .singleton 12 18, .singleton 8 25, .singleton 9 31, .singleton 14 33, .singleton 5 36, .singleton 8 41, .singleton 12 48, .singleton 5 56]))))
            (.cover 1 [.tri 6 15 16 17, .tri 6 45 46 47, .tri 4 16 19 25, .tri 4 31 34 40, .tri 3 12 13 14, .tri 2 48 49 50, .edge 2 12 13, .edge 9 13 16, .edge 3 13 46, .edge 13 15 18, .edge 2 18 20, .edge 1 18 30, .edge 6 25 26, .edge 3 29 38, .edge 15 30 31, .edge 3 30 33, .edge 2 33 35, .edge 11 33 45, .edge 3 36 38, .edge 6 40 41, .edge 2 45 46, .edge 2 46 49, .singleton 2 26, .singleton 5 36, .singleton 2 41, .singleton 3 44, .singleton 6 46, .singleton 14 48, .singleton 8 51, .singleton 8 56])))))
    (.cover 1 [.tri 17 13 37 46, .tri 17 16 28 52, .tri 16 15 18 24, .tri 3 15 39 48, .tri 14 24 33 45, .tri 2 30 33 39, .tri 10 31 37 40, .tri 8 30 36 39, .tri 2 45 46 47, .tri 4 47 53 56, .tri 2 51 52 53, .tri 2 16 19 25, .tri 2 17 20 26, .tri 2 48 49 50, .edge 3 12 14, .edge 4 17 26, .edge 2 19 25, .edge 2 25 26, .edge 3 27 29, .edge 2 27 30, .edge 7 30 31, .edge 2 31 34, .edge 2 34 35, .edge 1 37 38, .edge 5 38 41, .edge 3 39 41, .edge 11 39 48, .edge 3 39 52, .edge 3 45 51, .edge 3 51 52, .singleton 2 12, .singleton 4 25, .singleton 3 44, .singleton 2 49, .singleton 3 52, .singleton 4 56])

def fu57FullDualSub_14 : IndepBoundTree :=
  .branch 8
    (.branch 39
      (.cover 1 [.tri 17 13 37 46, .tri 8 24 25 26, .tri 2 45 46 47, .tri 5 42 45 51, .tri 2 16 19 25, .tri 3 14 17 23, .tri 2 18 19 20, .tri 2 47 50 56, .edge 3 16 17, .edge 14 18 24, .edge 8 24 37, .edge 3 29 38, .edge 4 31 34, .edge 3 31 37, .edge 12 31 43, .edge 3 43 44, .edge 2 45 47, .edge 3 45 51, .singleton 5 12, .singleton 14 16, .singleton 3 23, .singleton 2 35, .singleton 3 38, .singleton 2 43, .singleton 7 45, .singleton 4 49, .singleton 6 56])
      (.branch 24
        (.cover 1 [.tri 17 43 46 52, .tri 4 31 34 40, .tri 3 12 13 14, .tri 2 47 50 56, .edge 2 12 13, .edge 12 13 16, .edge 6 16 17, .edge 1 16 19, .edge 2 19 20, .edge 3 29 38, .edge 15 30 31, .edge 4 30 36, .edge 2 35 41, .edge 3 36 38, .edge 6 40 41, .edge 3 42 44, .edge 2 42 51, .edge 2 46 47, .edge 2 47 56, .edge 4 48 49, .edge 6 51 52, .singleton 1 19, .singleton 6 23, .singleton 1 36, .singleton 12 48, .singleton 5 52, .singleton 4 56])
        (.branch 37
          (.cover 1 [.tri 6 15 16 17, .tri 5 42 45 51, .tri 4 16 19 25, .tri 2 33 34 35, .tri 2 47 50 56, .edge 3 12 14, .edge 2 12 15, .edge 9 15 16, .edge 2 15 18, .edge 2 18 20, .edge 12 18 30, .edge 6 23 26, .edge 2 25 26, .edge 7 30 33, .edge 2 33 34, .edge 5 33 45, .edge 3 43 44, .edge 14 43 52, .edge 4 45 47, .edge 5 45 48, .edge 4 48 49, .edge 3 51 52, .singleton 4 25, .singleton 3 29, .singleton 8 41, .singleton 7 48, .singleton 11 52, .singleton 6 56])
          (.cover 1 [.tri 17 43 46 52, .tri 6 15 16 17, .tri 2 45 46 47, .tri 5 42 45 51, .tri 4 16 19 25, .tri 4 31 34 40, .tri 3 12 13 14, .tri 2 47 50 56, .edge 2 12 13, .edge 9 13 16, .edge 13 15 18, .edge 2 18 20, .edge 1 18 30, .edge 6 23 26, .edge 2 25 26, .edge 3 29 38, .edge 15 30 31, .edge 3 30 33, .edge 2 33 35, .edge 11 33 45, .edge 3 36 38, .edge 6 40 41, .edge 2 44 47, .edge 1 45 48, .edge 4 48 49, .edge 3 51 52, .singleton 3 13, .singleton 4 25, .singleton 5 36, .singleton 2 41, .singleton 1 44, .singleton 11 48, .singleton 8 52, .singleton 6 56]))))
    (.cover 1 [.tri 17 13 37 46, .tri 17 16 28 52, .tri 2 43 46 52, .tri 16 15 18 24, .tri 3 15 39 48, .tri 14 24 33 45, .tri 2 30 33 39, .tri 10 31 37 40, .tri 8 30 36 39, .tri 6 17 23 26, .tri 6 47 53 56, .tri 5 42 45 51, .tri 2 16 19 25, .tri 2 48 49 50, .edge 3 12 14, .edge 2 19 20, .edge 2 25 26, .edge 3 27 29, .edge 2 27 30, .edge 7 30 31, .edge 2 31 34, .edge 2 34 35, .edge 1 37 38, .edge 5 38 41, .edge 3 39 41, .edge 11 39 48, .edge 3 39 52, .edge 3 43 44, .edge 6 43 52, .singleton 2 12, .singleton 6 25, .singleton 6 43, .singleton 2 49, .singleton 3 51, .singleton 2 56])

def fu57FullDualSub_15 : IndepBoundTree :=
  .branch 54
    (.branch 39
      (.branch 31
        (.cover 1 [.edge 6 16 17, .edge 4 16 19, .edge 6 21 23, .edge 3 27 29, .edge 3 42 44, .edge 2 49 50, .singleton 9 16, .singleton 2 20, .singleton 2 21, .singleton 2 27, .singleton 2 42, .singleton 2 49, .singleton 6 53])
        (.branch 16
          (.cover 1 [.tri 3 42 43 44, .edge 6 21 23, .edge 3 27 29, .edge 2 42 43, .edge 2 49 50, .singleton 2 20, .singleton 2 21, .singleton 2 27, .singleton 6 32, .singleton 12 43, .singleton 2 49, .singleton 6 53])
          (.cover 1 [.tri 3 27 28 29, .tri 3 42 43 44, .edge 2 17 20, .edge 4 17 23, .edge 2 21 23, .edge 2 27 28, .edge 2 42 43, .edge 2 49 50, .singleton 4 19, .singleton 6 21, .singleton 12 28, .singleton 6 32, .singleton 12 43, .singleton 2 49, .singleton 6 53])))
      (.branch 52
        (.cover 1 [.edge 6 15 17, .edge 8 15 21, .edge 2 19 20, .edge 3 27 29, .edge 6 31 32, .edge 10 31 40, .edge 3 42 44, .edge 2 49 50, .singleton 5 15, .singleton 2 19, .singleton 6 23, .singleton 2 27, .singleton 3 31, .singleton 8 41, .singleton 2 42, .singleton 2 49])
        (.cover 1 [.tri 6 15 16 17, .tri 3 27 28 29, .tri 3 42 43 44, .edge 13 15 16, .edge 2 19 20, .edge 6 21 23, .edge 2 27 28, .edge 12 28 31, .edge 6 31 32, .edge 1 31 40, .edge 8 40 41, .edge 2 42 43, .edge 2 49 50, .singleton 2 19, .singleton 2 21, .singleton 1 40, .singleton 12 43, .singleton 2 49, .singleton 6 53])))
    (.branch 39
      (.branch 22
        (.cover 1 [.tri 3 27 28 29, .tri 2 18 19 20, .edge 2 18 19, .edge 2 27 28, .edge 3 42 44, .edge 2 42 51, .edge 2 49 50, .edge 2 49 55, .edge 6 51 53, .edge 8 55 56, .singleton 6 17, .singleton 12 18, .singleton 12 28, .singleton 6 32])
        (.cover 1 [.tri 3 27 28 29, .tri 3 42 43 44, .tri 2 18 19 20, .edge 6 16 17, .edge 2 16 19, .edge 11 16 28, .edge 6 21 23, .edge 2 27 28, .edge 1 28 31, .edge 6 31 32, .edge 12 31 43, .edge 2 42 43, .edge 2 49 50, .edge 2 49 55, .edge 6 51 53, .edge 8 55 56, .singleton 14 18, .singleton 2 21, .singleton 2 51]))
      (.branch 52
        (.branch 22
          (.branch 15
            (.cover 1 [.edge 2 19 20, .edge 3 27 29, .edge 2 27 30, .edge 6 30 32, .edge 8 40 41, .edge 3 42 44, .edge 2 49 50, .singleton 2 19, .singleton 11 30, .singleton 2 40, .singleton 2 42, .singleton 2 49, .singleton 8 56])
            (.cover 1 [.tri 2 18 19 20, .tri 2 48 49 50, .edge 2 18 19, .edge 12 18 30, .edge 3 27 29, .edge 2 27 30, .edge 5 30 32, .edge 1 32 41, .edge 7 40 41, .edge 3 42 44, .edge 2 48 49, .singleton 6 17, .singleton 3 40, .singleton 2 42, .singleton 12 48, .singleton 8 56]))
          (.cover 1 [.tri 6 30 31 32, .tri 2 18 19 20, .tri 2 48 49 50, .edge 6 15 17, .edge 13 15 18, .edge 1 18 19, .edge 6 21 23, .edge 3 27 29, .edge 2 27 30, .edge 11 30 31, .edge 2 31 40, .edge 8 40 41, .edge 3 42 44, .edge 2 48 49, .singleton 1 19, .singleton 2 21, .singleton 2 42, .singleton 12 48, .singleton 8 56]))
        (.branch 22
          (.branch 15
            (.cover 1 [.tri 3 27 28 29, .edge 2 19 20, .edge 2 27 28, .edge 6 30 32, .edge 8 40 41, .edge 3 42 44, .edge 2 42 51, .edge 2 49 50, .edge 2 49 55, .edge 6 51 53, .edge 8 55 56, .singleton 2 19, .singleton 12 28, .singleton 13 30, .singleton 2 40])
            (.cover 1 [.tri 3 27 28 29, .tri 2 18 19 20, .tri 2 48 49 50, .edge 2 18 19, .edge 12 18 30, .edge 2 27 28, .edge 6 30 32, .edge 8 40 41, .edge 3 42 44, .edge 2 42 51, .edge 2 48 49, .edge 6 51 53, .edge 8 55 56, .singleton 6 17, .singleton 12 28, .singleton 1 30, .singleton 2 40, .singleton 12 48, .singleton 2 55]))
          (.cover 1 [.tri 6 15 16 17, .tri 6 30 31 32, .tri 3 27 28 29, .tri 3 42 43 44, .tri 2 18 19 20, .tri 2 48 49 50, .edge 13 15 16, .edge 2 18 19, .edge 12 18 30, .edge 6 21 23, .edge 2 27 28, .edge 12 28 31, .edge 1 30 31, .edge 8 40 41, .edge 2 42 43, .edge 2 48 49, .edge 6 51 53, .edge 8 55 56, .singleton 2 21, .singleton 2 40, .singleton 12 43, .singleton 12 48, .singleton 2 51, .singleton 2 55]))))

def fu57FullDualSub_16 : IndepBoundTree :=
  .branch 54
    (.branch 39
      (.branch 16
        (.cover 1 [.tri 3 29 32 38, .tri 3 42 43 44, .edge 5 12 21, .edge 3 21 23, .edge 3 31 32, .edge 14 31 43, .edge 2 49 50, .singleton 2 20, .singleton 3 23, .singleton 5 27, .singleton 2 31, .singleton 3 38, .singleton 2 42, .singleton 2 49, .singleton 6 53])
        (.branch 31
          (.cover 1 [.edge 5 12 13, .edge 2 17 20, .edge 4 17 23, .edge 2 21 23, .edge 3 27 29, .edge 3 42 44, .edge 2 49 50, .singleton 12 13, .singleton 4 19, .singleton 6 21, .singleton 2 27, .singleton 6 38, .singleton 2 42, .singleton 2 49, .singleton 6 53])
          (.cover 1 [.tri 3 27 28 29, .tri 3 42 43 44, .edge 5 12 13, .edge 2 17 20, .edge 4 17 23, .edge 2 21 23, .edge 2 27 28, .edge 6 32 38, .edge 2 42 43, .edge 2 49 50, .singleton 12 13, .singleton 4 19, .singleton 6 21, .singleton 12 28, .singleton 12 43, .singleton 2 49, .singleton 6 53])))
      (.cover 1 [.tri 17 16 28 52, .tri 2 15 16 17, .tri 6 32 38 41, .tri 5 12 15 21, .tri 3 42 43 44, .edge 4 15 17, .edge 3 15 21, .edge 2 19 20, .edge 3 27 29, .edge 10 31 40, .edge 9 31 43, .edge 2 42 43, .edge 3 43 52, .edge 2 49 50, .edge 6 52 53, .singleton 17 13, .singleton 5 15, .singleton 2 19, .singleton 6 23, .singleton 2 27, .singleton 2 41, .singleton 2 49, .singleton 2 52]))
    (.branch 39
      (.cover 1 [.tri 17 13 16 22, .tri 11 22 31 43, .tri 3 27 28 29, .tri 3 42 43 44, .tri 2 18 19 20, .edge 5 12 21, .edge 2 16 17, .edge 4 17 23, .edge 2 18 19, .edge 2 21 23, .edge 2 27 28, .edge 8 28 31, .edge 6 32 38, .edge 2 42 43, .edge 2 49 50, .edge 2 49 55, .edge 6 51 53, .edge 8 55 56, .singleton 12 18, .singleton 1 21, .singleton 4 28, .singleton 1 43, .singleton 2 51])
      (.branch 22
        (.branch 52
          (.cover 2 [.tri 6 32 38 41, .tri 3 29 32 38, .tri 2 18 19 20, .tri 2 48 49 50, .tri 3 32 38 41, .tri 2 18 19 20, .tri 2 48 49 50, .edge 10 12 15, .edge 12 15 17, .edge 16 15 18, .edge 4 18 19, .edge 8 18 30, .edge 3 27 29, .edge 7 27 30, .edge 7 40 41, .edge 6 42 44, .edge 4 48 49, .singleton 23 30, .singleton 13 40, .singleton 4 42, .singleton 24 48, .singleton 16 56])
          (.cover 1 [.tri 6 32 38 41, .tri 3 27 28 29, .tri 2 18 19 20, .tri 2 48 49 50, .edge 5 12 15, .edge 6 15 17, .edge 8 15 18, .edge 2 18 19, .edge 4 18 30, .edge 2 27 28, .edge 2 40 41, .edge 3 42 44, .edge 2 42 51, .edge 2 48 49, .edge 6 51 53, .edge 8 55 56, .singleton 12 28, .singleton 15 30, .singleton 8 40, .singleton 12 48, .singleton 2 55]))
        (.branch 52
          (.cover 1 [.tri 6 30 31 32, .tri 5 12 15 21, .tri 2 18 19 20, .tri 2 48 49 50, .edge 6 15 17, .edge 8 15 18, .edge 2 18 19, .edge 4 18 30, .edge 3 21 23, .edge 3 27 29, .edge 2 27 30, .edge 7 30 31, .edge 6 31 40, .edge 6 38 41, .edge 2 40 41, .edge 3 42 44, .edge 2 48 49, .singleton 17 13, .singleton 3 23, .singleton 2 40, .singleton 2 42, .singleton 12 48, .singleton 8 56])
          (.branch 15
            (.cover 1 [.tri 6 30 31 32, .tri 3 27 28 29, .tri 3 42 43 44, .edge 2 19 20, .edge 2 27 28, .edge 12 28 31, .edge 1 30 31, .edge 6 38 41, .edge 2 40 41, .edge 2 42 43, .edge 2 49 50, .edge 2 49 55, .edge 6 51 53, .edge 8 55 56, .singleton 17 13, .singleton 2 19, .singleton 6 23, .singleton 12 30, .singleton 8 40, .singleton 12 43, .singleton 2 51])
            (.cover 1 [.tri 6 30 31 32, .tri 3 27 28 29, .tri 3 42 43 44, .tri 2 18 19 20, .tri 2 48 49 50, .edge 5 12 13, .edge 12 13 16, .edge 6 16 17, .edge 1 16 19, .edge 1 18 19, .edge 13 18 30, .edge 6 21 23, .edge 2 27 28, .edge 12 28 31, .edge 1 31 40, .edge 6 38 41, .edge 2 40 41, .edge 2 42 43, .edge 2 48 49, .edge 6 51 53, .edge 8 55 56, .singleton 2 21, .singleton 7 40, .singleton 12 43, .singleton 12 48, .singleton 2 51, .singleton 2 55])))))

def fu57FullDualSub_17 : IndepBoundTree :=
  .branch 39
    (.branch 54
      (.cover 1 [.tri 6 17 23 26, .tri 3 27 28 29, .tri 3 42 43 44, .edge 4 16 19, .edge 14 16 28, .edge 2 20 26, .edge 6 31 32, .edge 4 31 34, .edge 9 31 43, .edge 2 42 43, .edge 2 49 50, .singleton 1 16, .singleton 8 21, .singleton 2 27, .singleton 3 43, .singleton 2 49, .singleton 6 53])
      (.cover 1 [.tri 17 22 31 43, .tri 6 17 23 26, .tri 3 27 28 29, .tri 2 18 19 20, .edge 2 16 19, .edge 11 16 22, .edge 6 16 28, .edge 2 27 28, .edge 2 28 31, .edge 3 42 44, .edge 2 42 51, .edge 2 49 50, .edge 2 49 55, .edge 6 51 53, .edge 8 55 56, .singleton 14 18, .singleton 8 21, .singleton 2 26, .singleton 4 28, .singleton 6 32, .singleton 4 34]))
    (.branch 54
      (.branch 52
        (.cover 1 [.tri 6 17 23 26, .tri 4 31 34 40, .edge 8 15 21, .edge 2 19 20, .edge 3 27 29, .edge 6 31 32, .edge 6 31 40, .edge 3 42 44, .edge 2 49 50, .singleton 11 15, .singleton 2 19, .singleton 2 26, .singleton 2 27, .singleton 3 31, .singleton 16 33, .singleton 8 41, .singleton 2 42, .singleton 2 49])
        (.cover 1 [.tri 6 15 16 17, .tri 4 31 34 40, .tri 3 27 28 29, .tri 3 42 43 44, .edge 13 15 16, .edge 2 19 20, .edge 6 21 23, .edge 2 27 28, .edge 12 28 31, .edge 3 31 32, .edge 3 32 41, .edge 5 40 41, .edge 2 42 43, .edge 2 49 50, .singleton 2 19, .singleton 2 21, .singleton 8 26, .singleton 16 33, .singleton 1 40, .singleton 12 43, .singleton 2 49, .singleton 6 53]))
      (.branch 52
        (.branch 22
          (.branch 30
            (.cover 1 [.tri 2 17 20 26, .tri 2 48 49 50, .edge 4 15 17, .edge 14 15 48, .edge 4 34 40, .edge 6 40 41, .edge 3 42 44, .singleton 1 15, .singleton 4 19, .singleton 6 26, .singleton 3 29, .singleton 2 41, .singleton 2 42, .singleton 2 49, .singleton 8 56])
            (.branch 15
              (.cover 1 [.edge 2 19 20, .edge 3 27 29, .edge 6 32 41, .edge 4 33 34, .edge 2 40 41, .edge 3 42 44, .edge 2 49 50, .singleton 2 19, .singleton 8 26, .singleton 2 27, .singleton 12 33, .singleton 8 40, .singleton 2 42, .singleton 2 49, .singleton 8 56])
              (.cover 1 [.tri 2 17 20 26, .tri 2 48 49 50, .edge 4 17 26, .edge 4 18 19, .edge 3 27 29, .edge 6 32 41, .edge 4 33 34, .edge 2 40 41, .edge 3 42 44, .edge 2 48 49, .singleton 12 18, .singleton 2 26, .singleton 2 27, .singleton 12 33, .singleton 8 40, .singleton 2 42, .singleton 12 48, .singleton 8 56])))
          (.cover 1 [.tri 6 17 23 26, .tri 6 30 31 32, .tri 4 31 34 40, .tri 2 18 19 20, .tri 2 48 49 50, .edge 14 15 18, .edge 5 15 21, .edge 3 27 29, .edge 2 27 30, .edge 9 30 31, .edge 2 30 33, .edge 6 40 41, .edge 3 42 44, .edge 2 48 49, .singleton 2 19, .singleton 3 21, .singleton 2 26, .singleton 14 33, .singleton 2 41, .singleton 2 42, .singleton 12 48, .singleton 8 56]))
        (.branch 22
          (.cover 1 [.tri 3 27 28 29, .tri 2 17 20 26, .tri 2 48 49 50, .edge 4 15 17, .edge 15 15 18, .edge 1 18 19, .edge 2 27 28, .edge 6 30 32, .edge 13 30 33, .edge 3 33 34, .edge 1 34 40, .edge 8 40 41, .edge 3 42 44, .edge 2 42 51, .edge 2 48 49, .edge 6 51 53, .edge 8 55 56, .singleton 3 19, .singleton 6 26, .singleton 12 28, .singleton 1 40, .singleton 12 48, .singleton 2 55])
          (.branch 31
            (.cover 1 [.tri 6 15 16 17, .tri 2 18 19 20, .tri 2 48 49 50, .edge 13 15 16, .edge 2 18 19, .edge 6 21 23, .edge 3 27 29, .edge 3 42 44, .edge 2 42 51, .edge 2 48 49, .edge 6 51 53, .edge 8 55 56, .singleton 12 18, .singleton 2 21, .singleton 8 26, .singleton 2 27, .singleton 16 33, .singleton 8 41, .singleton 12 48, .singleton 2 55])
            (.branch 15
              (.cover 1 [.tri 3 27 28 29, .tri 3 42 43 44, .edge 2 19 20, .edge 6 23 26, .edge 2 27 28, .edge 6 30 32, .edge 13 30 33, .edge 3 33 34, .edge 1 34 40, .edge 8 40 41, .edge 2 42 43, .edge 2 49 50, .edge 2 49 55, .edge 6 51 53, .edge 8 55 56, .singleton 2 19, .singleton 2 26, .singleton 12 28, .singleton 1 40, .singleton 12 43, .singleton 2 51])
              (.cover 1 [.tri 6 17 23 26, .tri 3 27 28 29, .tri 3 42 43 44, .tri 2 18 19 20, .tri 2 48 49 50, .edge 2 16 19, .edge 14 16 28, .edge 14 18 30, .edge 2 27 30, .edge 3 30 32, .edge 3 32 41, .edge 4 33 34, .edge 5 40 41, .edge 2 42 43, .edge 2 48 49, .edge 6 51 53, .edge 8 55 56, .singleton 3 16, .singleton 8 21, .singleton 2 26, .singleton 12 33, .singleton 5 40, .singleton 12 43, .singleton 12 48, .singleton 2 51, .singleton 2 55]))))))

def fu57FullDualSub_18 : IndepBoundTree :=
  .branch 39
    (.cover 1 [.tri 17 13 16 22, .tri 11 22 31 43, .tri 8 54 55 56, .tri 6 17 23 26, .tri 3 27 28 29, .tri 3 42 43 44, .tri 2 18 19 20, .edge 5 12 21, .edge 2 16 19, .edge 14 18 54, .edge 2 27 28, .edge 8 28 31, .edge 6 32 38, .edge 2 42 43, .edge 2 49 50, .edge 2 49 55, .edge 6 51 53, .edge 2 51 54, .singleton 3 21, .singleton 2 26, .singleton 4 28, .singleton 4 34, .singleton 1 43, .singleton 6 54])
    (.branch 54
      (.cover 1 [.tri 17 16 28 52, .tri 2 15 16 17, .tri 4 17 23 26, .tri 6 32 38 41, .tri 5 12 15 21, .tri 4 31 34 40, .tri 3 42 43 44, .edge 3 15 21, .edge 2 19 20, .edge 2 23 26, .edge 3 27 29, .edge 6 31 40, .edge 9 31 43, .edge 2 42 43, .edge 3 43 52, .edge 2 49 50, .edge 6 52 53, .singleton 17 13, .singleton 9 15, .singleton 2 19, .singleton 2 26, .singleton 2 27, .singleton 16 33, .singleton 2 41, .singleton 2 49, .singleton 2 52])
      (.cover 1 [.tri 17 13 16 22, .tri 2 16 28 52, .tri 11 22 31 43, .tri 6 17 23 26, .tri 6 30 31 32, .tri 6 51 52 53, .tri 5 12 15 21, .tri 2 31 34 40, .tri 3 27 28 29, .tri 3 42 43 44, .tri 2 18 19 20, .tri 2 48 49 50, .edge 14 15 18, .edge 2 27 28, .edge 10 28 52, .edge 13 30 33, .edge 2 33 34, .edge 6 38 41, .edge 2 40 41, .edge 2 42 43, .edge 1 43 52, .edge 2 48 49, .edge 2 51 52, .edge 7 52 55, .edge 3 55 56, .singleton 2 19, .singleton 3 21, .singleton 2 26, .singleton 1 33, .singleton 6 40, .singleton 12 48, .singleton 5 56]))

def fu57FullDualSub_19 : IndepBoundTree :=
  .branch 5
    (.branch 54
      (.branch 39
        (.branch 16
          (.cover 1 [.tri 3 29 32 38, .tri 3 42 43 44, .edge 3 12 14, .edge 2 12 21, .edge 6 21 23, .edge 3 31 32, .edge 14 31 43, .singleton 2 20, .singleton 5 27, .singleton 2 31, .singleton 2 35, .singleton 3 38, .singleton 2 42, .singleton 19 46, .singleton 2 50, .singleton 6 53])
          (.cover 1 [.tri 3 12 13 14, .tri 3 27 28 29, .tri 3 42 43 44, .edge 2 12 13, .edge 12 13 46, .edge 2 17 20, .edge 4 17 23, .edge 2 21 23, .edge 2 27 28, .edge 12 28 31, .edge 6 31 32, .edge 1 31 43, .edge 2 42 43, .edge 7 43 46, .singleton 4 19, .singleton 6 21, .singleton 2 35, .singleton 6 38, .singleton 4 43, .singleton 2 50, .singleton 6 53]))
        (.cover 1 [.tri 17 16 28 52, .tri 11 43 46 52, .tri 2 15 16 17, .tri 5 12 15 21, .tri 3 14 17 23, .tri 3 29 32 38, .tri 3 42 43 44, .edge 8 13 46, .edge 1 15 17, .edge 3 15 21, .edge 2 19 20, .edge 3 31 32, .edge 10 31 40, .edge 3 31 43, .singleton 9 13, .singleton 8 15, .singleton 2 19, .singleton 3 23, .singleton 5 27, .singleton 3 31, .singleton 2 35, .singleton 3 38, .singleton 2 42, .singleton 2 50, .singleton 6 53]))
      (.branch 39
        (.cover 1 [.tri 17 13 16 22, .tri 11 22 31 43, .tri 5 42 45 51, .tri 3 14 17 23, .tri 3 27 28 29, .tri 2 18 19 20, .edge 5 12 21, .edge 2 16 17, .edge 1 17 23, .edge 2 18 19, .edge 2 21 23, .edge 2 27 28, .edge 8 28 31, .edge 2 32 35, .edge 4 32 38, .edge 3 43 44, .edge 3 43 46, .edge 14 45 46, .edge 2 46 55, .edge 2 50 56, .edge 3 51 53, .edge 3 53 56, .edge 3 55 56, .singleton 12 18, .singleton 1 21, .singleton 4 28, .singleton 2 38, .singleton 5 55])
        (.branch 52
          (.cover 1 [.tri 6 21 22 23, .tri 6 30 31 32, .tri 2 12 15 21, .tri 3 12 13 14, .tri 2 18 19 20, .edge 14 13 22, .edge 6 15 17, .edge 11 15 18, .edge 2 18 19, .edge 1 18 30, .edge 8 22 31, .edge 3 27 29, .edge 2 27 30, .edge 5 30 31, .edge 3 42 44, .edge 2 42 45, .edge 2 50 56, .singleton 5 30, .singleton 2 35, .singleton 6 38, .singleton 10 40, .singleton 17 45, .singleton 6 56])
          (.cover 1 [.tri 17 13 16 22, .tri 11 22 31 43, .tri 2 15 16 17, .tri 6 30 31 32, .tri 5 12 15 21, .tri 5 42 45 51, .tri 3 14 17 23, .tri 3 27 28 29, .tri 2 18 19 20, .edge 1 15 17, .edge 11 15 18, .edge 2 18 19, .edge 1 18 30, .edge 3 21 23, .edge 2 27 28, .edge 2 28 31, .edge 3 43 44, .edge 3 43 46, .edge 14 45 46, .edge 2 46 55, .edge 2 50 56, .edge 3 51 53, .edge 3 53 56, .edge 3 55 56, .singleton 10 28, .singleton 12 30, .singleton 2 35, .singleton 6 38, .singleton 10 40, .singleton 5 55]))))
    (.branch 9
      (.cover 1 [.tri 17 16 28 52, .tri 17 22 31 43, .tri 16 15 39 48, .tri 16 18 30 54, .tri 10 46 52 55, .tri 8 39 40 41, .tri 8 45 51 54, .tri 2 15 16 17, .tri 6 21 22 23, .tri 2 30 31 32, .edge 3 14 17, .edge 1 15 17, .edge 2 19 20, .edge 2 21 22, .edge 3 22 54, .edge 3 27 29, .edge 1 27 30, .edge 2 32 35, .edge 2 39 40, .edge 1 39 52, .edge 3 42 44, .edge 2 42 45, .edge 9 45 46, .edge 2 49 50, .edge 6 53 56, .edge 2 54 56, .singleton 2 19, .singleton 1 27, .singleton 2 32, .singleton 3 39, .singleton 2 49, .singleton 1 54])
      (.cover 1 [.tri 17 13 16 22, .tri 2 16 28 52, .tri 11 22 31 43, .tri 6 43 46 52, .tri 16 15 39 48, .tri 16 18 30 54, .tri 10 46 52 55, .tri 8 39 40 41, .tri 8 45 51 54, .tri 3 30 31 32, .tri 3 12 15 21, .tri 3 14 17 23, .tri 3 27 28 29, .edge 2 12 21, .edge 2 17 20, .edge 1 17 23, .edge 2 21 23, .edge 2 27 28, .edge 5 28 31, .edge 5 28 52, .edge 2 32 35, .edge 1 32 38, .edge 2 39 40, .edge 4 39 52, .edge 3 42 44, .edge 2 42 45, .edge 3 45 46, .edge 6 45 54, .edge 2 49 50, .edge 1 52 53, .edge 5 53 56, .singleton 4 19, .singleton 1 21, .singleton 5 38, .singleton 2 49, .singleton 3 56]))

def fu57FullDualSub_20 : IndepBoundTree :=
  .branch 39
    (.branch 16
      (.cover 1 [.tri 3 29 32 38, .edge 3 12 14, .edge 2 12 21, .edge 2 20 26, .edge 3 31 32, .edge 4 31 34, .edge 3 44 53, .singleton 6 21, .singleton 6 26, .singleton 5 27, .singleton 12 31, .singleton 2 35, .singleton 3 38, .singleton 19 46, .singleton 2 50, .singleton 3 53])
      (.cover 1 [.tri 3 12 13 14, .tri 3 27 28 29, .tri 2 17 20 26, .edge 2 12 13, .edge 12 13 46, .edge 4 17 26, .edge 2 27 28, .edge 12 28 31, .edge 6 31 32, .edge 1 31 34, .edge 2 34 35, .edge 3 44 53, .singleton 4 19, .singleton 8 21, .singleton 2 26, .singleton 1 34, .singleton 6 38, .singleton 7 46, .singleton 2 50, .singleton 3 53]))
    (.cover 1 [.tri 17 16 28 52, .tri 2 15 16 17, .tri 5 12 15 21, .tri 4 31 34 40, .tri 3 29 32 38, .tri 2 17 20 26, .edge 3 13 14, .edge 14 13 46, .edge 2 15 17, .edge 3 15 21, .edge 3 31 32, .edge 6 31 40, .edge 2 33 35, .edge 3 44 53, .edge 5 46 52, .edge 3 52 53, .singleton 7 15, .singleton 4 19, .singleton 6 26, .singleton 5 27, .singleton 6 31, .singleton 14 33, .singleton 3 38, .singleton 2 50, .singleton 3 52])

def fu57FullDualSub_21 : IndepBoundTree :=
  .branch 39
    (.branch 22
      (.branch 46
        (.cover 1 [.tri 3 27 28 29, .tri 2 17 20 26, .edge 3 12 14, .edge 4 17 26, .edge 4 18 19, .edge 2 27 28, .edge 2 32 35, .edge 4 32 38, .edge 3 44 53, .edge 2 50 56, .edge 3 51 53, .singleton 2 12, .singleton 12 18, .singleton 2 26, .singleton 12 28, .singleton 4 34, .singleton 2 38, .singleton 5 51, .singleton 6 56])
        (.cover 1 [.tri 3 27 28 29, .tri 2 17 20 26, .edge 3 12 14, .edge 4 17 26, .edge 4 18 19, .edge 2 27 28, .edge 2 32 35, .edge 4 32 38, .edge 3 44 53, .edge 8 45 51, .edge 2 50 56, .edge 3 53 56, .edge 3 55 56, .singleton 2 12, .singleton 12 18, .singleton 2 26, .singleton 12 28, .singleton 4 34, .singleton 2 38, .singleton 11 45, .singleton 7 55]))
      (.branch 16
        (.branch 46
          (.cover 1 [.tri 3 29 32 38, .edge 3 12 14, .edge 2 12 21, .edge 2 18 20, .edge 3 31 32, .edge 4 31 34, .edge 3 44 53, .edge 2 50 56, .edge 3 51 53, .singleton 14 18, .singleton 6 21, .singleton 8 26, .singleton 5 27, .singleton 12 31, .singleton 2 35, .singleton 3 38, .singleton 5 51, .singleton 6 56])
          (.cover 1 [.tri 3 29 32 38, .edge 3 12 14, .edge 2 12 21, .edge 2 18 20, .edge 3 31 32, .edge 4 31 34, .edge 3 44 53, .edge 8 45 51, .edge 2 50 56, .edge 3 53 56, .edge 3 55 56, .singleton 14 18, .singleton 6 21, .singleton 8 26, .singleton 5 27, .singleton 12 31, .singleton 2 35, .singleton 3 38, .singleton 11 45, .singleton 7 55]))
        (.cover 1 [.tri 3 12 13 14, .tri 3 27 28 29, .tri 2 17 20 26, .edge 2 12 13, .edge 12 13 46, .edge 4 17 26, .edge 4 18 19, .edge 2 27 28, .edge 12 28 31, .edge 6 31 32, .edge 1 31 34, .edge 2 34 35, .edge 3 44 53, .edge 7 45 46, .edge 8 45 51, .edge 2 50 56, .edge 3 53 56, .edge 3 55 56, .singleton 12 18, .singleton 8 21, .singleton 2 26, .singleton 1 34, .singleton 6 38, .singleton 4 45, .singleton 7 55])))
    (.branch 52
      (.branch 22
        (.branch 30
          (.cover 1 [.tri 2 17 20 26, .edge 3 12 14, .edge 2 12 15, .edge 4 15 17, .edge 3 29 38, .edge 2 34 35, .edge 2 34 40, .edge 2 50 56, .singleton 13 15, .singleton 4 19, .singleton 6 26, .singleton 3 38, .singleton 8 40, .singleton 3 44, .singleton 19 45, .singleton 6 56])
          (.cover 1 [.tri 3 29 32 38, .tri 2 17 20 26, .tri 2 33 34 35, .edge 3 12 14, .edge 2 12 15, .edge 4 15 17, .edge 13 15 18, .edge 3 18 19, .edge 3 32 38, .edge 2 33 34, .edge 12 33 45, .edge 2 50 56, .singleton 1 19, .singleton 6 26, .singleton 5 27, .singleton 10 40, .singleton 3 44, .singleton 7 45, .singleton 6 56]))
        (.cover 1 [.tri 6 30 31 32, .tri 5 12 15 21, .tri 4 31 34 40, .tri 2 17 20 26, .edge 3 13 14, .edge 4 15 17, .edge 10 15 18, .edge 4 18 19, .edge 2 18 30, .edge 3 27 29, .edge 2 27 30, .edge 9 30 31, .edge 2 33 35, .edge 14 33 45, .edge 2 50 56, .singleton 14 13, .singleton 3 21, .singleton 6 26, .singleton 6 38, .singleton 6 40, .singleton 3 44, .singleton 5 45, .singleton 6 56]))
      (.branch 22
        (.branch 30
          (.branch 46
            (.cover 1 [.tri 2 17 20 26, .edge 3 12 14, .edge 2 12 15, .edge 4 15 17, .edge 3 28 29, .edge 2 34 35, .edge 2 34 40, .edge 3 44 53, .edge 2 50 56, .edge 3 51 53, .singleton 13 15, .singleton 4 19, .singleton 6 26, .singleton 14 28, .singleton 6 38, .singleton 8 40, .singleton 5 51, .singleton 6 56])
            (.cover 1 [.tri 2 17 20 26, .edge 3 12 14, .edge 2 12 15, .edge 4 15 17, .edge 3 28 29, .edge 2 34 35, .edge 2 34 40, .edge 3 44 53, .edge 8 45 51, .edge 2 50 56, .edge 3 53 56, .edge 3 55 56, .singleton 13 15, .singleton 4 19, .singleton 6 26, .singleton 14 28, .singleton 6 38, .singleton 8 40, .singleton 11 45, .singleton 7 55]))
          (.cover 1 [.tri 3 27 28 29, .tri 2 17 20 26, .tri 2 33 34 35, .edge 3 12 14, .edge 2 12 15, .edge 4 15 17, .edge 13 15 18, .edge 3 18 19, .edge 2 27 28, .edge 6 32 38, .edge 2 33 34, .edge 12 33 45, .edge 3 44 53, .edge 7 45 46, .edge 10 46 55, .edge 2 50 56, .edge 3 51 53, .singleton 1 19, .singleton 6 26, .singleton 12 28, .singleton 10 40, .singleton 2 46, .singleton 5 51, .singleton 6 56]))
        (.cover 1 [.tri 6 15 16 17, .tri 6 30 31 32, .tri 5 12 15 21, .tri 4 31 34 40, .tri 3 27 28 29, .tri 2 18 19 20, .edge 3 13 14, .edge 13 13 16, .edge 1 13 46, .edge 8 15 18, .edge 2 18 19, .edge 4 18 30, .edge 2 27 28, .edge 9 28 31, .edge 9 30 33, .edge 2 33 35, .edge 5 33 45, .edge 3 44 53, .edge 14 45 46, .edge 4 46 55, .edge 2 50 56, .edge 3 51 53, .edge 6 55 56, .singleton 3 21, .singleton 8 26, .singleton 3 28, .singleton 6 38, .singleton 6 40, .singleton 5 51])))

def fu57FullDualSub_22 : IndepBoundTree :=
  .branch 54
    (.cover 1 [.tri 17 16 28 52, .tri 11 43 46 52, .tri 2 15 16 17, .tri 4 17 23 26, .tri 5 12 15 21, .tri 4 31 34 40, .tri 3 29 32 38, .tri 3 42 43 44, .edge 3 13 14, .edge 8 13 46, .edge 3 15 21, .edge 9 15 39, .edge 2 19 20, .edge 2 23 26, .edge 3 31 32, .edge 6 31 40, .edge 3 31 43, .edge 2 33 35, .edge 14 33 39, .singleton 6 13, .singleton 2 19, .singleton 2 26, .singleton 5 27, .singleton 3 31, .singleton 3 38, .singleton 7 39, .singleton 2 42, .singleton 2 50, .singleton 6 53])
    (.branch 39
      (.cover 1 [.tri 17 13 16 22, .tri 11 22 31 43, .tri 6 17 23 26, .tri 5 42 45 51, .tri 3 27 28 29, .tri 2 18 19 20, .edge 3 12 14, .edge 2 12 21, .edge 2 16 19, .edge 2 27 28, .edge 8 28 31, .edge 2 32 35, .edge 4 32 38, .edge 3 43 44, .edge 3 43 46, .edge 14 45 46, .edge 2 46 55, .edge 2 50 56, .edge 3 51 53, .edge 3 53 56, .edge 3 55 56, .singleton 14 18, .singleton 6 21, .singleton 2 26, .singleton 4 28, .singleton 4 34, .singleton 2 38, .singleton 5 55])
      (.cover 1 [.tri 17 13 16 22, .tri 2 16 28 52, .tri 11 22 31 43, .tri 6 43 46 52, .tri 10 46 52 55, .tri 6 17 23 26, .tri 6 30 31 32, .tri 6 51 52 53, .tri 5 12 15 21, .tri 2 42 45 51, .tri 2 31 34 40, .tri 3 27 28 29, .tri 2 18 19 20, .tri 2 33 34 35, .edge 14 15 18, .edge 2 27 28, .edge 4 28 52, .edge 13 30 33, .edge 1 33 45, .edge 3 42 44, .edge 3 45 46, .edge 2 50 56, .singleton 3 14, .singleton 2 19, .singleton 3 21, .singleton 2 26, .singleton 6 28, .singleton 6 38, .singleton 8 40, .singleton 13 45, .singleton 6 56]))

def fu57FullDualSub_23 : IndepBoundTree :=
  .branch 0
    (.branch 9
      (.branch 54
        (.cover 1 [.tri 17 16 28 52, .tri 8 39 40 41, .tri 2 15 16 17, .tri 2 31 34 40, .tri 2 17 20 26, .tri 2 33 34 35, .edge 2 14 17, .edge 8 15 21, .edge 9 15 39, .edge 3 27 29, .edge 6 31 32, .edge 13 33 39, .edge 3 44 53, .edge 4 46 49, .edge 11 46 52, .singleton 1 14, .singleton 4 19, .singleton 6 26, .singleton 2 27, .singleton 11 31, .singleton 1 33, .singleton 4 46, .singleton 2 50, .singleton 3 53])
        (.branch 39
          (.cover 1 [.tri 4 46 49 55, .tri 3 27 28 29, .tri 2 17 20 26, .edge 3 14 17, .edge 1 16 17, .edge 4 16 19, .edge 14 16 22, .edge 8 21 22, .edge 6 22 31, .edge 2 27 28, .edge 12 28 31, .edge 1 31 32, .edge 2 32 35, .edge 3 44 53, .edge 15 45 46, .edge 4 45 51, .edge 2 50 56, .edge 3 51 53, .edge 6 55 56, .singleton 16 18, .singleton 6 26, .singleton 3 32, .singleton 4 34, .singleton 1 51])
          (.branch 52
            (.cover 2 [.tri 6 30 31 32, .tri 4 31 34 40, .tri 2 17 20 26, .tri 1 18 19 20, .tri 2 32 35 41, .tri 1 33 34 35, .tri 2 48 49 50, .tri 4 30 31 32, .tri 3 31 34 40, .tri 1 17 20 26, .tri 2 48 49 50, .edge 6 14 17, .edge 3 15 17, .edge 31 15 18, .edge 4 15 21, .edge 12 21 22, .edge 21 22 31, .edge 6 27 29, .edge 4 27 30, .edge 24 30 33, .edge 1 33 35, .edge 6 33 45, .edge 13 40 41, .edge 28 45 48, .singleton 7 19, .singleton 23 22, .singleton 13 26, .singleton 1 41, .singleton 6 44, .singleton 4 45, .singleton 4 49, .singleton 16 56])
            (.branch 22
              (.branch 45
                (.cover 1 [.tri 3 27 28 29, .tri 2 17 20 26, .tri 2 32 35 41, .edge 3 14 17, .edge 1 15 17, .edge 16 15 18, .edge 2 27 28, .edge 4 30 32, .edge 4 34 40, .edge 6 40 41, .edge 3 44 53, .edge 2 49 50, .edge 2 49 55, .edge 3 53 56, .edge 5 55 56, .singleton 2 15, .singleton 4 19, .singleton 6 26, .singleton 12 28, .singleton 15 30, .singleton 3 55])
                (.branch 30
                  (.cover 1 [.tri 4 46 49 55, .tri 2 17 20 26, .edge 3 14 17, .edge 1 15 17, .edge 16 15 48, .edge 3 28 29, .edge 2 34 35, .edge 2 34 40, .edge 8 40 41, .edge 3 44 53, .edge 6 46 55, .edge 2 50 56, .edge 3 51 53, .singleton 2 15, .singleton 4 19, .singleton 6 26, .singleton 14 28, .singleton 9 46, .singleton 5 51, .singleton 6 56])
                  (.branch 15
                    (.cover 1 [.tri 4 46 49 55, .tri 3 27 28 29, .tri 2 32 35 41, .edge 2 19 20, .edge 2 27 28, .edge 4 32 41, .edge 4 33 34, .edge 2 40 41, .edge 3 44 53, .edge 6 46 55, .edge 2 50 56, .edge 3 51 53, .singleton 3 14, .singleton 2 19, .singleton 8 26, .singleton 12 28, .singleton 12 33, .singleton 8 40, .singleton 9 46, .singleton 5 51, .singleton 6 56])
                    (.cover 1 [.tri 4 46 49 55, .tri 3 27 28 29, .tri 2 17 20 26, .tri 2 32 35 41, .edge 3 14 17, .edge 1 17 26, .edge 4 18 19, .edge 2 27 28, .edge 4 32 41, .edge 4 33 34, .edge 2 40 41, .edge 3 44 53, .edge 6 46 55, .edge 2 48 50, .edge 3 51 53, .singleton 12 18, .singleton 5 26, .singleton 12 28, .singleton 12 33, .singleton 8 40, .singleton 9 46, .singleton 14 48, .singleton 5 51, .singleton 8 56]))))
              (.cover 2 [.tri 6 15 16 17, .tri 6 30 31 32, .tri 4 31 34 40, .tri 4 46 49 55, .tri 3 27 28 29, .tri 2 17 20 26, .tri 1 18 19 20, .tri 2 32 35 41, .tri 1 33 34 35, .tri 2 48 49 50, .tri 4 15 16 17, .tri 4 30 31 32, .tri 3 31 34 40, .tri 2 46 49 55, .tri 3 27 28 29, .tri 1 18 19 20, .edge 28 15 16, .edge 6 18 19, .edge 24 18 30, .edge 4 27 28, .edge 21 28 31, .edge 4 30 33, .edge 1 33 35, .edge 26 33 45, .edge 13 40 41, .edge 6 44 53, .edge 12 45 46, .edge 14 46 55, .edge 2 48 50, .edge 6 51 53, .singleton 6 14, .singleton 16 21, .singleton 14 26, .singleton 3 28, .singleton 1 41, .singleton 6 46, .singleton 28 48, .singleton 10 51, .singleton 16 56])))))
      (.branch 54
        (.cover 1 [.tri 17 16 28 52, .tri 8 39 40 41, .tri 2 15 16 17, .tri 5 12 15 21, .tri 2 31 34 40, .tri 3 29 32 38, .tri 2 17 20 26, .tri 2 33 34 35, .edge 3 13 14, .edge 14 13 46, .edge 2 15 17, .edge 3 15 21, .edge 7 15 39, .edge 3 31 32, .edge 14 33 39, .edge 1 39 52, .edge 3 44 53, .edge 4 46 49, .edge 1 46 52, .edge 3 52 53, .singleton 4 19, .singleton 6 26, .singleton 5 27, .singleton 14 31, .singleton 3 38, .singleton 2 50, .singleton 6 52])
        (.branch 39
          (.cover 1 [.tri 17 13 16 22, .tri 4 46 49 55, .tri 3 27 28 29, .tri 2 17 20 26, .edge 3 12 14, .edge 2 12 21, .edge 2 16 17, .edge 2 17 26, .edge 4 18 19, .edge 6 21 22, .edge 5 22 31, .edge 2 27 28, .edge 12 28 31, .edge 2 31 32, .edge 2 32 35, .edge 2 32 38, .edge 3 44 53, .edge 15 45 46, .edge 4 45 51, .edge 2 50 56, .edge 3 51 53, .edge 6 55 56, .singleton 12 18, .singleton 4 26, .singleton 4 34, .singleton 4 38, .singleton 1 51])
          (.cover 1 [.tri 17 13 16 22, .tri 2 16 28 52, .tri 10 46 52 55, .tri 6 30 31 32, .tri 6 51 52 53, .tri 5 12 15 21, .tri 4 31 34 40, .tri 3 27 28 29, .tri 2 17 20 26, .tri 2 48 49 50, .edge 3 14 17, .edge 1 15 17, .edge 13 15 18, .edge 3 18 19, .edge 3 21 22, .edge 8 22 31, .edge 2 27 28, .edge 1 28 31, .edge 9 28 52, .edge 13 30 33, .edge 2 33 35, .edge 1 33 45, .edge 6 38 41, .edge 2 40 41, .edge 9 45 46, .edge 9 45 48, .edge 2 48 49, .edge 1 51 52, .singleton 1 19, .singleton 6 26, .singleton 4 40, .singleton 3 44, .singleton 3 48, .singleton 1 51, .singleton 8 56]))))
    (.cover 2 [.tri 17 13 16 22, .tri 10 16 28 52, .tri 17 22 31 43, .tri 8 43 46 52, .tri 16 15 39 48, .tri 16 18 30 54, .tri 11 30 33 39, .tri 8 45 48 54, .tri 10 46 52 55, .tri 8 39 40 41, .tri 8 45 51 54, .tri 5 54 55 56, .tri 5 15 16 17, .tri 3 17 23 26, .tri 4 21 22 23, .tri 5 30 31 32, .tri 3 32 38 41, .tri 4 51 52 53, .tri 5 9 12 13, .tri 2 12 15 21, .tri 2 42 45 51, .tri 4 31 34 40, .tri 2 46 49 55, .tri 1 12 13 14, .tri 2 14 17 23, .tri 3 27 28 29, .tri 1 29 32 38, .tri 3 42 43 44, .tri 1 17 20 26, .tri 1 18 19 20, .tri 1 32 35 41, .tri 1 33 34 35, .tri 2 48 49 50, .tri 6 13 16 22, .tri 6 22 31 43, .tri 6 15 39 48, .tri 6 18 30 54, .tri 3 46 52 55, .tri 4 39 40 41, .tri 2 45 51 54, .tri 1 17 23 26, .tri 2 21 22 23, .tri 2 9 12 13, .tri 3 31 34 40, .tri 2 27 28 29, .tri 2 18 19 20, .edge 3 9 13, .edge 8 9 38, .edge 7 15 18, .edge 2 15 21, .edge 4 21 22, .edge 5 27 28, .edge 3 28 31, .edge 11 28 52, .edge 2 32 35, .edge 15 33 39, .edge 5 33 45, .edge 3 42 44, .edge 2 42 45, .edge 11 45 46, .edge 4 46 49, .edge 2 50 56, .edge 8 52 53, .edge 9 54 56, .singleton 16 9, .singleton 3 14, .singleton 5 19, .singleton 2 21, .singleton 11 26, .singleton 1 40, .singleton 2 52, .singleton 6 54])

def fu57FullDualSub_24 : IndepBoundTree :=
  .branch 24
    (.branch 39
      (.branch 54
        (.cover 1 [.edge 5 12 13, .edge 6 17 23, .edge 5 27 28, .edge 6 32 38, .edge 5 42 43, .edge 6 47 53, .singleton 12 13, .singleton 4 19, .singleton 12 28, .singleton 4 34, .singleton 12 43, .singleton 4 49])
        (.cover 1 [.tri 6 47 53 56, .edge 5 12 13, .edge 12 13 22, .edge 6 17 23, .edge 16 22 43, .edge 5 27 28, .edge 6 32 38, .edge 1 42 43, .edge 4 42 51, .edge 4 49 55, .edge 2 55 56, .singleton 4 19, .singleton 12 28, .singleton 4 34, .singleton 4 51, .singleton 4 55]))
      (.branch 54
        (.cover 1 [.tri 6 32 38 41, .edge 5 12 13, .edge 6 17 23, .edge 5 27 28, .edge 12 28 52, .edge 4 34 40, .edge 2 40 41, .edge 5 42 43, .edge 12 43 52, .edge 6 47 53, .singleton 12 13, .singleton 4 19, .singleton 8 36, .singleton 4 40, .singleton 4 49, .singleton 4 52])
        (.cover 1 [.tri 6 32 38 41, .tri 6 47 53 56, .edge 5 12 13, .edge 12 13 22, .edge 6 17 23, .edge 16 22 43, .edge 5 27 28, .edge 12 28 52, .edge 4 34 40, .edge 2 40 41, .edge 1 42 43, .edge 4 42 51, .edge 4 48 49, .edge 4 51 52, .edge 10 52 55, .singleton 4 19, .singleton 8 36, .singleton 4 40, .singleton 12 48, .singleton 2 52, .singleton 2 56])))
    (.branch 39
      (.branch 54
        (.cover 1 [.tri 6 17 23 26, .edge 5 12 13, .edge 12 13 37, .edge 4 19 25, .edge 2 25 26, .edge 5 27 28, .edge 12 28 37, .edge 6 32 38, .edge 5 42 43, .edge 6 47 53, .singleton 8 21, .singleton 4 25, .singleton 4 34, .singleton 4 37, .singleton 12 43, .singleton 4 49])
        (.cover 1 [.tri 6 17 23 26, .tri 6 47 53 56, .edge 5 12 13, .edge 12 13 22, .edge 4 18 19, .edge 8 21 22, .edge 8 22 25, .edge 2 25 26, .edge 5 27 28, .edge 12 28 37, .edge 6 32 38, .edge 5 42 43, .edge 4 49 55, .edge 2 55 56, .singleton 12 18, .singleton 4 34, .singleton 16 37, .singleton 12 43, .singleton 8 51, .singleton 4 55]))
      (.branch 54
        (.cover 1 [.tri 6 17 23 26, .tri 6 32 38 41, .edge 5 12 13, .edge 12 13 37, .edge 4 19 25, .edge 2 25 26, .edge 5 27 28, .edge 12 28 37, .edge 4 33 34, .edge 4 36 37, .edge 2 40 41, .edge 5 42 43, .edge 12 43 52, .edge 6 47 53, .singleton 8 21, .singleton 4 25, .singleton 12 33, .singleton 4 36, .singleton 8 40, .singleton 4 49, .singleton 16 52])
        (.cover 1 [.tri 6 17 23 26, .tri 6 32 38 41, .tri 6 47 53 56, .edge 5 12 13, .edge 12 13 22, .edge 4 18 19, .edge 8 21 22, .edge 8 22 25, .edge 2 25 26, .edge 5 27 28, .edge 12 28 37, .edge 4 33 34, .edge 8 36 37, .edge 8 37 40, .edge 2 40 41, .edge 5 42 43, .edge 12 43 52, .edge 4 48 49, .edge 8 51 52, .edge 8 52 55, .edge 2 55 56, .singleton 12 18, .singleton 12 33, .singleton 12 48])))

def fu57FullDualSub_25 : IndepBoundTree :=
  .branch 39
    (.branch 24
      (.branch 54
        (.cover 1 [.tri 3 27 28 29, .edge 6 16 17, .edge 13 16 28, .edge 1 27 28, .edge 5 42 43, .edge 2 47 50, .edge 4 47 53, .singleton 6 23, .singleton 1 27, .singleton 6 32, .singleton 4 34, .singleton 12 43, .singleton 4 49, .singleton 2 53])
        (.cover 1 [.tri 3 27 28 29, .edge 6 16 17, .edge 13 16 22, .edge 6 22 23, .edge 9 22 43, .edge 2 27 28, .edge 5 42 43, .edge 2 47 50, .edge 4 47 53, .edge 4 49 55, .edge 2 51 53, .singleton 12 28, .singleton 6 32, .singleton 4 34, .singleton 3 43, .singleton 6 51, .singleton 6 55]))
      (.branch 54
        (.branch 37
          (.branch 16
            (.branch 43
              (.branch 21
                (.branch 26
                  (.branch 47
                    (.cover 1 [.edge 3 27 29, .singleton 2 27, .singleton 6 32, .singleton 4 34, .singleton 4 49])
                    (.cover 1 [.edge 3 27 29, .edge 2 49 50, .singleton 2 27, .singleton 6 32, .singleton 4 34, .singleton 2 49, .singleton 6 53]))
                  (.cover 1 [.edge 3 27 29, .edge 2 47 50, .edge 4 47 53, .singleton 2 27, .singleton 6 32, .singleton 4 34, .singleton 4 49, .singleton 2 53]))
                (.cover 1 [.edge 6 23 26, .edge 3 27 29, .edge 2 47 50, .edge 4 47 53, .singleton 2 26, .singleton 2 27, .singleton 6 32, .singleton 4 34, .singleton 4 49, .singleton 2 53]))
              (.cover 1 [.edge 6 21 23, .edge 3 27 29, .edge 2 47 50, .edge 4 47 53, .singleton 2 21, .singleton 8 26, .singleton 2 27, .singleton 6 32, .singleton 4 34, .singleton 5 42, .singleton 4 49, .singleton 2 53]))
            (.cover 1 [.tri 6 17 23 26, .edge 2 25 26, .edge 3 27 29, .edge 5 42 43, .edge 2 47 50, .edge 4 47 53, .singleton 8 21, .singleton 8 25, .singleton 2 27, .singleton 6 32, .singleton 4 34, .singleton 12 43, .singleton 4 49, .singleton 2 53]))
          (.cover 1 [.tri 6 17 23 26, .tri 3 27 28 29, .edge 10 16 25, .edge 9 16 28, .edge 2 27 28, .edge 5 42 43, .edge 2 47 50, .edge 4 47 53, .singleton 8 21, .singleton 2 26, .singleton 3 28, .singleton 6 32, .singleton 4 34, .singleton 12 43, .singleton 4 49, .singleton 2 53]))
        (.cover 1 [.tri 10 16 22 25, .tri 6 17 23 26, .tri 3 27 28 29, .edge 9 16 22, .edge 8 21 22, .edge 1 22 43, .edge 2 27 28, .edge 12 28 37, .edge 5 42 43, .edge 2 47 50, .edge 4 47 53, .edge 4 49 55, .edge 2 51 53, .singleton 2 26, .singleton 6 32, .singleton 4 34, .singleton 16 37, .singleton 11 43, .singleton 6 51, .singleton 6 55])))
    (.branch 24
      (.cover 1 [.tri 17 16 28 52, .tri 6 51 52 53, .tri 2 48 49 50, .edge 2 16 17, .edge 4 17 23, .edge 2 22 23, .edge 17 22 43, .edge 9 22 54, .edge 3 27 29, .edge 2 27 36, .edge 6 32 41, .edge 4 34 40, .edge 2 40 41, .edge 2 42 51, .edge 2 48 49, .edge 12 48 54, .edge 5 52 55, .edge 5 54 55, .singleton 6 36, .singleton 4 40, .singleton 3 42, .singleton 6 47, .singleton 4 54])
      (.branch 54
        (.branch 52
          (.cover 1 [.tri 6 17 23 26, .edge 8 15 21, .edge 2 25 26, .edge 3 27 29, .edge 2 27 36, .edge 6 32 41, .edge 4 33 34, .edge 6 36 37, .edge 10 37 40, .edge 2 47 50, .singleton 11 15, .singleton 8 25, .singleton 12 33, .singleton 12 37, .singleton 2 41, .singleton 5 42, .singleton 4 47, .singleton 4 49])
          (.cover 1 [.tri 6 15 16 17, .tri 3 27 28 29, .edge 13 15 16, .edge 6 21 23, .edge 8 25 26, .edge 2 27 28, .edge 12 28 37, .edge 6 32 41, .edge 4 33 34, .edge 8 36 37, .edge 8 37 40, .edge 2 40 41, .edge 5 42 43, .edge 2 47 50, .edge 4 47 53, .singleton 2 21, .singleton 2 25, .singleton 12 33, .singleton 12 43, .singleton 4 49, .singleton 2 53]))
        (.cover 1 [.tri 17 16 28 52, .tri 2 16 22 25, .tri 6 17 23 26, .tri 6 51 52 53, .tri 2 48 49 50, .edge 8 15 21, .edge 11 15 48, .edge 8 22 25, .edge 17 22 43, .edge 3 27 29, .edge 2 27 36, .edge 6 32 41, .edge 4 33 34, .edge 6 36 37, .edge 10 37 40, .edge 2 42 51, .edge 2 48 49, .edge 5 52 55, .singleton 1 22, .singleton 2 26, .singleton 12 33, .singleton 12 37, .singleton 2 41, .singleton 3 42, .singleton 6 47, .singleton 1 48, .singleton 5 55])))

def fu57FullDualSub_26 : IndepBoundTree :=
  .branch 39
    (.cover 1 [.tri 17 13 16 22, .tri 2 16 22 25, .tri 8 24 25 26, .tri 6 21 22 23, .tri 3 27 28 29, .edge 2 12 21, .edge 3 22 43, .edge 22 24 37, .edge 2 27 28, .edge 6 28 37, .edge 6 32 38, .edge 5 42 43, .edge 2 47 50, .edge 4 47 53, .edge 4 49 55, .edge 2 51 53, .edge 6 51 54, .edge 6 54 55, .singleton 3 12, .singleton 6 17, .singleton 6 28, .singleton 4 34, .singleton 9 43, .singleton 18 54])
    (.branch 24
      (.cover 1 [.tri 17 13 16 22, .tri 2 16 28 52, .tri 6 32 38 41, .tri 6 51 52 53, .tri 3 27 28 29, .tri 2 48 49 50, .edge 6 17 23, .edge 11 22 43, .edge 2 27 28, .edge 10 28 52, .edge 4 34 40, .edge 2 40 41, .edge 5 42 43, .edge 1 43 52, .edge 2 48 49, .edge 12 48 54, .edge 2 51 52, .edge 7 52 55, .edge 3 54 55, .singleton 5 12, .singleton 8 36, .singleton 4 40, .singleton 6 47, .singleton 15 54])
      (.branch 54
        (.cover 1 [.tri 17 16 28 52, .tri 2 15 16 17, .tri 4 17 23 26, .tri 6 32 38 41, .tri 5 12 15 21, .edge 17 13 37, .edge 3 15 21, .edge 2 23 26, .edge 2 25 26, .edge 3 27 29, .edge 2 27 36, .edge 4 33 34, .edge 6 36 37, .edge 5 37 40, .edge 2 40 41, .edge 5 42 43, .edge 11 43 52, .edge 2 47 50, .edge 4 47 53, .singleton 9 15, .singleton 8 25, .singleton 12 33, .singleton 3 40, .singleton 1 43, .singleton 4 49, .singleton 2 53])
        (.cover 1 [.tri 17 13 16 22, .tri 2 16 28 52, .tri 6 17 23 26, .tri 6 32 38 41, .tri 6 51 52 53, .tri 5 12 15 21, .tri 3 27 28 29, .tri 2 48 49 50, .edge 3 15 21, .edge 11 15 48, .edge 10 22 25, .edge 1 22 43, .edge 2 27 28, .edge 10 28 37, .edge 4 33 34, .edge 8 36 37, .edge 10 37 40, .edge 5 42 43, .edge 11 43 52, .edge 2 48 49, .edge 2 51 52, .edge 7 52 55, .singleton 2 26, .singleton 12 33, .singleton 2 41, .singleton 6 47, .singleton 1 48, .singleton 3 55])))

def fu57FullDualSub_27 : IndepBoundTree :=
  .branch 9
    (.branch 24
      (.cover 1 [.tri 17 16 28 52, .tri 8 39 40 41, .tri 8 54 55 56, .tri 6 51 52 53, .tri 2 48 49 50, .edge 2 16 17, .edge 4 17 23, .edge 2 22 23, .edge 17 22 43, .edge 9 22 54, .edge 3 27 29, .edge 2 27 36, .edge 2 34 40, .edge 6 36 39, .edge 14 39 48, .edge 2 39 52, .edge 2 42 51, .edge 2 49 55, .singleton 4 19, .singleton 6 32, .singleton 2 34, .singleton 3 42, .singleton 6 47, .singleton 3 52, .singleton 13 54])
      (.branch 39
        (.cover 1 [.tri 10 16 22 25, .tri 8 54 55 56, .tri 6 17 23 26, .tri 3 27 28 29, .edge 4 16 19, .edge 5 16 22, .edge 16 18 54, .edge 8 21 22, .edge 5 22 43, .edge 2 27 28, .edge 12 28 37, .edge 5 42 43, .edge 2 47 50, .edge 4 47 53, .edge 2 49 55, .edge 2 51 53, .edge 6 51 54, .singleton 2 26, .singleton 6 32, .singleton 4 34, .singleton 16 37, .singleton 7 43, .singleton 2 49])
        (.branch 54
          (.cover 1 [.tri 17 16 28 52, .tri 2 15 16 17, .tri 4 17 23 26, .edge 8 15 21, .edge 4 19 25, .edge 2 23 26, .edge 2 25 26, .edge 3 27 29, .edge 2 27 36, .edge 6 32 41, .edge 4 33 34, .edge 6 36 37, .edge 10 37 40, .edge 5 42 43, .edge 11 43 52, .edge 2 47 50, .edge 4 47 53, .singleton 9 15, .singleton 4 25, .singleton 12 33, .singleton 12 37, .singleton 2 41, .singleton 1 43, .singleton 4 49, .singleton 2 53])
          (.cover 1 [.tri 17 16 28 52, .tri 2 16 22 25, .tri 6 17 23 26, .tri 6 47 53 56, .tri 2 48 49 50, .edge 16 15 18, .edge 3 15 21, .edge 4 19 25, .edge 5 21 22, .edge 4 22 25, .edge 17 22 43, .edge 3 27 29, .edge 2 27 36, .edge 6 32 41, .edge 4 33 34, .edge 6 36 37, .edge 10 37 40, .edge 5 42 51, .edge 2 48 49, .edge 3 51 52, .edge 8 52 55, .edge 2 55 56, .singleton 2 26, .singleton 12 33, .singleton 12 37, .singleton 2 41, .singleton 12 48]))))
    (.branch 24
      (.cover 1 [.tri 17 13 16 22, .tri 2 16 28 52, .tri 8 39 40 41, .tri 8 54 55 56, .tri 6 51 52 53, .tri 3 27 28 29, .tri 2 48 49 50, .edge 6 17 23, .edge 11 22 43, .edge 2 27 28, .edge 10 28 52, .edge 6 32 38, .edge 2 34 40, .edge 8 36 39, .edge 14 39 48, .edge 5 42 43, .edge 1 43 52, .edge 2 49 55, .edge 2 51 52, .singleton 5 12, .singleton 4 19, .singleton 2 34, .singleton 6 47, .singleton 7 52, .singleton 22 54])
      (.cover 1 [.tri 17 13 16 22, .tri 2 16 28 52, .tri 16 15 39 48, .tri 8 39 40 41, .tri 8 54 55 56, .tri 6 17 23 26, .tri 6 36 37 38, .tri 6 51 52 53, .tri 3 12 15 21, .tri 3 27 28 29, .edge 2 12 21, .edge 4 18 19, .edge 12 18 54, .edge 3 21 22, .edge 8 22 25, .edge 2 25 26, .edge 2 27 28, .edge 10 28 37, .edge 4 33 34, .edge 6 33 39, .edge 2 36 37, .edge 2 37 40, .edge 5 42 43, .edge 12 43 52, .edge 2 47 50, .edge 2 49 55, .edge 2 51 52, .singleton 6 32, .singleton 6 33, .singleton 8 37, .singleton 4 47, .singleton 2 49, .singleton 6 52, .singleton 10 54]))

def fu57FullDualSub_28 : IndepBoundTree :=
  .branch 54
    (.branch 39
      (.cover 1 [.tri 3 42 43 44, .edge 5 12 13, .edge 12 13 37, .edge 2 17 20, .edge 4 17 23, .edge 4 19 25, .edge 2 21 23, .edge 6 21 24, .edge 6 24 25, .edge 16 24 37, .edge 6 31 32, .edge 13 31 43, .edge 1 42 43, .singleton 2 24, .singleton 6 38, .singleton 1 42, .singleton 6 47, .singleton 4 49])
      (.branch 24
        (.branch 52
          (.branch 31
            (.branch 13
              (.branch 36
                (.branch 41
                  (.branch 17
                    (.cover 1 [.edge 3 42 44, .singleton 4 19, .singleton 2 42, .singleton 6 47, .singleton 4 49])
                    (.cover 1 [.edge 2 19 20, .edge 3 42 44, .singleton 2 19, .singleton 6 23, .singleton 2 42, .singleton 6 47, .singleton 4 49]))
                  (.cover 1 [.edge 2 17 20, .edge 4 17 23, .edge 3 42 44, .singleton 4 19, .singleton 2 23, .singleton 2 42, .singleton 6 47, .singleton 4 49]))
                (.cover 1 [.edge 2 17 20, .edge 4 17 23, .edge 6 38 41, .edge 3 42 44, .singleton 4 19, .singleton 2 23, .singleton 2 41, .singleton 2 42, .singleton 6 47, .singleton 4 49]))
              (.cover 1 [.edge 2 17 20, .edge 4 17 23, .edge 6 36 38, .edge 3 42 44, .singleton 5 12, .singleton 4 19, .singleton 2 23, .singleton 2 36, .singleton 8 41, .singleton 2 42, .singleton 6 47, .singleton 4 49]))
            (.cover 1 [.tri 6 32 38 41, .edge 5 12 13, .edge 2 17 20, .edge 4 17 23, .edge 2 40 41, .edge 3 42 44, .singleton 12 13, .singleton 4 19, .singleton 2 23, .singleton 8 36, .singleton 8 40, .singleton 2 42, .singleton 6 47, .singleton 4 49]))
          (.cover 1 [.tri 6 32 38 41, .tri 3 42 43 44, .edge 5 12 13, .edge 2 17 20, .edge 4 17 23, .edge 10 31 40, .edge 9 31 43, .edge 2 42 43, .singleton 12 13, .singleton 4 19, .singleton 2 23, .singleton 8 36, .singleton 2 41, .singleton 3 43, .singleton 6 47, .singleton 4 49]))
        (.cover 1 [.tri 10 31 37 40, .tri 6 32 38 41, .tri 3 42 43 44, .edge 5 12 13, .edge 12 13 37, .edge 2 17 20, .edge 4 17 23, .edge 4 19 25, .edge 2 21 23, .edge 6 31 37, .edge 3 31 43, .edge 2 42 43, .edge 9 43 52, .singleton 6 21, .singleton 6 25, .singleton 8 36, .singleton 2 41, .singleton 6 47, .singleton 4 49, .singleton 19 52])))
    (.branch 39
      (.cover 1 [.tri 17 22 31 43, .tri 6 21 22 23, .tri 2 18 19 20, .edge 5 12 13, .edge 5 13 22, .edge 7 13 37, .edge 2 18 19, .edge 12 18 24, .edge 2 21 24, .edge 10 24 25, .edge 6 24 37, .edge 2 31 32, .edge 4 32 38, .edge 2 37 38, .edge 3 42 44, .edge 2 42 51, .edge 6 47 56, .edge 4 49 55, .edge 2 55 56, .singleton 6 17, .singleton 13 37, .singleton 6 51, .singleton 4 55])
      (.branch 24
        (.branch 22
          (.cover 1 [.tri 6 32 38 41, .edge 2 17 20, .edge 8 30 36, .edge 2 40 41, .edge 3 42 44, .edge 2 42 51, .edge 6 47 56, .edge 4 48 49, .edge 6 51 52, .edge 10 52 55, .singleton 5 12, .singleton 4 17, .singleton 4 19, .singleton 11 30, .singleton 8 40, .singleton 12 48, .singleton 12 52, .singleton 2 56])
          (.cover 1 [.tri 6 30 31 32, .tri 3 42 43 44, .edge 5 12 13, .edge 2 17 20, .edge 4 17 23, .edge 13 30 31, .edge 6 36 38, .edge 8 40 41, .edge 2 42 43, .edge 12 43 52, .edge 6 47 56, .edge 4 48 49, .edge 8 51 52, .edge 8 52 55, .edge 2 55 56, .singleton 12 13, .singleton 4 19, .singleton 2 23, .singleton 2 36, .singleton 2 40, .singleton 12 48]))
        (.branch 22
          (.cover 1 [.tri 6 32 38 41, .tri 2 18 19 20, .edge 2 18 19, .edge 12 18 30, .edge 7 30 36, .edge 1 36 37, .edge 10 37 40, .edge 3 42 44, .edge 2 42 51, .edge 6 47 56, .edge 4 48 49, .edge 6 51 52, .edge 10 52 55, .singleton 5 12, .singleton 6 17, .singleton 17 37, .singleton 2 41, .singleton 12 48, .singleton 12 52, .singleton 2 56])
          (.cover 1 [.tri 10 31 37 40, .tri 6 30 31 32, .tri 6 36 37 38, .tri 3 42 43 44, .tri 2 18 19 20, .edge 5 12 13, .edge 12 13 37, .edge 6 17 23, .edge 2 18 19, .edge 12 18 30, .edge 1 30 31, .edge 2 31 43, .edge 2 42 43, .edge 10 43 52, .edge 6 47 56, .edge 4 48 49, .edge 8 51 52, .edge 10 52 55, .singleton 8 21, .singleton 10 25, .singleton 2 36, .singleton 8 41, .singleton 12 48, .singleton 2 56]))))

def fu57FullDualSub_29 : IndepBoundTree :=
  .branch 54
    (.cover 1 [.tri 17 28 31 37, .tri 2 31 37 40, .tri 8 39 40 41, .tri 6 36 37 38, .tri 3 42 43 44, .edge 5 12 13, .edge 3 13 37, .edge 2 17 20, .edge 4 17 23, .edge 4 19 25, .edge 2 21 23, .edge 6 21 24, .edge 6 24 25, .edge 2 27 36, .edge 22 39 52, .edge 2 42 43, .edge 6 43 52, .edge 6 47 53, .singleton 9 13, .singleton 18 24, .singleton 3 27, .singleton 6 32, .singleton 6 43, .singleton 4 49])
    (.branch 39
      (.cover 1 [.tri 17 22 31 43, .tri 2 28 31 37, .tri 6 21 22 23, .tri 6 47 53 56, .tri 2 18 19 20, .edge 5 12 13, .edge 5 13 22, .edge 7 13 37, .edge 2 18 19, .edge 12 18 24, .edge 2 21 24, .edge 10 24 25, .edge 6 24 37, .edge 5 27 28, .edge 10 28 37, .edge 6 32 38, .edge 3 42 44, .edge 2 42 51, .edge 4 49 55, .edge 2 55 56, .singleton 6 17, .singleton 3 37, .singleton 6 51, .singleton 4 55])
      (.cover 2 [.tri 17 22 31 43, .tri 10 28 31 37, .tri 5 31 37 40, .tri 6 21 22 23, .tri 3 30 31 32, .tri 4 32 38 41, .tri 4 36 37 38, .tri 6 47 53 56, .tri 3 51 52 53, .tri 5 27 30 36, .tri 3 42 43 44, .tri 1 44 47 53, .tri 2 18 19 20, .tri 3 22 31 43, .tri 6 21 22 23, .tri 4 32 38 41, .tri 2 47 53 56, .tri 5 27 30 36, .tri 2 42 43 44, .tri 2 18 19 20, .edge 10 12 13, .edge 24 13 22, .edge 4 18 19, .edge 24 18 24, .edge 4 21 24, .edge 20 24 25, .edge 12 24 37, .edge 24 28 37, .edge 1 30 32, .edge 2 30 36, .edge 1 37 40, .edge 8 40 41, .edge 5 42 43, .edge 4 43 52, .edge 3 47 56, .edge 8 48 49, .edge 13 51 52, .edge 20 52 55, .singleton 12 17, .singleton 22 30, .singleton 6 40, .singleton 24 48, .singleton 16 52, .singleton 5 56]))

def fu57FullDualSub_30 : IndepBoundTree :=
  .branch 8
    (.branch 39
      (.cover 1 [.tri 17 22 31 43, .tri 8 24 25 26, .tri 8 54 55 56, .tri 6 21 22 23, .tri 2 18 19 20, .edge 5 12 13, .edge 5 13 22, .edge 7 13 37, .edge 2 18 19, .edge 12 18 24, .edge 2 21 24, .edge 2 24 25, .edge 6 24 37, .edge 2 31 32, .edge 4 32 38, .edge 2 37 38, .edge 3 42 44, .edge 2 42 51, .edge 2 49 55, .edge 6 51 54, .singleton 6 17, .singleton 4 34, .singleton 13 37, .singleton 6 47, .singleton 2 49, .singleton 16 54])
      (.branch 54
        (.cover 1 [.tri 10 31 37 40, .tri 8 24 25 26, .tri 6 32 38 41, .tri 3 42 43 44, .edge 5 12 13, .edge 12 13 37, .edge 2 17 20, .edge 4 17 23, .edge 2 19 25, .edge 2 21 23, .edge 6 21 24, .edge 16 24 33, .edge 4 31 34, .edge 5 31 37, .edge 1 36 37, .edge 2 42 43, .edge 12 43 52, .singleton 2 19, .singleton 7 36, .singleton 2 41, .singleton 6 47, .singleton 4 49, .singleton 16 52])
        (.branch 24
          (.cover 1 [.tri 17 22 31 43, .tri 2 30 31 32, .tri 4 32 38 41, .edge 5 12 13, .edge 11 13 22, .edge 2 17 20, .edge 4 17 23, .edge 8 30 36, .edge 4 34 40, .edge 2 38 41, .edge 2 40 41, .edge 3 42 44, .edge 2 42 51, .edge 6 47 56, .edge 4 48 49, .edge 6 51 52, .edge 10 52 55, .singleton 1 13, .singleton 4 19, .singleton 2 23, .singleton 9 30, .singleton 4 40, .singleton 12 48, .singleton 12 52, .singleton 2 56])
          (.cover 1 [.tri 17 22 31 43, .tri 2 31 37 40, .tri 6 17 23 26, .tri 6 32 38 41, .tri 2 18 19 20, .edge 5 12 13, .edge 11 13 22, .edge 1 13 37, .edge 2 18 19, .edge 12 18 30, .edge 2 25 26, .edge 7 30 33, .edge 4 33 34, .edge 8 36 37, .edge 8 37 40, .edge 3 42 44, .edge 2 42 51, .edge 6 47 56, .edge 4 48 49, .edge 6 51 52, .edge 10 52 55, .singleton 8 21, .singleton 8 25, .singleton 5 33, .singleton 9 37, .singleton 2 41, .singleton 12 48, .singleton 12 52, .singleton 2 56]))))
    (.branch 39
      (.cover 1 [.tri 17 22 31 43, .tri 2 28 31 37, .tri 8 24 25 26, .tri 8 54 55 56, .tri 6 21 22 23, .tri 3 44 47 53, .tri 2 18 19 20, .edge 5 12 13, .edge 5 13 22, .edge 7 13 37, .edge 2 18 19, .edge 12 18 24, .edge 2 21 24, .edge 2 24 25, .edge 6 24 37, .edge 5 27 28, .edge 10 28 37, .edge 6 32 38, .edge 5 42 51, .edge 3 47 53, .edge 2 49 55, .edge 3 51 54, .singleton 6 17, .singleton 4 34, .singleton 3 37, .singleton 2 49, .singleton 19 54])
      (.cover 1 [.tri 17 22 31 43, .tri 2 28 31 37, .tri 16 18 30 54, .tri 8 24 25 26, .tri 8 54 55 56, .tri 6 21 22 23, .tri 6 32 38 41, .tri 6 51 52 53, .tri 3 27 30 36, .edge 5 12 13, .edge 5 13 22, .edge 7 13 37, .edge 2 17 20, .edge 2 19 25, .edge 2 21 24, .edge 16 24 33, .edge 4 24 37, .edge 2 27 28, .edge 13 28 37, .edge 4 34 40, .edge 2 36 37, .edge 2 40 41, .edge 3 42 44, .edge 2 42 51, .edge 4 48 49, .edge 6 48 54, .edge 2 52 55, .singleton 4 17, .singleton 2 19, .singleton 3 36, .singleton 4 40, .singleton 6 47, .singleton 6 48, .singleton 20 52]))

def fu57FullDualSub_31 : IndepBoundTree :=
  .branch 1
    (.branch 9
      (.branch 39
        (.cover 1 [.tri 17 22 31 43, .tri 2 28 31 37, .tri 10 16 22 25, .tri 1 21 22 23, .tri 3 27 28 29, .tri 3 44 47 53, .edge 6 16 17, .edge 3 16 28, .edge 5 21 23, .edge 2 21 24, .edge 26 24 37, .edge 2 27 28, .edge 5 42 51, .edge 2 47 50, .edge 1 47 53, .edge 4 49 55, .edge 2 51 53, .edge 1 51 54, .edge 6 54 55, .singleton 2 20, .singleton 2 24, .singleton 7 28, .singleton 6 32, .singleton 23 54])
        (.cover 2 [.tri 17 16 28 52, .tri 17 22 31 43, .tri 8 28 31 37, .tri 10 16 22 25, .tri 6 31 37 40, .tri 8 15 21 24, .tri 5 15 16 17, .tri 4 21 22 23, .tri 3 30 31 32, .tri 6 51 52 53, .tri 5 27 30 36, .tri 2 27 28 29, .tri 3 42 43 44, .tri 1 44 47 53, .tri 2 48 49 50, .tri 6 16 28 52, .tri 4 22 31 43, .tri 4 15 21 24, .tri 5 51 52 53, .tri 3 27 30 36, .tri 2 42 43 44, .tri 2 48 49 50, .edge 7 15 17, .edge 14 15 24, .edge 8 22 23, .edge 10 22 25, .edge 3 22 43, .edge 34 24 37, .edge 1 28 29, .edge 3 29 32, .edge 6 30 32, .edge 8 30 36, .edge 13 30 54, .edge 8 37 40, .edge 6 40 41, .edge 5 42 43, .edge 4 48 49, .edge 24 48 54, .edge 5 51 52, .edge 17 52 55, .edge 3 54 55, .singleton 4 20, .singleton 10 41, .singleton 11 47, .singleton 20 54]))
      (.branch 39
        (.cover 1 [.tri 17 13 16 22, .tri 11 22 31 43, .tri 8 28 31 37, .tri 3 27 28 29, .tri 3 42 43 44, .edge 5 12 21, .edge 2 16 17, .edge 2 17 20, .edge 2 17 23, .edge 3 21 23, .edge 10 24 25, .edge 20 24 37, .edge 2 27 28, .edge 6 32 38, .edge 2 42 43, .edge 2 47 50, .edge 4 47 53, .edge 4 49 55, .edge 2 51 53, .edge 6 51 54, .edge 6 54 55, .singleton 1 23, .singleton 4 28, .singleton 1 43, .singleton 18 54])
        (.cover 1 [.tri 17 13 16 22, .tri 2 16 28 52, .tri 11 22 31 43, .tri 8 28 31 37, .tri 8 15 21 24, .tri 6 32 38 41, .tri 6 51 52 53, .tri 5 27 30 36, .tri 3 42 43 44, .tri 2 48 49 50, .edge 5 12 15, .edge 6 15 17, .edge 10 24 25, .edge 12 24 37, .edge 3 28 29, .edge 4 28 37, .edge 3 30 36, .edge 11 30 54, .edge 4 37 40, .edge 2 40 41, .edge 2 42 43, .edge 1 43 52, .edge 2 48 49, .edge 12 48 54, .edge 2 51 52, .edge 10 52 55, .singleton 2 20, .singleton 6 23, .singleton 4 40, .singleton 6 47, .singleton 7 52, .singleton 7 54])))
    (.branch 9
      (.cover 1 [.tri 17 16 28 52, .tri 17 22 31 43, .tri 16 15 39 48, .tri 14 30 33 39, .tri 2 16 22 25, .tri 2 31 37 40, .tri 3 15 21 24, .tri 8 24 25 26, .tri 5 21 22 23, .tri 6 51 52 53, .tri 5 27 30 36, .edge 2 17 20, .edge 1 17 23, .edge 4 22 54, .edge 2 24 33, .edge 17 24 37, .edge 3 29 32, .edge 3 32 41, .edge 4 34 40, .edge 3 36 37, .edge 4 37 40, .edge 3 42 44, .edge 2 42 51, .edge 2 47 50, .edge 4 49 55, .edge 5 52 55, .edge 1 54 55, .singleton 3 17, .singleton 2 37, .singleton 5 41, .singleton 4 47, .singleton 25 54])
      (.cover 2 [.tri 17 13 16 22, .tri 10 16 28 52, .tri 17 22 31 43, .tri 10 28 31 37, .tri 16 15 39 48, .tri 16 30 33 39, .tri 5 16 22 25, .tri 5 31 37 40, .tri 8 15 21 24, .tri 7 24 25 26, .tri 8 30 36 39, .tri 7 39 40 41, .tri 3 15 16 17, .tri 4 17 23 26, .tri 4 21 22 23, .tri 3 30 31 32, .tri 4 32 38 41, .tri 4 36 37 38, .tri 6 51 52 53, .tri 2 12 15 21, .tri 2 27 30 36, .tri 1 31 34 40, .tri 3 27 28 29, .tri 1 29 32 38, .tri 3 42 43 44, .tri 1 44 47 53, .tri 2 17 20 26, .tri 2 48 49 50, .tri 3 13 16 22, .tri 2 22 31 43, .tri 9 15 39 48, .tri 4 30 33 39, .tri 3 24 25 26, .tri 2 21 22 23, .tri 3 32 38 41, .tri 5 51 52 53, .tri 2 27 30 36, .tri 2 27 28 29, .tri 2 42 43 44, .tri 2 48 49 50, .edge 8 12 13, .edge 6 13 22, .edge 2 17 20, .edge 1 17 23, .edge 5 24 25, .edge 12 24 33, .edge 25 24 37, .edge 1 27 28, .edge 8 28 37, .edge 1 30 32, .edge 2 30 54, .edge 7 34 40, .edge 5 42 43, .edge 5 43 52, .edge 3 48 49, .edge 1 49 55, .edge 5 51 52, .edge 19 52 55, .singleton 1 23, .singleton 4 37, .singleton 2 41, .singleton 11 47, .singleton 6 52, .singleton 58 54]))

def fu57FullDualSub_32 : IndepBoundTree :=
  .branch 1
    (.branch 8
      (.branch 9
        (.branch 39
          (.cover 1 [.tri 17 22 31 43, .tri 10 16 22 25, .tri 8 54 55 56, .tri 1 21 22 23, .tri 2 18 19 20, .edge 6 16 17, .edge 2 16 19, .edge 14 18 24, .edge 5 21 23, .edge 2 21 24, .edge 14 24 37, .edge 3 29 32, .edge 2 31 32, .edge 3 42 44, .edge 2 42 51, .edge 2 47 50, .edge 2 49 55, .edge 6 51 54, .singleton 1 16, .singleton 1 32, .singleton 14 37, .singleton 4 47, .singleton 2 49, .singleton 16 54])
          (.branch 54
            (.cover 1 [.tri 10 31 37 40, .tri 8 15 21 24, .tri 6 15 16 17, .tri 4 16 19 25, .tri 3 42 43 44, .edge 5 15 16, .edge 4 16 25, .edge 2 24 25, .edge 18 24 37, .edge 3 29 32, .edge 3 31 32, .edge 6 31 43, .edge 2 42 43, .edge 6 43 52, .edge 2 47 50, .singleton 2 20, .singleton 6 23, .singleton 2 24, .singleton 8 36, .singleton 8 41, .singleton 4 47, .singleton 4 49, .singleton 22 52])
            (.cover 2 [.tri 17 22 31 43, .tri 16 15 18 24, .tri 10 16 22 25, .tri 10 31 37 40, .tri 8 15 21 24, .tri 6 15 16 17, .tri 4 21 22 23, .tri 5 30 31 32, .tri 4 16 19 25, .tri 3 42 43 44, .tri 2 18 19 20, .tri 2 47 50 56, .tri 1 48 49 50, .tri 6 22 31 43, .tri 8 15 18 24, .tri 6 16 22 25, .tri 4 21 22 23, .tri 3 42 43 44, .tri 2 18 19 20, .tri 1 47 50 56, .edge 6 16 17, .edge 6 16 22, .edge 4 18 24, .edge 3 22 23, .edge 24 24 37, .edge 6 29 32, .edge 1 30 32, .edge 16 30 36, .edge 10 37 40, .edge 4 42 43, .edge 1 43 52, .edge 9 47 56, .edge 7 48 49, .edge 16 51 52, .edge 20 52 55, .singleton 1 23, .singleton 16 30, .singleton 12 37, .singleton 16 41, .singleton 24 48, .singleton 19 52, .singleton 4 56])))
        (.branch 39
          (.cover 1 [.tri 17 13 16 22, .tri 11 22 31 43, .tri 8 54 55 56, .tri 2 16 19 25, .tri 3 29 32 38, .tri 3 42 43 44, .tri 2 18 19 20, .edge 5 12 21, .edge 6 17 23, .edge 14 18 24, .edge 3 21 24, .edge 8 24 25, .edge 5 24 37, .edge 3 31 32, .edge 5 31 37, .edge 3 37 38, .edge 2 42 43, .edge 2 47 50, .edge 2 49 55, .edge 8 51 54, .singleton 15 37, .singleton 1 43, .singleton 4 47, .singleton 2 49, .singleton 14 54])
          (.cover 1 [.tri 17 13 16 22, .tri 11 22 31 43, .tri 16 15 18 24, .tri 8 31 37 40, .tri 3 15 21 24, .tri 8 54 55 56, .tri 6 32 38 41, .tri 2 16 19 25, .tri 3 42 43 44, .tri 2 48 49 50, .edge 5 12 21, .edge 2 17 20, .edge 4 17 23, .edge 2 19 25, .edge 6 24 25, .edge 5 24 37, .edge 8 30 36, .edge 11 30 54, .edge 2 37 40, .edge 2 42 43, .edge 1 43 52, .edge 2 48 49, .edge 11 48 54, .edge 8 51 52, .edge 2 52 55, .singleton 2 23, .singleton 3 29, .singleton 13 37, .singleton 2 41, .singleton 6 47, .singleton 1 48, .singleton 17 52])))
      (.branch 9
        (.cover 2 [.tri 17 16 28 52, .tri 17 22 31 43, .tri 8 28 31 37, .tri 16 15 18 24, .tri 11 15 39 48, .tri 8 18 30 54, .tri 10 16 22 25, .tri 6 31 37 40, .tri 5 15 21 24, .tri 8 30 36 39, .tri 7 39 40 41, .tri 8 54 55 56, .tri 3 15 16 17, .tri 5 21 22 23, .tri 3 30 31 32, .tri 4 47 53 56, .tri 4 51 52 53, .tri 4 27 30 36, .tri 4 16 19 25, .tri 3 27 28 29, .tri 3 42 43 44, .tri 1 44 47 53, .tri 2 18 19 20, .tri 2 47 50 56, .tri 1 48 49 50, .tri 4 16 28 52, .tri 4 22 31 43, .tri 3 15 18 24, .tri 3 18 30 54, .tri 4 30 36 39, .tri 7 39 40 41, .tri 2 54 55 56, .tri 6 21 22 23, .tri 3 51 52 53, .tri 2 27 28 29, .tri 2 42 43 44, .tri 1 48 49 50, .edge 2 17 20, .edge 1 17 23, .edge 2 19 25, .edge 4 22 25, .edge 8 22 43, .edge 2 22 54, .edge 36 24 37, .edge 1 27 29, .edge 8 30 32, .edge 1 32 41, .edge 1 39 41, .edge 19 39 48, .edge 3 39 52, .edge 5 42 51, .edge 6 49 55, .edge 4 51 52, .edge 4 52 55, .singleton 6 17, .singleton 6 37, .singleton 5 47, .singleton 17 52, .singleton 37 54])
        (.cover 1 [.tri 17 13 16 22, .tri 2 16 28 52, .tri 11 22 31 43, .tri 8 28 31 37, .tri 16 15 18 24, .tri 3 15 39 48, .tri 8 30 36 39, .tri 8 39 40 41, .tri 8 54 55 56, .tri 6 51 52 53, .tri 3 27 28 29, .tri 3 42 43 44, .tri 2 48 49 50, .edge 5 12 21, .edge 2 17 20, .edge 4 17 23, .edge 4 19 25, .edge 2 21 23, .edge 1 21 24, .edge 6 24 25, .edge 7 24 37, .edge 2 27 28, .edge 2 28 37, .edge 6 30 32, .edge 5 30 39, .edge 6 37 38, .edge 2 37 40, .edge 6 39 48, .edge 2 42 43, .edge 1 43 52, .edge 2 48 49, .edge 3 48 54, .edge 2 51 52, .edge 2 52 55, .singleton 3 37, .singleton 6 47, .singleton 15 52, .singleton 19 54])))
    (.branch 8
      (.branch 9
        (.branch 39
          (.cover 1 [.tri 17 22 31 43, .tri 10 16 22 25, .tri 8 54 55 56, .tri 6 17 23 26, .tri 2 18 19 20, .edge 2 16 19, .edge 1 16 22, .edge 14 18 24, .edge 8 21 24, .edge 2 24 26, .edge 6 24 37, .edge 3 29 32, .edge 2 31 32, .edge 3 42 44, .edge 2 42 51, .edge 2 47 50, .edge 2 49 55, .edge 6 51 54, .singleton 6 16, .singleton 1 32, .singleton 4 34, .singleton 22 37, .singleton 4 47, .singleton 2 49, .singleton 16 54])
          (.branch 24
            (.cover 1 [.tri 17 22 31 43, .tri 8 54 55 56, .tri 2 30 31 32, .tri 2 48 49 50, .edge 6 16 17, .edge 4 16 19, .edge 9 16 22, .edge 2 22 23, .edge 3 29 32, .edge 1 30 32, .edge 8 30 36, .edge 8 30 54, .edge 4 34 40, .edge 6 40 41, .edge 3 42 44, .edge 2 42 51, .edge 2 48 49, .edge 12 48 54, .edge 6 51 52, .edge 2 52 55, .singleton 2 20, .singleton 4 23, .singleton 2 41, .singleton 6 47, .singleton 20 52, .singleton 2 54])
            (.cover 1 [.tri 17 22 31 43, .tri 16 18 30 54, .tri 10 16 22 25, .tri 2 31 37 40, .tri 8 54 55 56, .tri 6 15 16 17, .tri 1 21 22 23, .tri 2 48 49 50, .edge 3 15 16, .edge 7 15 21, .edge 3 15 48, .edge 2 19 20, .edge 5 23 26, .edge 3 29 32, .edge 3 30 32, .edge 4 33 34, .edge 8 36 37, .edge 8 37 40, .edge 3 42 44, .edge 2 42 51, .edge 2 48 49, .edge 6 48 54, .edge 6 51 52, .edge 2 52 55, .singleton 2 19, .singleton 3 26, .singleton 12 33, .singleton 10 37, .singleton 8 41, .singleton 6 47, .singleton 3 48, .singleton 20 52])))
        (.branch 39
          (.cover 1 [.tri 17 13 16 22, .tri 11 22 31 43, .tri 8 24 25 26, .tri 8 54 55 56, .tri 2 16 19 25, .tri 3 29 32 38, .tri 3 42 43 44, .tri 2 18 19 20, .edge 5 12 21, .edge 6 17 23, .edge 14 18 24, .edge 3 21 24, .edge 5 24 37, .edge 3 31 32, .edge 4 31 34, .edge 1 31 37, .edge 3 37 38, .edge 2 42 43, .edge 2 47 50, .edge 2 49 55, .edge 8 51 54, .singleton 19 37, .singleton 1 43, .singleton 4 47, .singleton 2 49, .singleton 14 54])
          (.cover 1 [.tri 17 13 16 22, .tri 11 22 31 43, .tri 16 15 18 24, .tri 8 31 37 40, .tri 3 15 21 24, .tri 8 24 25 26, .tri 8 54 55 56, .tri 6 32 38 41, .tri 2 16 19 25, .tri 3 42 43 44, .tri 2 48 49 50, .edge 5 12 21, .edge 2 17 20, .edge 4 17 23, .edge 3 24 33, .edge 13 30 33, .edge 6 30 36, .edge 2 34 40, .edge 2 36 37, .edge 2 42 43, .edge 1 43 52, .edge 2 48 49, .edge 12 48 54, .edge 8 51 52, .edge 2 52 55, .singleton 2 19, .singleton 2 23, .singleton 3 29, .singleton 2 34, .singleton 18 37, .singleton 2 41, .singleton 6 47, .singleton 17 52, .singleton 10 54])))
      (.cover 2 [.tri 17 13 16 22, .tri 10 16 28 52, .tri 17 22 31 43, .tri 10 28 31 37, .tri 16 15 18 24, .tri 11 15 39 48, .tri 8 18 30 54, .tri 15 30 33 39, .tri 5 16 22 25, .tri 5 31 37 40, .tri 5 15 21 24, .tri 7 24 25 26, .tri 7 30 36 39, .tri 7 39 40 41, .tri 8 54 55 56, .tri 3 15 16 17, .tri 4 17 23 26, .tri 4 21 22 23, .tri 3 30 31 32, .tri 4 32 38 41, .tri 4 36 37 38, .tri 4 47 53 56, .tri 4 51 52 53, .tri 5 9 12 13, .tri 1 12 15 21, .tri 2 27 30 36, .tri 1 16 19 25, .tri 1 31 34 40, .tri 3 27 28 29, .tri 1 29 32 38, .tri 3 42 43 44, .tri 1 44 47 53, .tri 2 17 20 26, .tri 1 18 19 20, .tri 2 47 50 56, .tri 1 48 49 50, .tri 2 13 16 22, .tri 2 22 31 43, .tri 2 15 18 24, .tri 3 18 30 54, .tri 3 24 25 26, .tri 5 39 40 41, .tri 2 54 55 56, .tri 4 21 22 23, .tri 3 36 37 38, .tri 3 51 52 53, .tri 4 9 12 13, .tri 2 27 28 29, .tri 2 42 43 44, .tri 1 18 19 20, .tri 1 48 49 50, .edge 6 9 13, .edge 1 18 19, .edge 4 19 25, .edge 2 21 22, .edge 3 22 43, .edge 17 24 33, .edge 10 24 37, .edge 3 27 28, .edge 6 28 37, .edge 2 34 40, .edge 15 39 48, .edge 5 42 43, .edge 2 43 52, .edge 4 48 49, .edge 2 49 55, .edge 9 51 52, .edge 8 52 55, .singleton 19 9, .singleton 3 17, .singleton 4 32, .singleton 5 34, .singleton 18 37, .singleton 5 47, .singleton 20 52, .singleton 39 54]))

def fu57FullDualSub_33 : IndepBoundTree :=
  .branch 24
    (.branch 54
      (.cover 1 [.tri 3 12 13 14, .edge 2 12 13, .edge 12 13 46, .edge 5 27 28, .edge 12 28 52, .edge 2 32 35, .edge 4 32 38, .edge 4 34 40, .edge 2 36 38, .edge 6 36 39, .edge 6 39 40, .edge 16 39 52, .edge 6 46 47, .singleton 6 17, .singleton 4 19, .singleton 2 39, .singleton 1 46, .singleton 6 53])
      (.branch 39
        (.branch 22
          (.branch 46
            (.branch 28
              (.branch 51
                (.branch 56
                  (.branch 32
                    (.cover 1 [.edge 3 12 14, .singleton 2 12, .singleton 6 17, .singleton 4 19, .singleton 4 34])
                    (.cover 1 [.edge 3 12 14, .edge 2 34 35, .singleton 2 12, .singleton 6 17, .singleton 4 19, .singleton 2 34, .singleton 6 38]))
                  (.cover 1 [.edge 3 12 14, .edge 2 32 35, .edge 4 32 38, .singleton 2 12, .singleton 6 17, .singleton 4 19, .singleton 4 34, .singleton 2 38]))
                (.cover 1 [.edge 3 12 14, .edge 2 32 35, .edge 4 32 38, .edge 6 53 56, .singleton 2 12, .singleton 6 17, .singleton 4 19, .singleton 4 34, .singleton 2 38, .singleton 2 56]))
              (.cover 1 [.edge 3 12 14, .edge 2 32 35, .edge 4 32 38, .edge 6 51 53, .singleton 2 12, .singleton 6 17, .singleton 4 19, .singleton 5 27, .singleton 4 34, .singleton 2 38, .singleton 2 51, .singleton 8 56]))
            (.cover 1 [.tri 6 47 53 56, .edge 3 12 14, .edge 5 27 28, .edge 2 32 35, .edge 4 32 38, .edge 2 55 56, .singleton 2 12, .singleton 6 17, .singleton 4 19, .singleton 12 28, .singleton 4 34, .singleton 2 38, .singleton 8 51, .singleton 8 55]))
          (.cover 1 [.tri 6 47 53 56, .tri 3 12 13 14, .edge 2 12 13, .edge 12 13 46, .edge 5 27 28, .edge 2 32 35, .edge 4 32 38, .edge 7 46 55, .edge 2 55 56, .singleton 6 17, .singleton 4 19, .singleton 12 28, .singleton 4 34, .singleton 2 38, .singleton 8 51, .singleton 1 55]))
        (.cover 1 [.tri 10 46 52 55, .tri 6 47 53 56, .tri 3 12 13 14, .edge 2 12 13, .edge 12 13 22, .edge 5 27 28, .edge 12 28 52, .edge 2 32 35, .edge 4 32 38, .edge 4 34 40, .edge 2 36 38, .edge 6 46 52, .singleton 6 17, .singleton 4 19, .singleton 16 22, .singleton 6 36, .singleton 6 40, .singleton 3 46, .singleton 8 51, .singleton 2 56])))
    (.branch 54
      (.cover 1 [.tri 17 13 37 46, .tri 6 36 37 38, .tri 2 33 34 35, .edge 3 12 14, .edge 2 12 21, .edge 6 17 26, .edge 4 19 25, .edge 2 25 26, .edge 5 27 28, .edge 5 28 37, .edge 7 28 52, .edge 2 33 34, .edge 12 33 39, .edge 2 36 39, .edge 10 39 40, .edge 6 39 52, .edge 2 46 47, .edge 4 47 53, .edge 2 52 53, .singleton 6 21, .singleton 4 25, .singleton 6 32, .singleton 13 52])
      (.branch 39
        (.branch 37
          (.cover 1 [.tri 6 47 53 56, .edge 3 12 14, .edge 2 12 21, .edge 6 17 26, .edge 4 18 19, .edge 6 21 22, .edge 10 22 25, .edge 2 32 35, .edge 8 45 51, .edge 2 55 56, .singleton 12 18, .singleton 12 22, .singleton 2 26, .singleton 5 27, .singleton 4 32, .singleton 4 34, .singleton 11 45, .singleton 8 55])
          (.cover 1 [.tri 6 45 46 47, .tri 3 12 13 14, .edge 2 12 13, .edge 12 13 22, .edge 6 17 26, .edge 4 18 19, .edge 8 21 22, .edge 8 22 25, .edge 2 25 26, .edge 5 27 28, .edge 2 32 35, .edge 4 32 38, .edge 13 45 46, .edge 6 51 53, .edge 8 55 56, .singleton 12 18, .singleton 12 28, .singleton 4 34, .singleton 2 38, .singleton 2 51, .singleton 2 55]))
        (.branch 37
          (.cover 1 [.tri 6 47 53 56, .tri 2 33 34 35, .edge 3 12 14, .edge 2 12 21, .edge 6 17 26, .edge 4 18 19, .edge 6 21 22, .edge 10 22 25, .edge 2 33 34, .edge 12 33 45, .edge 7 45 51, .edge 1 51 52, .edge 10 52 55, .singleton 12 18, .singleton 12 22, .singleton 2 26, .singleton 5 27, .singleton 6 32, .singleton 17 52, .singleton 2 56])
          (.cover 1 [.tri 10 46 52 55, .tri 6 45 46 47, .tri 6 51 52 53, .tri 3 12 13 14, .tri 2 33 34 35, .edge 2 12 13, .edge 12 13 22, .edge 6 17 26, .edge 4 18 19, .edge 8 21 22, .edge 8 22 25, .edge 2 25 26, .edge 5 27 28, .edge 12 28 52, .edge 6 32 38, .edge 2 33 34, .edge 12 33 45, .edge 1 45 46, .singleton 12 18, .singleton 8 36, .singleton 10 40, .singleton 2 46, .singleton 2 51, .singleton 8 56]))))

def fu57FullDualSub_34 : IndepBoundTree :=
  .branch 24
    (.cover 1 [.tri 17 43 46 52, .tri 2 46 52 55, .tri 8 54 55 56, .tri 6 51 52 53, .tri 3 12 13 14, .edge 2 12 13, .edge 12 13 22, .edge 6 17 23, .edge 16 22 54, .edge 5 27 28, .edge 3 28 52, .edge 2 32 35, .edge 4 32 38, .edge 4 34 40, .edge 2 36 38, .edge 6 36 39, .edge 6 39 40, .edge 2 42 51, .singleton 4 19, .singleton 9 28, .singleton 18 39, .singleton 3 42, .singleton 6 47, .singleton 6 54])
    (.cover 1 [.tri 17 13 37 46, .tri 2 43 46 52, .tri 8 45 51 54, .tri 8 54 55 56, .tri 6 17 23 26, .tri 6 36 37 38, .tri 2 33 34 35, .edge 3 12 14, .edge 2 12 21, .edge 4 18 19, .edge 12 18 54, .edge 6 21 22, .edge 10 22 25, .edge 12 22 43, .edge 5 27 28, .edge 5 28 37, .edge 7 28 52, .edge 2 33 34, .edge 12 33 39, .edge 2 36 39, .edge 10 39 40, .edge 6 39 52, .edge 3 42 43, .edge 2 42 45, .edge 6 45 47, .edge 2 45 54, .edge 6 52 53, .edge 2 52 55, .singleton 2 26, .singleton 6 32, .singleton 1 45, .singleton 5 52])

def fu57FullDualSub_35 : IndepBoundTree :=
  .branch 0
    (.branch 24
      (.cover 1 [.tri 10 46 52 55, .tri 8 39 40 41, .tri 6 47 53 56, .tri 3 12 13 14, .edge 2 12 13, .edge 12 13 22, .edge 16 22 54, .edge 5 27 28, .edge 12 28 52, .edge 2 32 35, .edge 4 32 38, .edge 2 34 40, .edge 2 36 38, .edge 6 36 39, .edge 16 39 48, .edge 4 46 49, .edge 5 46 52, .edge 1 51 52, .edge 7 51 54, .edge 2 54 56, .singleton 6 17, .singleton 4 19, .singleton 2 34, .singleton 5 54])
      (.branch 54
        (.cover 1 [.tri 17 13 37 46, .tri 8 39 40 41, .tri 6 36 37 38, .tri 2 33 34 35, .edge 3 12 14, .edge 2 12 21, .edge 6 17 26, .edge 4 19 25, .edge 2 25 26, .edge 5 27 28, .edge 5 28 37, .edge 7 28 52, .edge 2 33 34, .edge 12 33 39, .edge 2 36 39, .edge 2 39 40, .edge 6 39 52, .edge 2 46 47, .edge 4 47 53, .edge 2 52 53, .singleton 6 21, .singleton 4 25, .singleton 6 32, .singleton 4 49, .singleton 13 52])
        (.branch 39
          (.cover 1 [.tri 17 13 37 46, .tri 2 45 46 47, .tri 4 47 53 56, .edge 3 12 14, .edge 2 12 21, .edge 6 17 26, .edge 4 18 19, .edge 6 21 22, .edge 10 22 25, .edge 5 27 28, .edge 11 28 37, .edge 2 32 35, .edge 4 32 38, .edge 8 45 51, .edge 4 49 55, .edge 2 53 56, .edge 2 55 56, .singleton 12 18, .singleton 12 22, .singleton 2 26, .singleton 1 28, .singleton 4 34, .singleton 2 38, .singleton 9 45, .singleton 4 55])
          (.cover 1 [.tri 17 13 37 46, .tri 2 46 52 55, .tri 6 32 38 41, .tri 6 47 53 56, .tri 2 33 34 35, .edge 3 12 14, .edge 2 12 21, .edge 6 17 26, .edge 4 18 19, .edge 6 21 22, .edge 10 22 25, .edge 5 27 28, .edge 11 28 37, .edge 1 28 52, .edge 2 33 34, .edge 12 33 45, .edge 2 40 41, .edge 7 45 48, .edge 4 48 49, .edge 8 51 52, .edge 8 52 55, .singleton 12 18, .singleton 12 22, .singleton 2 26, .singleton 8 36, .singleton 8 40, .singleton 5 48, .singleton 9 52, .singleton 2 56]))))
    (.branch 24
      (.cover 1 [.tri 17 43 46 52, .tri 2 46 52 55, .tri 8 39 40 41, .tri 8 54 55 56, .tri 6 51 52 53, .tri 3 12 13 14, .edge 2 12 13, .edge 12 13 22, .edge 6 17 23, .edge 16 22 54, .edge 5 27 28, .edge 3 28 52, .edge 2 32 35, .edge 4 32 38, .edge 2 34 40, .edge 2 36 38, .edge 6 36 39, .edge 16 39 48, .edge 2 42 51, .singleton 4 19, .singleton 9 28, .singleton 2 34, .singleton 3 42, .singleton 6 47, .singleton 4 49, .singleton 6 54])
      (.cover 1 [.tri 17 13 37 46, .tri 2 43 46 52, .tri 16 45 48 54, .tri 8 39 40 41, .tri 3 45 51 54, .tri 8 54 55 56, .tri 6 17 23 26, .tri 6 36 37 38, .tri 5 51 52 53, .tri 2 33 34 35, .edge 3 12 14, .edge 2 12 21, .edge 4 18 19, .edge 3 18 54, .edge 6 21 22, .edge 10 22 25, .edge 12 22 43, .edge 5 27 28, .edge 5 28 37, .edge 7 28 52, .edge 2 33 34, .edge 12 33 39, .edge 2 36 39, .edge 2 39 40, .edge 6 39 52, .edge 3 42 43, .edge 1 47 53, .edge 2 49 55, .singleton 9 18, .singleton 2 26, .singleton 6 32, .singleton 2 42, .singleton 5 47, .singleton 2 49, .singleton 8 52]))

def fu57FullDualSub_36 : IndepBoundTree :=
  .branch 5
    (.branch 11
      (.branch 0
        (.branch 24
          (.cover 1 [.tri 17 13 16 22, .tri 2 16 28 52, .tri 10 46 52 55, .tri 6 51 52 53, .tri 3 27 28 29, .edge 3 12 14, .edge 11 22 54, .edge 2 27 28, .edge 10 28 52, .edge 2 32 35, .edge 4 32 38, .edge 4 34 40, .edge 2 36 38, .edge 6 36 39, .edge 6 39 40, .edge 6 46 47, .edge 2 51 54, .singleton 2 12, .singleton 6 17, .singleton 18 39, .singleton 3 46, .singleton 2 50, .singleton 17 54])
          (.cover 2 [.tri 17 13 16 22, .tri 8 13 37 46, .tri 10 16 28 52, .tri 5 16 22 25, .tri 10 46 52 55, .tri 8 45 51 54, .tri 3 15 16 17, .tri 6 36 37 38, .tri 6 45 46 47, .tri 4 51 52 53, .tri 5 12 15 21, .tri 2 12 13 14, .tri 3 27 28 29, .tri 1 29 32 38, .tri 2 33 34 35, .tri 3 13 16 22, .tri 4 13 37 46, .tri 10 46 52 55, .tri 4 45 51 54, .tri 5 36 37 38, .tri 3 12 15 21, .tri 2 27 28 29, .tri 2 33 34 35, .edge 4 14 17, .edge 5 15 17, .edge 8 15 21, .edge 14 15 39, .edge 15 22 25, .edge 16 22 54, .edge 5 27 28, .edge 14 28 37, .edge 4 33 34, .edge 24 33 39, .edge 5 36 37, .edge 14 37 40, .edge 6 39 40, .edge 16 39 52, .edge 6 45 47, .edge 14 45 54, .edge 6 52 53, .singleton 16 26, .singleton 11 32, .singleton 4 50, .singleton 2 53, .singleton 18 54]))
        (.branch 24
          (.cover 1 [.tri 17 13 16 22, .tri 2 16 28 52, .tri 17 43 46 52, .tri 2 46 52 55, .tri 6 51 52 53, .tri 3 14 17 23, .tri 3 27 28 29, .edge 3 17 23, .edge 11 22 54, .edge 2 27 28, .edge 1 28 52, .edge 2 32 35, .edge 4 32 38, .edge 4 34 40, .edge 2 36 38, .edge 6 36 39, .edge 6 39 40, .edge 2 42 51, .edge 2 47 50, .edge 8 54 55, .singleton 5 12, .singleton 9 28, .singleton 18 39, .singleton 3 42, .singleton 4 47, .singleton 11 54])
          (.cover 1 [.tri 17 13 16 22, .tri 2 16 28 52, .tri 17 43 46 52, .tri 2 46 52 55, .tri 8 45 51 54, .tri 6 17 23 26, .tri 6 36 37 38, .tri 5 12 15 21, .tri 3 27 28 29, .tri 2 33 34 35, .edge 3 15 21, .edge 11 15 39, .edge 10 22 25, .edge 1 22 54, .edge 2 27 28, .edge 10 28 37, .edge 2 33 34, .edge 12 33 39, .edge 2 36 37, .edge 10 37 40, .edge 7 39 52, .edge 5 42 45, .edge 6 45 47, .edge 8 54 55, .singleton 3 14, .singleton 2 26, .singleton 6 32, .singleton 2 50, .singleton 6 53, .singleton 13 54])))
      (.cover 2 [.tri 17 13 16 22, .tri 8 13 37 46, .tri 10 16 28 52, .tri 15 43 46 52, .tri 16 15 18 24, .tri 16 24 33 45, .tri 5 16 22 25, .tri 7 46 52 55, .tri 8 15 21 24, .tri 7 24 25 26, .tri 8 45 51 54, .tri 6 54 55 56, .tri 3 15 16 17, .tri 4 17 23 26, .tri 4 21 22 23, .tri 6 36 37 38, .tri 4 45 46 47, .tri 4 47 53 56, .tri 4 51 52 53, .tri 5 0 42 43, .tri 2 12 15 21, .tri 2 42 45 51, .tri 1 16 19 25, .tri 3 12 13 14, .tri 1 14 17 23, .tri 3 27 28 29, .tri 1 29 32 38, .tri 2 33 34 35, .tri 2 47 50 56, .tri 2 13 16 22, .tri 4 13 37 46, .tri 9 15 18 24, .tri 4 24 33 45, .tri 2 45 51 54, .tri 4 54 55 56, .tri 3 17 23 26, .tri 5 36 37 38, .tri 3 0 42 43, .tri 2 27 28 29, .tri 2 33 34 35, .edge 11 0 43, .edge 2 12 14, .edge 2 12 21, .edge 1 17 26, .edge 7 18 19, .edge 7 22 25, .edge 21 22 54, .edge 5 27 28, .edge 14 28 37, .edge 4 33 34, .edge 4 33 39, .edge 5 36 37, .edge 14 37 40, .edge 6 39 40, .edge 20 39 52, .edge 2 45 47, .edge 3 54 55, .singleton 15 0, .singleton 1 12, .singleton 1 26, .singleton 11 32, .singleton 30 39, .singleton 2 50, .singleton 4 53, .singleton 16 54]))
    (.branch 11
      (.branch 0
        (.branch 9
          (.branch 24
            (.cover 1 [.tri 17 16 28 52, .tri 10 46 52 55, .tri 8 39 40 41, .tri 1 51 52 53, .tri 2 48 49 50, .edge 3 14 17, .edge 2 16 17, .edge 28 22 54, .edge 3 27 29, .edge 2 27 36, .edge 2 32 35, .edge 2 34 40, .edge 6 36 39, .edge 14 39 48, .edge 6 46 47, .edge 2 46 49, .edge 5 51 53, .edge 2 51 54, .singleton 1 17, .singleton 4 32, .singleton 2 34, .singleton 2 39, .singleton 1 46])
            (.cover 2 [.tri 17 16 28 52, .tri 16 15 39 48, .tri 8 45 48 54, .tri 10 16 22 25, .tri 10 46 52 55, .tri 8 39 40 41, .tri 8 45 51 54, .tri 5 15 16 17, .tri 6 45 46 47, .tri 4 51 52 53, .tri 4 46 49 55, .tri 3 27 28 29, .tri 2 32 35 41, .tri 1 33 34 35, .tri 2 48 49 50, .tri 6 16 28 52, .tri 6 15 39 48, .tri 6 46 52 55, .tri 6 39 40 41, .tri 4 45 51 54, .tri 6 45 46 47, .tri 3 27 28 29, .tri 1 33 34 35, .edge 6 14 17, .edge 1 15 17, .edge 10 15 21, .edge 6 21 22, .edge 10 22 25, .edge 30 22 54, .edge 4 27 28, .edge 1 28 37, .edge 6 33 34, .edge 24 33 39, .edge 16 36 37, .edge 6 37 40, .edge 6 37 46, .edge 6 45 54, .edge 2 49 50, .edge 8 52 53, .singleton 16 26, .singleton 10 32, .singleton 27 37, .singleton 5 52, .singleton 4 54]))
          (.cover 2 [.tri 17 13 16 22, .tri 8 13 37 46, .tri 10 16 28 52, .tri 16 15 39 48, .tri 16 24 33 45, .tri 8 45 48 54, .tri 5 16 22 25, .tri 10 46 52 55, .tri 8 15 21 24, .tri 7 24 25 26, .tri 8 39 40 41, .tri 7 45 51 54, .tri 3 15 16 17, .tri 4 32 38 41, .tri 4 36 37 38, .tri 3 45 46 47, .tri 4 51 52 53, .tri 4 12 15 21, .tri 4 46 49 55, .tri 3 12 13 14, .tri 3 27 28 29, .tri 1 29 32 38, .tri 2 32 35 41, .tri 1 33 34 35, .tri 2 48 49 50, .tri 3 13 16 22, .tri 3 13 37 46, .tri 6 15 39 48, .tri 4 24 33 45, .tri 6 46 52 55, .tri 1 15 21 24, .tri 8 24 25 26, .tri 2 39 40 41, .tri 3 36 37 38, .tri 5 51 52 53, .tri 2 27 28 29, .tri 1 33 34 35, .edge 3 12 14, .edge 1 17 26, .edge 3 21 22, .edge 28 22 54, .edge 10 24 33, .edge 6 24 37, .edge 5 27 28, .edge 14 28 37, .edge 6 34 40, .edge 9 36 37, .edge 4 37 40, .edge 4 37 46, .edge 21 39 52, .edge 2 47 50, .edge 3 47 53, .singleton 8 17, .singleton 5 32, .singleton 1 37, .singleton 7 39, .singleton 4 47, .singleton 2 49, .singleton 17 54]))
        (.branch 9
          (.cover 1 [.tri 17 16 28 52, .tri 11 43 46 52, .tri 16 15 39 48, .tri 16 24 33 45, .tri 2 16 22 25, .tri 3 15 21 24, .tri 8 24 25 26, .tri 8 39 40 41, .tri 3 45 51 54, .tri 5 21 22 23, .tri 4 46 49 55, .tri 1 14 17 23, .edge 2 14 17, .edge 6 22 43, .edge 15 22 54, .edge 3 24 37, .edge 3 27 29, .edge 2 27 36, .edge 2 32 35, .edge 2 34 40, .edge 6 36 37, .edge 4 37 46, .edge 5 42 51, .edge 2 47 50, .edge 4 47 53, .edge 6 54 55, .singleton 3 17, .singleton 4 32, .singleton 2 34, .singleton 15 37, .singleton 6 39, .singleton 2 53, .singleton 6 54])
          (.cover 1 [.tri 17 13 16 22, .tri 2 16 28 52, .tri 17 43 46 52, .tri 16 15 39 48, .tri 16 24 33 45, .tri 2 46 52 55, .tri 3 15 21 24, .tri 8 24 25 26, .tri 8 39 40 41, .tri 3 45 51 54, .tri 5 21 22 23, .tri 6 36 37 38, .tri 5 51 52 53, .tri 1 14 17 23, .tri 3 27 28 29, .edge 2 12 14, .edge 2 22 25, .edge 4 22 54, .edge 3 24 37, .edge 2 27 28, .edge 10 28 37, .edge 2 32 35, .edge 2 34 40, .edge 2 36 37, .edge 2 39 52, .edge 2 47 50, .edge 1 47 53, .edge 4 49 55, .edge 4 54 55, .singleton 3 12, .singleton 5 17, .singleton 4 32, .singleton 2 34, .singleton 7 37, .singleton 4 39, .singleton 5 42, .singleton 3 47, .singleton 19 54])))
      (.cover 2 [.tri 17 13 16 22, .tri 8 13 37 46, .tri 10 16 28 52, .tri 15 43 46 52, .tri 16 15 18 24, .tri 11 15 39 48, .tri 16 24 33 45, .tri 10 45 48 54, .tri 5 16 22 25, .tri 7 46 52 55, .tri 5 15 21 24, .tri 7 24 25 26, .tri 8 39 40 41, .tri 6 45 51 54, .tri 6 54 55 56, .tri 3 15 16 17, .tri 4 17 23 26, .tri 4 21 22 23, .tri 4 32 38 41, .tri 4 36 37 38, .tri 3 45 46 47, .tri 4 47 53 56, .tri 4 51 52 53, .tri 5 0 42 43, .tri 4 9 12 13, .tri 1 12 15 21, .tri 1 42 45 51, .tri 1 16 19 25, .tri 2 46 49 55, .tri 2 12 13 14, .tri 2 14 17 23, .tri 3 27 28 29, .tri 1 29 32 38, .tri 2 32 35 41, .tri 1 33 34 35, .tri 2 47 50 56, .tri 1 48 49 50, .tri 2 13 16 22, .tri 1 13 37 46, .tri 2 43 46 52, .tri 2 15 18 24, .tri 2 24 33 45, .tri 5 24 25 26, .tri 2 39 40 41, .tri 4 54 55 56, .tri 2 21 22 23, .tri 3 36 37 38, .tri 4 51 52 53, .tri 4 0 42 43, .tri 2 27 28 29, .tri 1 33 34 35, .tri 1 48 49 50, .edge 8 0 43, .edge 3 9 12, .edge 2 14 17, .edge 7 18 19, .edge 7 18 24, .edge 4 21 22, .edge 2 22 25, .edge 20 22 54, .edge 5 27 28, .edge 14 28 37, .edge 6 33 34, .edge 6 33 39, .edge 9 36 37, .edge 10 37 40, .edge 9 39 48, .edge 14 39 52, .edge 1 49 55, .edge 1 51 54, .singleton 17 0, .singleton 27 9, .singleton 1 17, .singleton 5 32, .singleton 7 37, .singleton 10 39, .singleton 3 47, .singleton 3 49, .singleton 13 54]))

def fu57FullDualSub_37 : IndepBoundTree :=
  .branch 1
    (.branch 5
      (.branch 8
        (.branch 54
          (.cover 1 [.tri 17 13 37 46, .tri 2 43 46 52, .tri 10 31 37 40, .tri 1 36 37 38, .tri 3 14 17 23, .tri 3 42 43 44, .edge 5 12 21, .edge 2 17 20, .edge 1 17 23, .edge 4 19 25, .edge 2 21 23, .edge 1 21 24, .edge 6 24 25, .edge 6 31 32, .edge 3 31 43, .edge 5 36 38, .edge 2 36 39, .edge 26 39 52, .edge 2 42 43, .singleton 23 24, .singleton 2 35, .singleton 2 39, .singleton 7 43, .singleton 6 47])
          (.cover 2 [.tri 17 13 37 46, .tri 17 22 31 43, .tri 8 43 46 52, .tri 10 31 37 40, .tri 6 46 52 55, .tri 8 30 36 39, .tri 6 21 22 23, .tri 5 30 31 32, .tri 4 36 37 38, .tri 3 45 46 47, .tri 5 42 45 51, .tri 3 12 13 14, .tri 1 14 17 23, .tri 2 42 43 44, .tri 2 18 19 20, .tri 4 13 37 46, .tri 6 22 31 43, .tri 4 30 36 39, .tri 5 21 22 23, .tri 3 42 45 51, .tri 2 12 13 14, .tri 2 18 19 20, .edge 5 12 13, .edge 3 13 22, .edge 4 18 19, .edge 24 18 24, .edge 5 21 22, .edge 14 22 25, .edge 6 24 25, .edge 21 24 37, .edge 9 24 45, .edge 7 30 32, .edge 14 30 39, .edge 10 39 40, .edge 24 39 52, .edge 1 43 44, .edge 3 44 47, .edge 6 45 47, .edge 8 45 51, .edge 14 52 55, .singleton 11 17, .singleton 4 35, .singleton 8 38, .singleton 4 45, .singleton 4 52, .singleton 16 56]))
        (.cover 1 [.tri 17 13 37 46, .tri 17 22 31 43, .tri 2 28 31 37, .tri 16 18 30 54, .tri 2 46 52 55, .tri 3 30 36 39, .tri 8 45 51 54, .tri 6 54 55 56, .tri 6 21 22 23, .tri 5 36 37 38, .tri 2 47 53 56, .tri 3 44 47 53, .edge 3 12 14, .edge 2 12 21, .edge 2 17 20, .edge 4 19 25, .edge 5 22 25, .edge 1 24 25, .edge 4 24 37, .edge 11 24 45, .edge 5 27 28, .edge 10 28 52, .edge 2 32 35, .edge 1 32 38, .edge 10 39 40, .edge 16 39 52, .edge 1 47 53, .singleton 4 17, .singleton 14 24, .singleton 3 32, .singleton 1 39, .singleton 5 42, .singleton 2 55]))
      (.cover 2 [.tri 17 13 37 46, .tri 17 22 31 43, .tri 10 28 31 37, .tri 8 43 46 52, .tri 16 18 30 54, .tri 16 45 48 54, .tri 5 31 37 40, .tri 6 46 52 55, .tri 8 30 36 39, .tri 7 39 40 41, .tri 8 45 51 54, .tri 7 54 55 56, .tri 6 21 22 23, .tri 3 30 31 32, .tri 4 32 38 41, .tri 4 36 37 38, .tri 3 45 46 47, .tri 4 47 53 56, .tri 4 51 52 53, .tri 5 8 27 28, .tri 2 27 30 36, .tri 2 42 45 51, .tri 2 46 49 55, .tri 3 12 13 14, .tri 1 14 17 23, .tri 3 42 43 44, .tri 1 44 47 53, .tri 2 18 19 20, .tri 2 32 35 41, .tri 2 13 37 46, .tri 3 22 31 43, .tri 9 18 30 54, .tri 4 45 48 54, .tri 3 39 40 41, .tri 5 21 22 23, .tri 2 36 37 38, .tri 3 47 53 56, .tri 3 8 27 28, .tri 2 42 45 51, .tri 2 12 13 14, .tri 2 42 43 44, .tri 2 18 19 20, .edge 16 8 28, .edge 5 12 13, .edge 5 13 22, .edge 3 18 19, .edge 1 19 25, .edge 5 21 22, .edge 15 22 25, .edge 4 24 25, .edge 16 24 37, .edge 3 24 45, .edge 2 32 35, .edge 1 32 38, .edge 5 39 40, .edge 12 39 48, .edge 25 39 52, .edge 1 42 43, .edge 1 47 56, .edge 5 49 55, .singleton 10 8, .singleton 11 17, .singleton 37 24, .singleton 1 38, .singleton 1 49, .singleton 13 52, .singleton 1 56]))
    (.branch 5
      (.cover 1 [.tri 17 13 37 46, .tri 17 22 31 43, .tri 2 28 31 37, .tri 16 18 30 54, .tri 16 24 33 45, .tri 2 46 52 55, .tri 8 24 25 26, .tri 3 30 36 39, .tri 3 45 51 54, .tri 8 54 55 56, .tri 6 21 22 23, .tri 5 36 37 38, .tri 5 51 52 53, .tri 5 8 27 28, .tri 1 44 47 53, .edge 5 0 42, .edge 10 8 28, .edge 3 12 14, .edge 2 12 21, .edge 2 17 20, .edge 2 19 25, .edge 3 22 54, .edge 4 24 37, .edge 2 32 35, .edge 1 32 38, .edge 4 34 40, .edge 6 39 40, .edge 21 39 52, .edge 2 44 47, .singleton 12 0, .singleton 2 8, .singleton 4 17, .singleton 2 19, .singleton 2 22, .singleton 2 24, .singleton 3 32, .singleton 3 47])
      (.cover 2 [.tri 17 13 37 46, .tri 17 22 31 43, .tri 10 28 31 37, .tri 8 43 46 52, .tri 16 18 30 54, .tri 16 24 33 45, .tri 8 30 33 39, .tri 11 45 48 54, .tri 5 31 37 40, .tri 6 46 52 55, .tri 8 24 25 26, .tri 7 30 36 39, .tri 7 39 40 41, .tri 5 45 51 54, .tri 7 54 55 56, .tri 4 17 23 26, .tri 4 21 22 23, .tri 3 30 31 32, .tri 4 32 38 41, .tri 4 36 37 38, .tri 3 45 46 47, .tri 4 47 53 56, .tri 4 51 52 53, .tri 4 0 42 43, .tri 5 8 27 28, .tri 2 27 30 36, .tri 1 42 45 51, .tri 1 31 34 40, .tri 2 46 49 55, .tri 3 12 13 14, .tri 1 14 17 23, .tri 2 42 43 44, .tri 2 44 47 53, .tri 2 17 20 26, .tri 1 18 19 20, .tri 2 32 35 41, .tri 1 33 34 35, .tri 2 13 37 46, .tri 2 22 31 43, .tri 2 18 30 54, .tri 2 24 33 45, .tri 2 24 25 26, .tri 3 39 40 41, .tri 5 54 55 56, .tri 3 21 22 23, .tri 3 36 37 38, .tri 2 51 52 53, .tri 1 0 42 43, .tri 3 8 27 28, .tri 2 12 13 14, .tri 1 18 19 20, .tri 1 33 34 35, .edge 2 0 42, .edge 16 8 28, .edge 5 12 13, .edge 5 13 22, .edge 6 18 19, .edge 6 18 24, .edge 9 21 22, .edge 10 22 25, .edge 6 22 54, .edge 4 24 33, .edge 15 24 37, .edge 1 32 38, .edge 4 34 40, .edge 21 39 48, .edge 14 39 52, .edge 2 44 47, .edge 4 51 52, .singleton 27 0, .singleton 10 8, .singleton 5 17, .singleton 7 24, .singleton 2 32, .singleton 1 34, .singleton 1 47, .singleton 6 49, .singleton 18 52, .singleton 8 54]))

def fu57FullDualSub_38A : List CoverItem :=
  [.tri 19 13 16 22, .tri 9 13 37 46, .tri 10 16 28 52, .tri 19 22 31 43, .tri 10 28 31 37, .tri 9 43 46 52, .tri 18 15 18 24, .tri 11 15 39 48, .tri 9 18 30 54, .tri 18 24 33 45, .tri 9 30 33 39, .tri 10 45 48 54, .tri 5 16 22 25, .tri 5 31 37 40, .tri 13 46 52 55, .tri 5 15 21 24, .tri 11 24 25 26, .tri 10 30 36 39, .tri 11 39 40 41, .tri 6 45 51 54, .tri 5 54 55 56, .tri 3 15 16 17, .tri 4 17 23 26, .tri 6 21 22 23, .tri 3 30 31 32, .tri 4 32 38 41, .tri 4 36 37 38, .tri 3 45 46 47, .tri 6 47 53 56, .tri 4 51 52 53, .tri 4 0 42 43, .tri 7 8 27 28, .tri 4 9 12 13, .tri 1 12 15 21, .tri 2 27 30 36, .tri 1 42 45 51, .tri 4 1 33 34, .tri 5 5 48 49, .tri 4 11 18 19, .tri 1 16 19 25, .tri 1 31 34 40, .tri 2 46 49 55]

def fu57FullDualSub_38B : List CoverItem :=
  [.tri 2 12 13 14, .tri 2 14 17 23, .tri 1 27 28 29, .tri 4 29 32 38, .tri 2 42 43 44, .tri 2 44 47 53, .tri 1 17 20 26, .tri 1 18 19 20, .tri 1 32 35 41, .tri 1 33 34 35, .tri 1 47 50 56, .tri 1 48 49 50, .edge 30 0 1, .edge 2 1 34, .edge 30 5 9, .edge 1 5 48, .edge 27 8 11, .edge 2 11 19, .edge 3 11 56, .edge 2 12 14, .edge 1 12 21, .edge 2 17 20, .edge 3 21 22, .edge 3 22 25, .edge 1 22 54, .edge 8 24 37, .edge 1 28 29, .edge 5 28 37, .edge 5 30 39, .edge 3 37 40, .edge 2 37 46, .edge 4 39 48, .edge 10 39 52, .edge 2 42 44, .edge 1 42 51, .edge 1 50 56, .edge 4 51 52, .singleton 2 35, .singleton 10 37, .singleton 1 50, .singleton 6 52, .singleton 29 54]

def fu57FullDualSub_38 : IndepBoundTree :=
  .cover 2 (fu57FullDualSub_38A ++ fu57FullDualSub_38B)

def fu57FullDualTree : IndepBoundTree :=
  .branch 3
    (.branch 10
      (.branch 5
        (fu57FullDualSub_0)
        (fu57FullDualSub_1))
      (.branch 5
        (fu57FullDualSub_2)
        (.branch 11
          (.branch 9
            (fu57FullDualSub_3)
            (fu57FullDualSub_4))
          (fu57FullDualSub_5))))
    (.branch 6
      (.branch 4
        (.branch 11
          (fu57FullDualSub_6)
          (fu57FullDualSub_7))
        (.branch 1
          (.branch 11
            (fu57FullDualSub_8)
            (.branch 8
              (.branch 39
                (fu57FullDualSub_9)
                (fu57FullDualSub_10))
              (fu57FullDualSub_11)))
          (.branch 11
            (fu57FullDualSub_12)
            (.branch 0
              (fu57FullDualSub_13)
              (fu57FullDualSub_14)))))
      (.branch 7
        (.branch 2
          (.branch 1
            (.branch 9
              (fu57FullDualSub_15)
              (fu57FullDualSub_16))
            (.branch 9
              (fu57FullDualSub_17)
              (fu57FullDualSub_18)))
          (.branch 1
            (fu57FullDualSub_19)
            (.branch 5
              (.branch 0
                (.branch 54
                  (fu57FullDualSub_20)
                  (fu57FullDualSub_21))
                (fu57FullDualSub_22))
              (fu57FullDualSub_23))))
        (.branch 2
          (.branch 4
            (.branch 10
              (fu57FullDualSub_24)
              (.branch 11
                (.branch 9
                  (fu57FullDualSub_25)
                  (fu57FullDualSub_26))
                (fu57FullDualSub_27)))
            (.branch 10
              (.branch 1
                (.branch 8
                  (fu57FullDualSub_28)
                  (fu57FullDualSub_29))
                (fu57FullDualSub_30))
              (.branch 11
                (fu57FullDualSub_31)
                (fu57FullDualSub_32))))
          (.branch 4
            (.branch 10
              (.branch 5
                (.branch 0
                  (fu57FullDualSub_33)
                  (fu57FullDualSub_34))
                (fu57FullDualSub_35))
              (fu57FullDualSub_36))
            (.branch 10
              (fu57FullDualSub_37)
              (fu57FullDualSub_38))))))

theorem check_fu57FullDualSub_0 :
    checkIndepBound (adjListBool fu57FullNbrs) fu57FullWeights [8, 12, 13, 14, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 30, 31, 32, 33, 34, 35, 36, 37, 38, 42, 43, 44, 45, 46, 47, 53, 54, 55, 56] 145 fu57FullDualSub_0 = true := by
  decide

theorem check_fu57FullDualSub_1 :
    checkIndepBound (adjListBool fu57FullNbrs) fu57FullWeights [8, 12, 13, 14, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 30, 31, 32, 33, 34, 35, 36, 37, 38, 41, 42, 43, 44, 45, 46, 47, 48, 49, 53, 54, 55, 56] 163 fu57FullDualSub_1 = true := by
  decide

theorem check_fu57FullDualSub_2 :
    checkIndepBound (adjListBool fu57FullNbrs) fu57FullWeights [8, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 42, 43, 44, 45, 46, 47, 50, 53, 54, 55, 56] 174 fu57FullDualSub_2 = true := by
  decide

theorem check_fu57FullDualSub_3 :
    checkIndepBound (adjListBool fu57FullNbrs) fu57FullWeights [14, 15, 16, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 53, 54, 55] 157 fu57FullDualSub_3 = true := by
  decide

theorem check_fu57FullDualSub_4 :
    checkIndepBound (adjListBool fu57FullNbrs) fu57FullWeights [12, 13, 14, 15, 16, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 53, 54, 55] 174 fu57FullDualSub_4 = true := by
  decide

theorem check_fu57FullDualSub_5 :
    checkIndepBound (adjListBool fu57FullNbrs) fu57FullWeights [8, 9, 12, 13, 14, 15, 16, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 53, 54, 55, 56] 192 fu57FullDualSub_5 = true := by
  decide

theorem check_fu57FullDualSub_6 :
    checkIndepBound (adjListBool fu57FullNbrs) fu57FullWeights [0, 12, 13, 14, 15, 16, 17, 23, 24, 25, 26, 27, 28, 29, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 45, 46, 47, 48, 49, 50, 51, 52, 53] 145 fu57FullDualSub_6 = true := by
  decide

theorem check_fu57FullDualSub_7 :
    checkIndepBound (adjListBool fu57FullNbrs) fu57FullWeights [0, 12, 13, 14, 15, 16, 17, 18, 19, 23, 24, 25, 26, 27, 28, 29, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 45, 46, 47, 48, 49, 50, 51, 52, 53, 56] 163 fu57FullDualSub_7 = true := by
  decide

theorem check_fu57FullDualSub_8 :
    checkIndepBound (adjListBool fu57FullNbrs) fu57FullWeights [12, 13, 14, 15, 16, 17, 20, 23, 24, 25, 27, 28, 29, 30, 31, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53] 156 fu57FullDualSub_8 = true := by
  decide

theorem check_fu57FullDualSub_9 :
    checkIndepBound (adjListBool fu57FullNbrs) fu57FullWeights [12, 13, 14, 16, 17, 18, 19, 20, 23, 24, 25, 29, 31, 35, 37, 38, 42, 43, 44, 45, 46, 47, 49, 50, 51, 56] 127 fu57FullDualSub_9 = true := by
  decide

theorem check_fu57FullDualSub_10 :
    checkIndepBound (adjListBool fu57FullNbrs) fu57FullWeights [12, 13, 14, 15, 16, 17, 18, 19, 20, 23, 24, 25, 29, 30, 31, 35, 36, 37, 38, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 56] 157 fu57FullDualSub_10 = true := by
  decide

theorem check_fu57FullDualSub_11 :
    checkIndepBound (adjListBool fu57FullNbrs) fu57FullWeights [12, 13, 14, 15, 16, 17, 18, 19, 20, 23, 24, 25, 27, 28, 29, 30, 31, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 56] 174 fu57FullDualSub_11 = true := by
  decide

theorem check_fu57FullDualSub_12 :
    checkIndepBound (adjListBool fu57FullNbrs) fu57FullWeights [0, 12, 13, 14, 15, 16, 17, 20, 23, 24, 25, 26, 27, 28, 29, 30, 31, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53] 174 fu57FullDualSub_12 = true := by
  decide

theorem check_fu57FullDualSub_13 :
    checkIndepBound (adjListBool fu57FullNbrs) fu57FullWeights [8, 12, 13, 14, 15, 16, 17, 18, 19, 20, 24, 25, 26, 27, 28, 29, 30, 31, 33, 34, 35, 36, 37, 38, 39, 40, 41, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 56] 175 fu57FullDualSub_13 = true := by
  decide

theorem check_fu57FullDualSub_14 :
    checkIndepBound (adjListBool fu57FullNbrs) fu57FullWeights [8, 12, 13, 14, 15, 16, 17, 18, 19, 20, 23, 24, 25, 26, 27, 28, 29, 30, 31, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 56] 192 fu57FullDualSub_14 = true := by
  decide

theorem check_fu57FullDualSub_15 :
    checkIndepBound (adjListBool fu57FullNbrs) fu57FullWeights [15, 16, 17, 18, 19, 20, 21, 22, 23, 27, 28, 29, 30, 31, 32, 39, 40, 41, 42, 43, 44, 48, 49, 50, 51, 52, 53, 54, 55, 56] 128 fu57FullDualSub_15 = true := by
  decide

theorem check_fu57FullDualSub_16 :
    checkIndepBound (adjListBool fu57FullNbrs) fu57FullWeights [12, 13, 15, 16, 17, 18, 19, 20, 21, 22, 23, 27, 28, 29, 30, 31, 32, 38, 39, 40, 41, 42, 43, 44, 48, 49, 50, 51, 52, 53, 54, 55, 56] 145 fu57FullDualSub_16 = true := by
  decide

theorem check_fu57FullDualSub_17 :
    checkIndepBound (adjListBool fu57FullNbrs) fu57FullWeights [15, 16, 17, 18, 19, 20, 21, 22, 23, 26, 27, 28, 29, 30, 31, 32, 33, 34, 39, 40, 41, 42, 43, 44, 48, 49, 50, 51, 52, 53, 54, 55, 56] 146 fu57FullDualSub_17 = true := by
  decide

theorem check_fu57FullDualSub_18 :
    checkIndepBound (adjListBool fu57FullNbrs) fu57FullWeights [12, 13, 15, 16, 17, 18, 19, 20, 21, 22, 23, 26, 27, 28, 29, 30, 31, 32, 33, 34, 38, 39, 40, 41, 42, 43, 44, 48, 49, 50, 51, 52, 53, 54, 55, 56] 163 fu57FullDualSub_18 = true := by
  decide

theorem check_fu57FullDualSub_19 :
    checkIndepBound (adjListBool fu57FullNbrs) fu57FullWeights [5, 9, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 27, 28, 29, 30, 31, 32, 35, 38, 39, 40, 41, 42, 43, 44, 45, 46, 48, 49, 50, 51, 52, 53, 54, 55, 56] 174 fu57FullDualSub_19 = true := by
  decide

theorem check_fu57FullDualSub_20 :
    checkIndepBound (adjListBool fu57FullNbrs) fu57FullWeights [12, 13, 14, 15, 16, 17, 19, 20, 21, 26, 27, 28, 29, 31, 32, 33, 34, 35, 38, 39, 40, 44, 46, 50, 52, 53] 127 fu57FullDualSub_20 = true := by
  decide

theorem check_fu57FullDualSub_21 :
    checkIndepBound (adjListBool fu57FullNbrs) fu57FullWeights [12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 38, 39, 40, 44, 45, 46, 50, 51, 52, 53, 55, 56] 157 fu57FullDualSub_21 = true := by
  decide

theorem check_fu57FullDualSub_22 :
    checkIndepBound (adjListBool fu57FullNbrs) fu57FullWeights [12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 38, 39, 40, 42, 43, 44, 45, 46, 50, 51, 52, 53, 54, 55, 56] 174 fu57FullDualSub_22 = true := by
  decide

theorem check_fu57FullDualSub_23 :
    checkIndepBound (adjListBool fu57FullNbrs) fu57FullWeights [0, 9, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 38, 39, 40, 41, 42, 43, 44, 45, 46, 48, 49, 50, 51, 52, 53, 54, 55, 56] 192 fu57FullDualSub_23 = true := by
  decide

theorem check_fu57FullDualSub_24 :
    checkIndepBound (adjListBool fu57FullNbrs) fu57FullWeights [12, 13, 17, 18, 19, 21, 22, 23, 24, 25, 26, 27, 28, 32, 33, 34, 36, 37, 38, 39, 40, 41, 42, 43, 47, 48, 49, 51, 52, 53, 54, 55, 56] 171 fu57FullDualSub_24 = true := by
  decide

theorem check_fu57FullDualSub_25 :
    checkIndepBound (adjListBool fu57FullNbrs) fu57FullWeights [15, 16, 17, 21, 22, 23, 24, 25, 26, 27, 28, 29, 32, 33, 34, 36, 37, 39, 40, 41, 42, 43, 47, 48, 49, 50, 51, 52, 53, 54, 55] 165 fu57FullDualSub_25 = true := by
  decide

theorem check_fu57FullDualSub_26 :
    checkIndepBound (adjListBool fu57FullNbrs) fu57FullWeights [12, 13, 15, 16, 17, 21, 22, 23, 24, 25, 26, 27, 28, 29, 32, 33, 34, 36, 37, 38, 39, 40, 41, 42, 43, 47, 48, 49, 50, 51, 52, 53, 54, 55] 182 fu57FullDualSub_26 = true := by
  decide

theorem check_fu57FullDualSub_27 :
    checkIndepBound (adjListBool fu57FullNbrs) fu57FullWeights [9, 12, 13, 15, 16, 17, 18, 19, 21, 22, 23, 24, 25, 26, 27, 28, 29, 32, 33, 34, 36, 37, 38, 39, 40, 41, 42, 43, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56] 200 fu57FullDualSub_27 = true := by
  decide

theorem check_fu57FullDualSub_28 :
    checkIndepBound (adjListBool fu57FullNbrs) fu57FullWeights [12, 13, 17, 18, 19, 20, 21, 22, 23, 24, 25, 30, 31, 32, 36, 37, 38, 39, 40, 41, 42, 43, 44, 47, 48, 49, 51, 52, 54, 55, 56] 165 fu57FullDualSub_28 = true := by
  decide

theorem check_fu57FullDualSub_29 :
    checkIndepBound (adjListBool fu57FullNbrs) fu57FullWeights [12, 13, 17, 18, 19, 20, 21, 22, 23, 24, 25, 27, 28, 30, 31, 32, 36, 37, 38, 39, 40, 41, 42, 43, 44, 47, 48, 49, 51, 52, 53, 54, 55, 56] 182 fu57FullDualSub_29 = true := by
  decide

theorem check_fu57FullDualSub_30 :
    checkIndepBound (adjListBool fu57FullNbrs) fu57FullWeights [8, 12, 13, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 30, 31, 32, 33, 34, 36, 37, 38, 39, 40, 41, 42, 43, 44, 47, 48, 49, 51, 52, 53, 54, 55, 56] 200 fu57FullDualSub_30 = true := by
  decide

theorem check_fu57FullDualSub_31 :
    checkIndepBound (adjListBool fu57FullNbrs) fu57FullWeights [1, 9, 12, 13, 15, 16, 17, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 36, 37, 38, 39, 40, 41, 42, 43, 44, 47, 48, 49, 50, 51, 52, 53, 54, 55] 211 fu57FullDualSub_31 = true := by
  decide

theorem check_fu57FullDualSub_32 :
    checkIndepBound (adjListBool fu57FullNbrs) fu57FullWeights [1, 8, 9, 12, 13, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 36, 37, 38, 39, 40, 41, 42, 43, 44, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56] 229 fu57FullDualSub_32 = true := by
  decide

theorem check_fu57FullDualSub_33 :
    checkIndepBound (adjListBool fu57FullNbrs) fu57FullWeights [12, 13, 14, 17, 18, 19, 21, 22, 24, 25, 26, 27, 28, 32, 33, 34, 35, 36, 37, 38, 39, 40, 45, 46, 47, 51, 52, 53, 54, 55, 56] 165 fu57FullDualSub_33 = true := by
  decide

theorem check_fu57FullDualSub_34 :
    checkIndepBound (adjListBool fu57FullNbrs) fu57FullWeights [12, 13, 14, 17, 18, 19, 21, 22, 23, 24, 25, 26, 27, 28, 32, 33, 34, 35, 36, 37, 38, 39, 40, 42, 43, 45, 46, 47, 51, 52, 53, 54, 55, 56] 182 fu57FullDualSub_34 = true := by
  decide

theorem check_fu57FullDualSub_35 :
    checkIndepBound (adjListBool fu57FullNbrs) fu57FullWeights [0, 12, 13, 14, 17, 18, 19, 21, 22, 23, 24, 25, 26, 27, 28, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 45, 46, 47, 48, 49, 51, 52, 53, 54, 55, 56] 200 fu57FullDualSub_35 = true := by
  decide

theorem check_fu57FullDualSub_36 :
    checkIndepBound (adjListBool fu57FullNbrs) fu57FullWeights [0, 5, 9, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 24, 25, 26, 27, 28, 29, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56] 229 fu57FullDualSub_36 = true := by
  decide

theorem check_fu57FullDualSub_37 :
    checkIndepBound (adjListBool fu57FullNbrs) fu57FullWeights [0, 1, 5, 8, 12, 13, 14, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 51, 52, 53, 54, 55, 56] 229 fu57FullDualSub_37 = true := by
  decide

theorem checkCover_split {adj : Nat → Nat → Bool} {w : Nat → Nat} {budget denom : Nat}
    (candA candB : List Nat) (itemsA itemsB : List CoverItem)
    (hden : 0 < denom)
    (hvA : itemsA.all (CoverItem.valid adj) = true)
    (hvB : itemsB.all (CoverItem.valid adj) = true)
    (hcovA : candA.all (fun v => decide (denom * w v ≤
      (itemsA.map (CoverItem.cover v)).sum + (itemsB.map (CoverItem.cover v)).sum)) = true)
    (hcovB : candB.all (fun v => decide (denom * w v ≤
      (itemsA.map (CoverItem.cover v)).sum + (itemsB.map (CoverItem.cover v)).sum)) = true)
    (hlt : (itemsA.map CoverItem.bound).sum + (itemsB.map CoverItem.bound).sum < denom * (budget + 1)) :
    checkIndepBound adj w (candA ++ candB) budget (.cover denom (itemsA ++ itemsB)) = true := by
  simp only [checkIndepBound, List.all_append, List.map_append, List.sum_append,
    hvA, hvB, hcovA, hcovB, decide_eq_true hden, decide_eq_true hlt, Bool.and_self]

theorem check_fu57FullDualSub_38 :
    checkIndepBound (adjListBool fu57FullNbrs) fu57FullWeights [0, 1, 5, 8, 9, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56] 258 fu57FullDualSub_38 = true := by
  have hcand : [0, 1, 5, 8, 9, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56] = [0, 1, 5, 8, 9, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30] ++ [31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56] := rfl
  rw [hcand]
  exact checkCover_split [0, 1, 5, 8, 9, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30] [31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56] fu57FullDualSub_38A fu57FullDualSub_38B
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

theorem check_fu57FullDual :
    checkIndepBound (adjListBool fu57FullNbrs) fu57FullWeights (List.range 57) 258 fu57FullDualTree = true :=
  checkIndepBound_branch_eq [5, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 53, 54, 55, 56] [0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56] 192
    (by decide) (by decide) (by decide) (by decide)
    (checkIndepBound_branch_eq [5, 8, 12, 13, 14, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 30, 31, 32, 33, 34, 35, 36, 37, 38, 41, 42, 43, 44, 45, 46, 47, 48, 49, 53, 54, 55, 56] [5, 8, 9, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 53, 54, 55, 56] 163
      (by decide) (by decide) (by decide) (by decide)
      (checkIndepBound_branch_eq [8, 12, 13, 14, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 30, 31, 32, 33, 34, 35, 36, 37, 38, 42, 43, 44, 45, 46, 47, 53, 54, 55, 56] [8, 12, 13, 14, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 30, 31, 32, 33, 34, 35, 36, 37, 38, 41, 42, 43, 44, 45, 46, 47, 48, 49, 53, 54, 55, 56] 145
        (by decide) (by decide) (by decide) (by decide)
        (check_fu57FullDualSub_0)
        (check_fu57FullDualSub_1))
      (checkIndepBound_branch_eq [8, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 42, 43, 44, 45, 46, 47, 50, 53, 54, 55, 56] [8, 9, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 53, 54, 55, 56] 174
        (by decide) (by decide) (by decide) (by decide)
        (check_fu57FullDualSub_2)
        (checkIndepBound_branch_eq [9, 12, 13, 14, 15, 16, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 53, 54, 55] [8, 9, 12, 13, 14, 15, 16, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 53, 54, 55, 56] 174
          (by decide) (by decide) (by decide) (by decide)
          (checkIndepBound_branch_eq [14, 15, 16, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 53, 54, 55] [12, 13, 14, 15, 16, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 53, 54, 55] 157
            (by decide) (by decide) (by decide) (by decide)
            (check_fu57FullDualSub_3)
            (check_fu57FullDualSub_4))
          (check_fu57FullDualSub_5))))
    (checkIndepBound_branch_eq [0, 1, 4, 8, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 23, 24, 25, 26, 27, 28, 29, 30, 31, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 56] [0, 1, 2, 4, 5, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56] 192
      (by decide) (by decide) (by decide) (by decide)
      (checkIndepBound_branch_eq [0, 11, 12, 13, 14, 15, 16, 17, 18, 19, 23, 24, 25, 26, 27, 28, 29, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 45, 46, 47, 48, 49, 50, 51, 52, 53, 56] [0, 1, 8, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 23, 24, 25, 26, 27, 28, 29, 30, 31, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 56] 163
        (by decide) (by decide) (by decide) (by decide)
        (checkIndepBound_branch_eq [0, 12, 13, 14, 15, 16, 17, 23, 24, 25, 26, 27, 28, 29, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 45, 46, 47, 48, 49, 50, 51, 52, 53] [0, 12, 13, 14, 15, 16, 17, 18, 19, 23, 24, 25, 26, 27, 28, 29, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 45, 46, 47, 48, 49, 50, 51, 52, 53, 56] 145
          (by decide) (by decide) (by decide) (by decide)
          (check_fu57FullDualSub_6)
          (check_fu57FullDualSub_7))
        (checkIndepBound_branch_eq [8, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 23, 24, 25, 27, 28, 29, 30, 31, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 56] [0, 8, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 23, 24, 25, 26, 27, 28, 29, 30, 31, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 56] 174
          (by decide) (by decide) (by decide) (by decide)
          (checkIndepBound_branch_eq [12, 13, 14, 15, 16, 17, 20, 23, 24, 25, 27, 28, 29, 30, 31, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53] [8, 12, 13, 14, 15, 16, 17, 18, 19, 20, 23, 24, 25, 27, 28, 29, 30, 31, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 56] 156
            (by decide) (by decide) (by decide) (by decide)
            (check_fu57FullDualSub_8)
            (checkIndepBound_branch_eq [12, 13, 14, 15, 16, 17, 18, 19, 20, 23, 24, 25, 29, 30, 31, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 56] [12, 13, 14, 15, 16, 17, 18, 19, 20, 23, 24, 25, 27, 28, 29, 30, 31, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 56] 157
              (by decide) (by decide) (by decide) (by decide)
              (checkIndepBound_branch_eq [12, 13, 14, 16, 17, 18, 19, 20, 23, 24, 25, 29, 31, 35, 37, 38, 42, 43, 44, 45, 46, 47, 49, 50, 51, 56] [12, 13, 14, 15, 16, 17, 18, 19, 20, 23, 24, 25, 29, 30, 31, 35, 36, 37, 38, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 56] 127
                (by decide) (by decide) (by decide) (by decide)
                (check_fu57FullDualSub_9)
                (check_fu57FullDualSub_10))
              (check_fu57FullDualSub_11)))
          (checkIndepBound_branch_eq [0, 12, 13, 14, 15, 16, 17, 20, 23, 24, 25, 26, 27, 28, 29, 30, 31, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53] [0, 8, 12, 13, 14, 15, 16, 17, 18, 19, 20, 23, 24, 25, 26, 27, 28, 29, 30, 31, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 56] 174
            (by decide) (by decide) (by decide) (by decide)
            (check_fu57FullDualSub_12)
            (checkIndepBound_branch_eq [8, 12, 13, 14, 15, 16, 17, 18, 19, 20, 24, 25, 26, 27, 28, 29, 30, 31, 33, 34, 35, 36, 37, 38, 39, 40, 41, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 56] [8, 12, 13, 14, 15, 16, 17, 18, 19, 20, 23, 24, 25, 26, 27, 28, 29, 30, 31, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 56] 175
              (by decide) (by decide) (by decide) (by decide)
              (check_fu57FullDualSub_13)
              (check_fu57FullDualSub_14)))))
      (checkIndepBound_branch_eq [0, 1, 2, 5, 9, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 38, 39, 40, 41, 42, 43, 44, 45, 46, 48, 49, 50, 51, 52, 53, 54, 55, 56] [0, 1, 2, 4, 5, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56] 192
        (by decide) (by decide) (by decide) (by decide)
        (checkIndepBound_branch_eq [1, 9, 12, 13, 15, 16, 17, 18, 19, 20, 21, 22, 23, 26, 27, 28, 29, 30, 31, 32, 33, 34, 38, 39, 40, 41, 42, 43, 44, 48, 49, 50, 51, 52, 53, 54, 55, 56] [0, 1, 5, 9, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 38, 39, 40, 41, 42, 43, 44, 45, 46, 48, 49, 50, 51, 52, 53, 54, 55, 56] 163
          (by decide) (by decide) (by decide) (by decide)
          (checkIndepBound_branch_eq [9, 12, 13, 15, 16, 17, 18, 19, 20, 21, 22, 23, 27, 28, 29, 30, 31, 32, 38, 39, 40, 41, 42, 43, 44, 48, 49, 50, 51, 52, 53, 54, 55, 56] [9, 12, 13, 15, 16, 17, 18, 19, 20, 21, 22, 23, 26, 27, 28, 29, 30, 31, 32, 33, 34, 38, 39, 40, 41, 42, 43, 44, 48, 49, 50, 51, 52, 53, 54, 55, 56] 145
            (by decide) (by decide) (by decide) (by decide)
            (checkIndepBound_branch_eq [15, 16, 17, 18, 19, 20, 21, 22, 23, 27, 28, 29, 30, 31, 32, 39, 40, 41, 42, 43, 44, 48, 49, 50, 51, 52, 53, 54, 55, 56] [12, 13, 15, 16, 17, 18, 19, 20, 21, 22, 23, 27, 28, 29, 30, 31, 32, 38, 39, 40, 41, 42, 43, 44, 48, 49, 50, 51, 52, 53, 54, 55, 56] 128
              (by decide) (by decide) (by decide) (by decide)
              (check_fu57FullDualSub_15)
              (check_fu57FullDualSub_16))
            (checkIndepBound_branch_eq [15, 16, 17, 18, 19, 20, 21, 22, 23, 26, 27, 28, 29, 30, 31, 32, 33, 34, 39, 40, 41, 42, 43, 44, 48, 49, 50, 51, 52, 53, 54, 55, 56] [12, 13, 15, 16, 17, 18, 19, 20, 21, 22, 23, 26, 27, 28, 29, 30, 31, 32, 33, 34, 38, 39, 40, 41, 42, 43, 44, 48, 49, 50, 51, 52, 53, 54, 55, 56] 146
              (by decide) (by decide) (by decide) (by decide)
              (check_fu57FullDualSub_17)
              (check_fu57FullDualSub_18)))
          (checkIndepBound_branch_eq [5, 9, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 27, 28, 29, 30, 31, 32, 35, 38, 39, 40, 41, 42, 43, 44, 45, 46, 48, 49, 50, 51, 52, 53, 54, 55, 56] [0, 5, 9, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 38, 39, 40, 41, 42, 43, 44, 45, 46, 48, 49, 50, 51, 52, 53, 54, 55, 56] 174
            (by decide) (by decide) (by decide) (by decide)
            (check_fu57FullDualSub_19)
            (checkIndepBound_branch_eq [0, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 38, 39, 40, 42, 43, 44, 45, 46, 50, 51, 52, 53, 54, 55, 56] [0, 9, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 38, 39, 40, 41, 42, 43, 44, 45, 46, 48, 49, 50, 51, 52, 53, 54, 55, 56] 174
              (by decide) (by decide) (by decide) (by decide)
              (checkIndepBound_branch_eq [12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 38, 39, 40, 44, 45, 46, 50, 51, 52, 53, 54, 55, 56] [12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 38, 39, 40, 42, 43, 44, 45, 46, 50, 51, 52, 53, 54, 55, 56] 157
                (by decide) (by decide) (by decide) (by decide)
                (checkIndepBound_branch_eq [12, 13, 14, 15, 16, 17, 19, 20, 21, 26, 27, 28, 29, 31, 32, 33, 34, 35, 38, 39, 40, 44, 46, 50, 52, 53] [12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 38, 39, 40, 44, 45, 46, 50, 51, 52, 53, 55, 56] 127
                  (by decide) (by decide) (by decide) (by decide)
                  (check_fu57FullDualSub_20)
                  (check_fu57FullDualSub_21))
                (check_fu57FullDualSub_22))
              (check_fu57FullDualSub_23))))
        (checkIndepBound_branch_eq [1, 4, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 36, 37, 38, 39, 40, 41, 42, 43, 44, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56] [0, 1, 4, 5, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56] 229
          (by decide) (by decide) (by decide) (by decide)
          (checkIndepBound_branch_eq [9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 21, 22, 23, 24, 25, 26, 27, 28, 29, 32, 33, 34, 36, 37, 38, 39, 40, 41, 42, 43, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56] [1, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 36, 37, 38, 39, 40, 41, 42, 43, 44, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56] 200
            (by decide) (by decide) (by decide) (by decide)
            (checkIndepBound_branch_eq [12, 13, 17, 18, 19, 21, 22, 23, 24, 25, 26, 27, 28, 32, 33, 34, 36, 37, 38, 39, 40, 41, 42, 43, 47, 48, 49, 51, 52, 53, 54, 55, 56] [9, 11, 12, 13, 15, 16, 17, 18, 19, 21, 22, 23, 24, 25, 26, 27, 28, 29, 32, 33, 34, 36, 37, 38, 39, 40, 41, 42, 43, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56] 171
              (by decide) (by decide) (by decide) (by decide)
              (check_fu57FullDualSub_24)
              (checkIndepBound_branch_eq [9, 12, 13, 15, 16, 17, 21, 22, 23, 24, 25, 26, 27, 28, 29, 32, 33, 34, 36, 37, 38, 39, 40, 41, 42, 43, 47, 48, 49, 50, 51, 52, 53, 54, 55] [9, 12, 13, 15, 16, 17, 18, 19, 21, 22, 23, 24, 25, 26, 27, 28, 29, 32, 33, 34, 36, 37, 38, 39, 40, 41, 42, 43, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56] 182
                (by decide) (by decide) (by decide) (by decide)
                (checkIndepBound_branch_eq [15, 16, 17, 21, 22, 23, 24, 25, 26, 27, 28, 29, 32, 33, 34, 36, 37, 39, 40, 41, 42, 43, 47, 48, 49, 50, 51, 52, 53, 54, 55] [12, 13, 15, 16, 17, 21, 22, 23, 24, 25, 26, 27, 28, 29, 32, 33, 34, 36, 37, 38, 39, 40, 41, 42, 43, 47, 48, 49, 50, 51, 52, 53, 54, 55] 165
                  (by decide) (by decide) (by decide) (by decide)
                  (check_fu57FullDualSub_25)
                  (check_fu57FullDualSub_26))
                (check_fu57FullDualSub_27)))
            (checkIndepBound_branch_eq [1, 8, 12, 13, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 30, 31, 32, 33, 34, 36, 37, 38, 39, 40, 41, 42, 43, 44, 47, 48, 49, 51, 52, 53, 54, 55, 56] [1, 8, 9, 11, 12, 13, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 36, 37, 38, 39, 40, 41, 42, 43, 44, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56] 200
              (by decide) (by decide) (by decide) (by decide)
              (checkIndepBound_branch_eq [8, 12, 13, 17, 18, 19, 20, 21, 22, 23, 24, 25, 27, 28, 30, 31, 32, 36, 37, 38, 39, 40, 41, 42, 43, 44, 47, 48, 49, 51, 52, 53, 54, 55, 56] [8, 12, 13, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 30, 31, 32, 33, 34, 36, 37, 38, 39, 40, 41, 42, 43, 44, 47, 48, 49, 51, 52, 53, 54, 55, 56] 182
                (by decide) (by decide) (by decide) (by decide)
                (checkIndepBound_branch_eq [12, 13, 17, 18, 19, 20, 21, 22, 23, 24, 25, 30, 31, 32, 36, 37, 38, 39, 40, 41, 42, 43, 44, 47, 48, 49, 51, 52, 54, 55, 56] [12, 13, 17, 18, 19, 20, 21, 22, 23, 24, 25, 27, 28, 30, 31, 32, 36, 37, 38, 39, 40, 41, 42, 43, 44, 47, 48, 49, 51, 52, 53, 54, 55, 56] 165
                  (by decide) (by decide) (by decide) (by decide)
                  (check_fu57FullDualSub_28)
                  (check_fu57FullDualSub_29))
                (check_fu57FullDualSub_30))
              (checkIndepBound_branch_eq [1, 9, 12, 13, 15, 16, 17, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 36, 37, 38, 39, 40, 41, 42, 43, 44, 47, 48, 49, 50, 51, 52, 53, 54, 55] [1, 8, 9, 12, 13, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 36, 37, 38, 39, 40, 41, 42, 43, 44, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56] 211
                (by decide) (by decide) (by decide) (by decide)
                (check_fu57FullDualSub_31)
                (check_fu57FullDualSub_32))))
          (checkIndepBound_branch_eq [0, 5, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 24, 25, 26, 27, 28, 29, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56] [0, 1, 5, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56] 229
            (by decide) (by decide) (by decide) (by decide)
            (checkIndepBound_branch_eq [0, 5, 12, 13, 14, 17, 18, 19, 21, 22, 23, 24, 25, 26, 27, 28, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 45, 46, 47, 48, 49, 51, 52, 53, 54, 55, 56] [0, 5, 9, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 24, 25, 26, 27, 28, 29, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56] 200
              (by decide) (by decide) (by decide) (by decide)
              (checkIndepBound_branch_eq [0, 12, 13, 14, 17, 18, 19, 21, 22, 23, 24, 25, 26, 27, 28, 32, 33, 34, 35, 36, 37, 38, 39, 40, 42, 43, 45, 46, 47, 51, 52, 53, 54, 55, 56] [0, 12, 13, 14, 17, 18, 19, 21, 22, 23, 24, 25, 26, 27, 28, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 45, 46, 47, 48, 49, 51, 52, 53, 54, 55, 56] 182
                (by decide) (by decide) (by decide) (by decide)
                (checkIndepBound_branch_eq [12, 13, 14, 17, 18, 19, 21, 22, 24, 25, 26, 27, 28, 32, 33, 34, 35, 36, 37, 38, 39, 40, 45, 46, 47, 51, 52, 53, 54, 55, 56] [12, 13, 14, 17, 18, 19, 21, 22, 23, 24, 25, 26, 27, 28, 32, 33, 34, 35, 36, 37, 38, 39, 40, 42, 43, 45, 46, 47, 51, 52, 53, 54, 55, 56] 165
                  (by decide) (by decide) (by decide) (by decide)
                  (check_fu57FullDualSub_33)
                  (check_fu57FullDualSub_34))
                (check_fu57FullDualSub_35))
              (check_fu57FullDualSub_36))
            (checkIndepBound_branch_eq [0, 1, 5, 8, 12, 13, 14, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 51, 52, 53, 54, 55, 56] [0, 1, 5, 8, 9, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56] 229
              (by decide) (by decide) (by decide) (by decide)
              (check_fu57FullDualSub_37)
              (check_fu57FullDualSub_38))))))

/-- **Theorem 2.5(3):** Inward-hinge Fisher–Ullman `G_{FU, 57}` (`198` edges) has exact
fractional chromatic number **`χ_f(G_{FU, 57}) = 311 / 86`**. -/
theorem fu57_full_chi_f_exact : HasFractionalChromaticNumber G_FU57 (311 / 86) := by
  refine hasFractionalChromaticNumber_of_primal_dual
    (fractionalColoringOfCert (G := G_FU57) (adjListBool fu57FullNbrs) graphOfAdjList_adj
      344 fu57FullPrimalSets check_fu57FullPrimal) ?_
    (fractionalCliqueOfTree (G := G_FU57) (adjListBool fu57FullNbrs) graphOfAdjList_adj
      fu57FullWeights 258 (by decide) fu57FullDualTree check_fu57FullDual) ?_
  · rw [fractionalColoringOfCert_totalWeight]
    have hnum : (fu57FullPrimalSets.map Prod.snd).sum = 1244 := by decide
    rw [hnum]; norm_num
  · rw [fractionalCliqueOfTree_totalWeight]
    have hsum : (∑ v : Fin 57, fu57FullWeights v.val) = 933 := by rw [sum_fin_nat_eq_range]; decide
    rw [hsum]; norm_num

end FisherUllman57Inward

/-! ## 3. Theorem 2.5(4): Outward-Hinge 57-Vertex, 198-Edge Sibling `G_{FU, 57}^{out}` (`χ_f = 32 / 9`) -/

section FisherUllman57Outward

def fu57OutNbrs : Nat → List Nat
  | 0 => [1, 2, 3, 21, 22, 44]
  | 1 => [0, 3, 4, 24, 25, 35]
  | 2 => [0, 3, 5, 6, 12, 13, 33, 34, 47]
  | 3 => [0, 1, 2, 4, 6, 7, 15, 16, 41, 53]
  | 4 => [1, 3, 7, 8, 18, 19, 32, 42, 43]
  | 5 => [2, 6, 9, 39, 40, 50]
  | 6 => [2, 3, 5, 7, 9, 10, 23, 30, 31, 56]
  | 7 => [3, 4, 6, 8, 10, 11, 26, 38, 45, 46]
  | 8 => [4, 7, 11, 29, 51, 52]
  | 9 => [5, 6, 10, 14, 36, 37]
  | 10 => [6, 7, 9, 11, 17, 27, 28, 48, 49]
  | 11 => [7, 8, 10, 20, 54, 55]
  | 12 => [2, 13, 14, 15, 21]
  | 13 => [2, 12, 14, 16, 22, 33, 37, 46]
  | 14 => [9, 12, 13, 17, 23]
  | 15 => [3, 12, 16, 17, 18, 21, 24, 39, 48]
  | 16 => [3, 13, 15, 17, 19, 22, 25, 28, 52]
  | 17 => [10, 14, 15, 16, 20, 23, 26]
  | 18 => [4, 15, 19, 20, 24, 30, 43, 54]
  | 19 => [4, 16, 18, 20, 25]
  | 20 => [11, 17, 18, 19, 26]
  | 21 => [0, 12, 15, 22, 23, 24]
  | 22 => [0, 13, 16, 21, 23, 25, 31, 43]
  | 23 => [6, 14, 17, 21, 22, 26]
  | 24 => [1, 15, 18, 21, 25, 26, 33, 45]
  | 25 => [1, 16, 19, 22, 24, 26]
  | 26 => [7, 17, 20, 23, 24, 25]
  | 27 => [10, 28, 29, 30, 36]
  | 28 => [10, 16, 27, 29, 31, 37, 48, 52]
  | 29 => [8, 27, 28, 32, 38]
  | 30 => [6, 18, 27, 31, 32, 33, 36, 39, 54]
  | 31 => [6, 22, 28, 30, 32, 34, 37, 40, 43]
  | 32 => [4, 29, 30, 31, 35, 38, 41]
  | 33 => [2, 13, 24, 30, 34, 35, 39, 45]
  | 34 => [2, 31, 33, 35, 40]
  | 35 => [1, 32, 33, 34, 41]
  | 36 => [9, 27, 30, 37, 38, 39]
  | 37 => [9, 13, 28, 31, 36, 38, 40, 46]
  | 38 => [7, 29, 32, 36, 37, 41]
  | 39 => [5, 15, 30, 33, 36, 40, 41, 48]
  | 40 => [5, 31, 34, 37, 39, 41]
  | 41 => [3, 32, 35, 38, 39, 40]
  | 42 => [4, 43, 44, 45, 51]
  | 43 => [4, 18, 22, 31, 42, 44, 46, 52]
  | 44 => [0, 42, 43, 47, 53]
  | 45 => [7, 24, 33, 42, 46, 47, 48, 51, 54]
  | 46 => [7, 13, 37, 43, 45, 47, 49, 52, 55]
  | 47 => [2, 44, 45, 46, 50, 53, 56]
  | 48 => [10, 15, 28, 39, 45, 49, 50, 54]
  | 49 => [10, 46, 48, 50, 55]
  | 50 => [5, 47, 48, 49, 56]
  | 51 => [8, 42, 45, 52, 53, 54]
  | 52 => [8, 16, 28, 43, 46, 51, 53, 55]
  | 53 => [3, 44, 47, 51, 52, 56]
  | 54 => [11, 18, 30, 45, 48, 51, 55, 56]
  | 55 => [11, 46, 49, 52, 54, 56]
  | 56 => [6, 47, 50, 53, 54, 55]
  | _ => []

theorem fu57OutNbrs_symm :
    ∀ u v : Fin 57, adjListBool fu57OutNbrs u.val v.val = adjListBool fu57OutNbrs v.val u.val :=
  checkAdjSymm_sound (by decide)

theorem fu57OutNbrs_irr : ∀ u : Fin 57, adjListBool fu57OutNbrs u.val u.val = false :=
  checkAdjIrr_sound (by decide)

/-- Outward-hinge `C₃`-symmetric 57-vertex, 198-edge induced UDG sibling `G_{FU, 57}^{out}`. -/
abbrev G_FU57_out : SimpleGraph (Fin 57) :=
  graphOfAdjList 57 fu57OutNbrs fu57OutNbrs_symm fu57OutNbrs_irr

def ptsFU57_out_Z12 (v : Fin 57) : BiquadZ × BiquadZ :=
  match v.val with
  | 0 => (⟨12, 0, 0, 0⟩, ⟨0, 12, 0, 0⟩)
  | 1 => (⟨24, 0, 0, 0⟩, ⟨0, 12, 0, 0⟩)
  | 2 => (⟨6, 0, 0, 0⟩, ⟨0, 6, 0, 0⟩)
  | 3 => (⟨18, 0, 0, 0⟩, ⟨0, 6, 0, 0⟩)
  | 4 => (⟨30, 0, 0, 0⟩, ⟨0, 6, 0, 0⟩)
  | 5 => (⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩)
  | 6 => (⟨12, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩)
  | 7 => (⟨24, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩)
  | 8 => (⟨36, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩)
  | 9 => (⟨6, 0, 0, 0⟩, ⟨0, -6, 0, 0⟩)
  | 10 => (⟨18, 0, 0, 0⟩, ⟨0, -6, 0, 0⟩)
  | 11 => (⟨30, 0, 0, 0⟩, ⟨0, -6, 0, 0⟩)
  | 12 => (⟨1, 0, 0, 1⟩, ⟨0, 1, -1, 0⟩)
  | 13 => (⟨11, 0, 0, 1⟩, ⟨0, 1, 1, 0⟩)
  | 14 => (⟨6, 0, 0, 2⟩, ⟨0, -4, 0, 0⟩)
  | 15 => (⟨13, 0, 0, 1⟩, ⟨0, 1, -1, 0⟩)
  | 16 => (⟨23, 0, 0, 1⟩, ⟨0, 1, 1, 0⟩)
  | 17 => (⟨18, 0, 0, 2⟩, ⟨0, -4, 0, 0⟩)
  | 18 => (⟨25, 0, 0, 1⟩, ⟨0, 1, -1, 0⟩)
  | 19 => (⟨35, 0, 0, 1⟩, ⟨0, 1, 1, 0⟩)
  | 20 => (⟨30, 0, 0, 2⟩, ⟨0, -4, 0, 0⟩)
  | 21 => (⟨7, 0, 0, 1⟩, ⟨0, 7, -1, 0⟩)
  | 22 => (⟨17, 0, 0, 1⟩, ⟨0, 7, 1, 0⟩)
  | 23 => (⟨12, 0, 0, 2⟩, ⟨0, 2, 0, 0⟩)
  | 24 => (⟨19, 0, 0, 1⟩, ⟨0, 7, -1, 0⟩)
  | 25 => (⟨29, 0, 0, 1⟩, ⟨0, 7, 1, 0⟩)
  | 26 => (⟨24, 0, 0, 2⟩, ⟨0, 2, 0, 0⟩)
  | 27 => (⟨28, 0, 0, 0⟩, ⟨0, -6, 2, 0⟩)
  | 28 => (⟨23, 0, 0, -1⟩, ⟨0, -1, 1, 0⟩)
  | 29 => (⟨33, 0, 0, -1⟩, ⟨0, -1, 3, 0⟩)
  | 30 => (⟨22, 0, 0, 0⟩, ⟨0, 0, 2, 0⟩)
  | 31 => (⟨17, 0, 0, -1⟩, ⟨0, 5, 1, 0⟩)
  | 32 => (⟨27, 0, 0, -1⟩, ⟨0, 5, 3, 0⟩)
  | 33 => (⟨16, 0, 0, 0⟩, ⟨0, 6, 2, 0⟩)
  | 34 => (⟨11, 0, 0, -1⟩, ⟨0, 11, 1, 0⟩)
  | 35 => (⟨21, 0, 0, -1⟩, ⟨0, 11, 3, 0⟩)
  | 36 => (⟨16, 0, 0, 0⟩, ⟨0, -6, 2, 0⟩)
  | 37 => (⟨11, 0, 0, -1⟩, ⟨0, -1, 1, 0⟩)
  | 38 => (⟨21, 0, 0, -1⟩, ⟨0, -1, 3, 0⟩)
  | 39 => (⟨10, 0, 0, 0⟩, ⟨0, 0, 2, 0⟩)
  | 40 => (⟨5, 0, 0, -1⟩, ⟨0, 5, 1, 0⟩)
  | 41 => (⟨15, 0, 0, -1⟩, ⟨0, 5, 3, 0⟩)
  | 42 => (⟨25, 0, 0, -1⟩, ⟨0, 11, -1, 0⟩)
  | 43 => (⟨20, 0, 0, 0⟩, ⟨0, 6, -2, 0⟩)
  | 44 => (⟨15, 0, 0, -1⟩, ⟨0, 11, -3, 0⟩)
  | 45 => (⟨19, 0, 0, -1⟩, ⟨0, 5, -1, 0⟩)
  | 46 => (⟨14, 0, 0, 0⟩, ⟨0, 0, -2, 0⟩)
  | 47 => (⟨9, 0, 0, -1⟩, ⟨0, 5, -3, 0⟩)
  | 48 => (⟨13, 0, 0, -1⟩, ⟨0, -1, -1, 0⟩)
  | 49 => (⟨8, 0, 0, 0⟩, ⟨0, -6, -2, 0⟩)
  | 50 => (⟨3, 0, 0, -1⟩, ⟨0, -1, -3, 0⟩)
  | 51 => (⟨31, 0, 0, -1⟩, ⟨0, 5, -1, 0⟩)
  | 52 => (⟨26, 0, 0, 0⟩, ⟨0, 0, -2, 0⟩)
  | 53 => (⟨21, 0, 0, -1⟩, ⟨0, 5, -3, 0⟩)
  | 54 => (⟨25, 0, 0, -1⟩, ⟨0, -1, -1, 0⟩)
  | 55 => (⟨20, 0, 0, 0⟩, ⟨0, -6, -2, 0⟩)
  | _ => (⟨15, 0, 0, -1⟩, ⟨0, -1, -3, 0⟩)

theorem check_ptsFU57_out_Z12 :
    BiquadZ.checkInducedBiquadZ 57 12 (adjListBool fu57OutNbrs) ptsFU57_out_Z12 = true := by
  decide

/-- Unconditional induced Euclidean unit-distance embedding of outward-hinge `G_{FU, 57}^{out}` in `ℝ × ℝ`. -/
theorem fu57_out_real :
    IsInducedUnitDistanceEmbedding G_FU57_out
      (fun v => (BiquadK.toReal ((ptsFU57_out_Z12 v).1.toBiquadK 12),
                 BiquadK.toReal ((ptsFU57_out_Z12 v).2.toBiquadK 12))) :=
  BiquadZ.isInducedUDG_real_of_biquadZ (by decide) (adjListBool fu57OutNbrs) graphOfAdjList_adj
    ptsFU57_out_Z12 check_ptsFU57_out_Z12

def fu57OutPrimalSets : List (List Nat × Nat) := [
  ([0, 4, 6, 11, 12, 16, 26, 27, 33, 38, 40, 46, 48, 51], 1),
  ([0, 4, 6, 11, 12, 17, 25, 27, 33, 37, 41, 47, 48, 52], 1),
  ([0, 4, 6, 11, 13, 15, 25, 28, 34, 36, 41, 45, 49, 53], 1),
  ([0, 4, 6, 11, 13, 17, 24, 28, 34, 38, 39, 47, 49, 51], 1),
  ([0, 5, 7, 12, 16, 20, 23, 24, 29, 30, 34, 37, 41, 43, 47, 48, 51, 55], 5),
  ([1, 2, 7, 9, 15, 19, 23, 28, 30, 40, 43, 49, 51, 56], 1),
  ([1, 2, 7, 9, 16, 18, 21, 27, 31, 41, 42, 48, 53, 55], 1),
  ([1, 2, 7, 9, 17, 18, 22, 27, 32, 40, 42, 48, 52, 56], 1),
  ([1, 2, 7, 9, 17, 19, 21, 28, 32, 39, 43, 49, 53, 54], 1),
  ([1, 6, 8, 14, 15, 19, 22, 26, 28, 32, 33, 36, 40, 42, 46, 50, 53, 54], 5),
  ([2, 4, 10, 14, 15, 20, 22, 29, 30, 35, 37, 44, 45, 50, 52], 1),
  ([2, 4, 10, 14, 16, 20, 24, 29, 31, 35, 39, 44, 46, 50, 54], 1),
  ([2, 4, 10, 14, 16, 21, 26, 29, 31, 36, 41, 44, 46, 51, 56], 1),
  ([2, 4, 10, 14, 20, 22, 24, 29, 35, 37, 39, 44, 50, 52, 54], 1),
  ([2, 4, 10, 15, 20, 23, 25, 30, 35, 38, 40, 45, 50, 53, 55], 1),
  ([3, 5, 8, 10, 12, 18, 22, 26, 32, 33, 37, 42, 47, 55], 1),
  ([3, 5, 8, 10, 12, 18, 23, 25, 31, 33, 36, 42, 46, 56], 1),
  ([3, 5, 8, 10, 13, 19, 21, 26, 30, 34, 38, 43, 45, 55], 1),
  ([3, 5, 8, 10, 13, 19, 23, 24, 32, 34, 36, 43, 47, 54], 1),
  ([3, 9, 11, 13, 17, 18, 21, 25, 27, 31, 35, 38, 39, 44, 45, 49, 52, 56], 5)
]

theorem check_fu57OutPrimal :
    checkPrimalCert 57 (adjListBool fu57OutNbrs) 9 fu57OutPrimalSets = true := by
  decide

def fu57OutWeights : Nat → Nat
  | 0 => 2
  | 1 => 2
  | 2 => 5
  | 3 => 8
  | 4 => 5
  | 5 => 2
  | 6 => 8
  | 7 => 8
  | 8 => 2
  | 9 => 2
  | 10 => 5
  | 11 => 2
  | 12 => 1
  | 13 => 1
  | 14 => 1
  | 15 => 1
  | 16 => 1
  | 17 => 1
  | 18 => 1
  | 19 => 1
  | 20 => 1
  | 21 => 1
  | 22 => 1
  | 23 => 1
  | 24 => 1
  | 25 => 1
  | 26 => 1
  | 27 => 1
  | 28 => 1
  | 29 => 1
  | 30 => 1
  | 31 => 1
  | 32 => 1
  | 33 => 1
  | 34 => 1
  | 35 => 1
  | 36 => 1
  | 37 => 1
  | 38 => 1
  | 39 => 1
  | 40 => 1
  | 41 => 1
  | 42 => 1
  | 43 => 1
  | 44 => 1
  | 45 => 1
  | 46 => 1
  | 47 => 1
  | 48 => 1
  | 49 => 1
  | 50 => 1
  | 51 => 1
  | 52 => 1
  | 53 => 1
  | 54 => 1
  | 55 => 1
  | 56 => 1
  | _ => 0

def fu57OutDualTree : IndepBoundTree :=
  .branch 3
    (.branch 10
      (.branch 5
        (.branch 8
          (.cover 1 [.tri 1 12 13 14, .tri 1 18 19 20, .tri 1 21 22 23, .tri 1 24 25 26, .tri 1 30 31 32, .tri 1 33 34 35, .tri 1 36 37 38, .tri 1 42 43 44, .tri 1 45 46 47, .tri 1 54 55 56])
          (.cover 1 [.tri 1 12 13 14, .tri 1 18 19 20, .tri 1 21 22 23, .tri 1 24 25 26, .tri 1 29 32 38, .tri 1 33 34 35, .tri 1 42 43 44, .tri 1 45 46 47, .tri 1 54 55 56, .edge 1 30 31, .edge 1 36 37, .edge 1 51 52]))
        (.branch 8
          (.cover 1 [.tri 1 12 13 14, .tri 1 18 19 20, .tri 1 21 22 23, .tri 1 24 25 26, .tri 1 30 31 32, .tri 1 33 34 35, .tri 1 36 37 38, .tri 1 42 43 44, .tri 1 45 46 47, .tri 1 54 55 56, .edge 1 39 40, .singleton 1 50])
          (.cover 1 [.tri 1 12 13 14, .tri 1 18 19 20, .tri 1 21 22 23, .tri 1 24 25 26, .tri 1 29 32 38, .tri 1 30 33 39, .tri 1 31 34 40, .tri 1 42 43 44, .tri 1 45 46 47, .tri 1 54 55 56, .edge 1 36 37, .edge 1 51 52, .singleton 1 35, .singleton 1 50])))
      (.branch 5
        (.cover 1 [.tri 1 8 51 52, .tri 1 11 54 55, .tri 1 12 13 14, .tri 1 17 20 26, .tri 1 21 22 23, .tri 1 24 33 45, .tri 1 27 28 29, .tri 1 30 31 32, .tri 1 36 37 38, .tri 1 42 43 44, .edge 1 8 11, .edge 1 18 19, .edge 1 34 35, .edge 1 46 47, .edge 1 48 49, .singleton 1 25, .singleton 1 56])
        (.branch 8
          (.cover 1 [.tri 1 9 36 37, .tri 1 12 13 14, .tri 1 17 20 26, .tri 1 18 30 54, .tri 1 21 22 23, .tri 1 24 33 45, .tri 1 31 34 40, .tri 1 42 43 44, .tri 1 46 49 55, .tri 1 47 50 56, .edge 1 19 25, .edge 1 27 28, .edge 1 32 35, .edge 1 39 48, .singleton 1 9, .singleton 1 38])
          (.branch 9
            (.branch 11
              (.branch 31
                (.cover 1 [.tri 1 17 23 26, .tri 1 24 33 45, .tri 1 47 50 56, .edge 1 12 13, .edge 1 18 19, .edge 1 27 29, .edge 1 39 48, .edge 1 42 44, .edge 1 46 49, .edge 1 51 52, .singleton 1 21, .singleton 1 25, .singleton 1 35, .singleton 1 38])
                (.branch 33
                  (.cover 1 [.tri 1 17 23 26, .tri 1 27 28 29, .tri 1 42 43 44, .tri 1 47 50 56, .edge 1 12 21, .edge 1 18 19, .edge 1 22 25, .edge 1 32 38, .edge 1 46 49, .edge 1 51 52, .singleton 1 40, .singleton 1 48])
                  (.cover 1 [.tri 1 17 23 26, .tri 1 27 28 29, .tri 1 42 43 44, .tri 1 45 46 47, .tri 1 48 49 50, .edge 1 12 13, .edge 1 18 19, .edge 1 21 22, .edge 1 24 25, .edge 1 30 32, .edge 1 34 35, .edge 1 39 40, .edge 1 51 52, .singleton 1 38, .singleton 1 56])))
              (.cover 1 [.tri 1 17 20 26, .tri 1 18 30 54, .tri 1 21 22 23, .tri 1 24 33 45, .tri 1 27 28 29, .tri 1 31 34 40, .tri 1 42 43 44, .tri 1 46 49 55, .tri 1 47 50 56, .edge 1 12 13, .edge 1 19 25, .edge 1 32 35, .edge 1 39 48, .edge 1 51 52, .singleton 1 38]))
            (.cover 1 [.tri 1 11 54 55, .tri 1 12 13 14, .tri 1 17 20 26, .tri 1 21 22 23, .tri 1 24 33 45, .tri 1 27 28 29, .tri 1 30 31 32, .tri 1 36 37 38, .tri 1 42 43 44, .tri 1 47 50 56, .edge 1 18 19, .edge 1 34 35, .edge 1 39 40, .edge 1 46 49, .edge 1 51 52, .singleton 1 11, .singleton 1 25, .singleton 1 48])))))
    (.branch 6
      (.branch 4
        (.branch 0
          (.cover 1 [.tri 1 11 54 55, .tri 1 12 13 14, .tri 1 15 16 17, .tri 1 24 25 26, .tri 1 27 28 29, .tri 1 33 34 35, .tri 1 36 37 38, .tri 1 39 40 41, .tri 1 45 46 47, .tri 1 48 49 50, .tri 1 51 52 53, .edge 1 11 20])
          (.cover 1 [.tri 1 11 54 55, .tri 1 12 13 14, .tri 1 15 16 17, .tri 1 24 25 26, .tri 1 27 28 29, .tri 1 33 34 35, .tri 1 36 37 38, .tri 1 39 40 41, .tri 1 44 47 53, .tri 1 48 49 50, .edge 1 11 20, .edge 1 21 22, .edge 1 45 46, .edge 1 51 52]))
        (.cover 1 [.tri 1 0 21 22, .tri 1 1 24 25, .tri 1 8 51 52, .tri 1 11 54 55, .tri 1 12 13 14, .tri 1 15 16 17, .tri 1 18 19 20, .tri 1 27 28 29, .tri 1 32 35 41, .tri 1 36 37 38, .tri 1 42 43 44, .tri 1 45 46 47, .tri 1 48 49 50, .edge 1 0 1, .edge 1 8 11, .edge 1 33 34, .edge 1 39 40, .singleton 1 26, .singleton 1 53]))
      (.branch 7
        (.branch 2
          (.branch 1
            (.branch 9
              (.cover 1 [.tri 1 15 16 17, .tri 1 18 19 20, .tri 1 21 22 23, .tri 1 27 28 29, .tri 1 30 31 32, .tri 1 39 40 41, .tri 1 42 43 44, .tri 1 48 49 50, .tri 1 51 52 53, .tri 1 54 55 56])
              (.branch 28
                (.cover 1 [.tri 1 14 17 23, .tri 1 18 19 20, .tri 1 30 36 39, .tri 1 42 43 44, .tri 1 54 55 56, .edge 1 15 21, .edge 1 32 41, .edge 1 49 50, .edge 1 51 53, .singleton 1 22, .singleton 1 40])
                (.branch 30
                  (.cover 1 [.tri 1 14 17 23, .tri 1 42 43 44, .tri 1 48 49 50, .tri 1 51 52 53, .edge 1 15 16, .edge 1 19 20, .edge 1 21 22, .edge 1 37 40, .edge 1 55 56, .singleton 1 29, .singleton 1 41])
                  (.branch 15
                    (.cover 1 [.tri 1 22 31 43, .tri 1 51 52 53, .tri 1 54 55 56, .edge 1 14 23, .edge 1 19 20, .edge 1 27 29, .edge 1 32 41, .edge 1 36 37, .edge 1 42 44, .edge 1 49 50, .singleton 1 40])
                    (.branch 43
                      (.cover 1 [.tri 1 14 17 23, .tri 1 39 40 41, .tri 1 48 49 50, .tri 1 54 55 56, .edge 1 16 19, .edge 1 27 29, .edge 1 36 37, .edge 1 51 53, .singleton 1 20, .singleton 1 21, .singleton 1 32])
                      (.cover 1 [.tri 1 14 17 23, .tri 1 18 19 20, .tri 1 31 37 40, .tri 1 48 49 50, .tri 1 51 52 53, .tri 1 54 55 56, .edge 1 16 22, .edge 1 27 29, .edge 1 32 41, .edge 1 36 39, .edge 1 42 44, .singleton 1 21]))))))
            (.branch 9
              (.cover 1 [.tri 1 15 16 17, .tri 1 18 19 20, .tri 1 21 22 23, .tri 1 27 28 29, .tri 1 30 31 32, .tri 1 39 40 41, .tri 1 42 43 44, .tri 1 48 49 50, .tri 1 51 52 53, .tri 1 54 55 56, .edge 1 24 25, .singleton 1 35])
              (.cover 1 [.tri 1 14 17 23, .tri 1 15 18 24, .tri 1 16 19 25, .tri 1 22 31 43, .tri 1 27 28 29, .tri 1 30 36 39, .tri 1 32 35 41, .tri 1 48 49 50, .tri 1 51 52 53, .tri 1 54 55 56, .edge 1 37 40, .edge 1 42 44, .singleton 1 20, .singleton 1 21])))
          (.cover 1 [.tri 1 0 21 22, .tri 1 1 24 25, .tri 1 5 39 40, .tri 1 9 36 37, .tri 1 12 13 14, .tri 1 15 16 17, .tri 1 18 19 20, .tri 1 27 28 29, .tri 1 30 31 32, .tri 1 33 34 35, .tri 1 42 43 44, .tri 1 47 50 56, .tri 1 51 52 53, .edge 1 0 1, .edge 1 5 9, .edge 1 48 49, .edge 1 54 55, .singleton 1 23, .singleton 1 41]))
        (.branch 2
          (.branch 4
            (.branch 10
              (.cover 1 [.tri 1 15 21 24, .tri 1 16 22 25, .tri 1 30 36 39, .tri 1 31 37 40, .tri 1 45 51 54, .tri 1 46 52 55, .edge 1 14 23, .edge 1 20 26, .edge 1 29 38, .edge 1 35 41, .edge 1 44 53, .edge 1 50 56])
              (.branch 9
                (.cover 1 [.tri 1 11 54 55, .tri 1 15 16 17, .tri 1 21 22 23, .tri 1 24 25 26, .tri 1 27 28 29, .tri 1 39 40 41, .tri 1 48 49 50, .tri 1 51 52 53, .edge 1 11 20, .edge 1 30 31, .edge 1 45 46, .singleton 1 35, .singleton 1 38, .singleton 1 44, .singleton 1 56])
                (.cover 1 [.tri 1 11 54 55, .tri 1 14 17 23, .tri 1 15 21 24, .tri 1 16 22 25, .tri 1 27 28 29, .tri 1 30 36 39, .tri 1 31 37 40, .tri 1 48 49 50, .tri 1 51 52 53, .edge 1 11 20, .edge 1 35 41, .edge 1 45 46, .singleton 1 26, .singleton 1 38, .singleton 1 44, .singleton 1 56])))
            (.branch 10
              (.branch 1
                (.branch 8
                  (.cover 1 [.tri 1 18 19 20, .tri 1 21 22 23, .tri 1 30 31 32, .tri 1 36 37 38, .tri 1 39 40 41, .tri 1 42 43 44, .tri 1 54 55 56, .edge 1 15 16, .edge 1 45 46, .singleton 1 14, .singleton 1 26, .singleton 1 50, .singleton 1 53])
                  (.cover 1 [.tri 1 18 19 20, .tri 1 21 22 23, .tri 1 29 32 38, .tri 1 30 36 39, .tri 1 31 37 40, .tri 1 42 43 44, .tri 1 45 51 54, .tri 1 46 52 55, .edge 1 15 16, .edge 1 50 56, .singleton 1 14, .singleton 1 26, .singleton 1 41, .singleton 1 53]))
                (.cover 1 [.tri 1 8 51 52, .tri 1 15 18 24, .tri 1 16 19 25, .tri 1 21 22 23, .tri 1 29 32 38, .tri 1 30 36 39, .tri 1 31 37 40, .tri 1 42 43 44, .tri 1 54 55 56, .edge 1 20 26, .edge 1 35 41, .edge 1 45 46, .singleton 1 8, .singleton 1 14, .singleton 1 50, .singleton 1 53]))
              (.branch 8
                (.cover 1 [.tri 1 1 24 25, .tri 1 9 36 37, .tri 1 14 17 23, .tri 1 15 39 48, .tri 1 18 19 20, .tri 1 22 31 43, .tri 1 32 35 41, .tri 1 46 49 55, .edge 1 16 28, .edge 1 27 30, .edge 1 42 44, .edge 1 45 54, .edge 1 50 56, .singleton 1 1, .singleton 1 9, .singleton 1 21, .singleton 1 26, .singleton 1 38, .singleton 1 40, .singleton 1 53])
                (.cover 1 [.tri 1 1 24 25, .tri 1 9 36 37, .tri 1 11 54 55, .tri 1 14 17 23, .tri 1 15 39 48, .tri 1 16 28 52, .tri 1 18 19 20, .tri 1 22 31 43, .tri 1 29 32 38, .tri 1 42 45 51, .edge 1 1 35, .edge 1 27 30, .edge 1 40 41, .edge 1 44 53, .edge 1 46 49, .edge 1 50 56, .singleton 1 9, .singleton 1 11, .singleton 1 21, .singleton 1 26]))))
          (.branch 4
            (.branch 10
              (.branch 0
                (.cover 1 [.tri 1 5 39 40, .tri 1 12 13 14, .tri 1 24 25 26, .tri 1 33 34 35, .tri 1 36 37 38, .tri 1 45 46 47, .tri 1 51 52 53, .tri 1 54 55 56, .edge 1 5 50, .edge 1 15 16, .edge 1 30 31, .singleton 1 20, .singleton 1 23, .singleton 1 29, .singleton 1 41])
                (.cover 1 [.tri 1 5 39 40, .tri 1 12 13 14, .tri 1 15 21 24, .tri 1 16 22 25, .tri 1 33 34 35, .tri 1 36 37 38, .tri 1 44 47 53, .tri 1 45 51 54, .tri 1 46 52 55, .edge 1 5 50, .edge 1 20 26, .edge 1 30 31, .singleton 1 23, .singleton 1 29, .singleton 1 41, .singleton 1 56]))
              (.cover 1 [.tri 1 0 21 22, .tri 1 5 39 40, .tri 1 9 36 37, .tri 1 11 54 55, .tri 1 12 13 14, .tri 1 15 16 17, .tri 1 24 25 26, .tri 1 27 28 29, .tri 1 33 34 35, .tri 1 44 47 53, .tri 1 48 49 50, .edge 1 5 9, .edge 1 11 20, .edge 1 30 31, .edge 1 38 41, .edge 1 45 46, .edge 1 51 52, .singleton 1 0, .singleton 1 23, .singleton 1 56]))
            (.cover 1 [.tri 1 0 21 22, .tri 1 1 24 25, .tri 1 5 39 40, .tri 1 8 51 52, .tri 1 9 36 37, .tri 1 10 27 28, .tri 1 10 48 49, .tri 1 11 54 55, .tri 1 12 13 14, .tri 1 15 16 17, .tri 1 18 19 20, .tri 1 29 32 38, .tri 1 33 34 35, .tri 1 42 43 44, .tri 1 45 46 47, .edge 1 0 1, .edge 1 5 9, .edge 1 8 11, .edge 1 23 26, .edge 1 30 31, .edge 1 50 56, .singleton 3 10, .singleton 1 41, .singleton 1 53])))))

theorem check_fu57OutDual :
    checkIndepBound (adjListBool fu57OutNbrs) fu57OutWeights (List.range 57) 27 fu57OutDualTree = true := by
  decide

/-- **Theorem 2.5(4):** Outward-hinge `G_{FU, 57}^{out}` (`198` edges) has exact
fractional chromatic number **`χ_f(G_{FU, 57}^{out}) = 32 / 9`**, demonstrating the exact
inward- vs outward-hinge chirality dichotomy (`311 / 86` vs `32 / 9`). -/
theorem fu57_out_chi_f_exact : HasFractionalChromaticNumber G_FU57_out (32 / 9) := by
  refine hasFractionalChromaticNumber_of_primal_dual
    (fractionalColoringOfCert (G := G_FU57_out) (adjListBool fu57OutNbrs) graphOfAdjList_adj
      9 fu57OutPrimalSets check_fu57OutPrimal) ?_
    (fractionalCliqueOfTree (G := G_FU57_out) (adjListBool fu57OutNbrs) graphOfAdjList_adj
      fu57OutWeights 27 (by decide) fu57OutDualTree check_fu57OutDual) ?_
  · rw [fractionalColoringOfCert_totalWeight]
    have hnum : (fu57OutPrimalSets.map Prod.snd).sum = 32 := by decide
    rw [hnum]; norm_num
  · rw [fractionalCliqueOfTree_totalWeight]
    have hsum : (∑ v : Fin 57, fu57OutWeights v.val) = 96 := by rw [sum_fin_nat_eq_range]; decide
    rw [hsum]; norm_num

/-- Strict fractional hierarchy across `M₇`, `G₂₆`, `G_{FU,57}^{out}`/`G_{par,177}`,
and inward-hinge `G_{FU,57}`, together with exact cross-edge & total collision gains. -/
theorem fractional_hierarchy_and_gains :
    (7 : ℚ) / 2 < 39 / 11 ∧
    (39 : ℚ) / 11 < 32 / 9 ∧
    (32 : ℚ) / 9 < 311 / 86 ∧
    (311 : ℚ) / 86 - 32 / 9 = 47 / 774 ∧
    (311 : ℚ) / 86 - 7 / 2 = 5 / 43 := by
  norm_num

end FisherUllman57Outward

end HadwigerNelson
