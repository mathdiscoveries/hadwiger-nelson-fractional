/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import HadwigerNelson.Basic
public import HadwigerNelson.AlgebraicUnitGraphs
public import HadwigerNelson.FractionalCertificates

public import Mathlib.Tactic.NormNum

/-!
# Compact Planar Unit-Distance Witnesses `G₂₃` (`25/7`) and `G_{AS29,69}` (`202/55`)

Pure-kernel Lean 4 (`0 sorry`, `0 native_decide`, standard axioms only) upgrade of the
two compact unit-distance witnesses in `ℚ(√3, √11)² ↪ ℝ²`:

1. **`G₂₃`** (`23` vertices, `60` edges): exact induced unit-distance embedding in
   `ℚ(√3, √11)² ↪ ℝ²` and exact zero-gap primal-dual `χ_f(G₂₃) = 25 / 7`, narrowing
   the minimal order `n*` of a planar unit-distance graph with `χ_f > 7 / 2` to `[10, 23]`.
2. **`G_{AS29,69}`** (`69` vertices, `246` edges): exact induced unit-distance embedding
   in `ℚ(√3, √11)² ↪ ℝ²` and exact zero-gap primal-dual `χ_f(G_{AS29,69}) = 202 / 55`.

Generated and checked by AI systems.
-/

@[expose] public section

namespace HadwigerNelson

/-- Helper: certify `BiquadZ.checkInducedBiquadZ` by splitting `List.finRange n` into 3 chunks. -/
theorem checkInducedBiquadZ_chunks {n D : ℕ} {adj : Nat → Nat → Bool}
    {pts : Fin n → BiquadZ × BiquadZ} {c1 c2 c3 : List (Fin n)}
    (hcat : List.finRange n = c1 ++ c2 ++ c3)
    (h1 : c1.all (fun u => (List.finRange n).all fun v =>
      if u.val < v.val then
        decide (pts u ≠ pts v) &&
          (adj u.val v.val == decide (BiquadZ.sqDistZ (pts u) (pts v) = ⟨(D : ℤ) ^ 2, 0, 0, 0⟩))
      else true) = true)
    (h2 : c2.all (fun u => (List.finRange n).all fun v =>
      if u.val < v.val then
        decide (pts u ≠ pts v) &&
          (adj u.val v.val == decide (BiquadZ.sqDistZ (pts u) (pts v) = ⟨(D : ℤ) ^ 2, 0, 0, 0⟩))
      else true) = true)
    (h3 : c3.all (fun u => (List.finRange n).all fun v =>
      if u.val < v.val then
        decide (pts u ≠ pts v) &&
          (adj u.val v.val == decide (BiquadZ.sqDistZ (pts u) (pts v) = ⟨(D : ℤ) ^ 2, 0, 0, 0⟩))
      else true) = true) :
    BiquadZ.checkInducedBiquadZ n D adj pts = true := by
  let pred : Fin n → Bool := fun u => (List.finRange n).all fun v =>
    if u.val < v.val then
      decide (pts u ≠ pts v) &&
        (adj u.val v.val == decide (BiquadZ.sqDistZ (pts u) (pts v) = ⟨(D : ℤ) ^ 2, 0, 0, 0⟩))
    else true
  change (List.finRange n).all pred = true
  rw [hcat, List.all_append, List.all_append]
  dsimp only [pred]
  rw [h1, h2, h3]
  rfl

/-- Helper: certify `checkPrimalCert` by splitting the independent-set list and vertex range in two. -/
theorem checkPrimalCert_split {n : ℕ} {adj : Nat → Nat → Bool} {denom : Nat}
    {sets1 sets2 : List (List Nat × Nat)} {r1 r2 : List Nat}
    (hden : 0 < denom)
    (hr : List.range n = r1 ++ r2)
    (hs1 : sets1.all (fun p => listAllBelow n p.1 && listIsIndepBool adj p.1) = true)
    (hs2 : sets2.all (fun p => listAllBelow n p.1 && listIsIndepBool adj p.1) = true)
    (hc1 : r1.all (fun v => decide (denom ≤ listCoverSum (sets1 ++ sets2) v)) = true)
    (hc2 : r2.all (fun v => decide (denom ≤ listCoverSum (sets1 ++ sets2) v)) = true) :
    checkPrimalCert n adj denom (sets1 ++ sets2) = true := by
  unfold checkPrimalCert
  rw [hr, List.all_append, List.all_append, decide_eq_true hden, hs1, hs2, hc1, hc2]
  rfl

/-! ## 1. Compact 23-Vertex Induced Unit-Distance Witness `G₂₃` (`25 / 7`) -/

section CompactG23

/-- Adjacency list of the 23-vertex, 60-edge induced planar unit-distance graph `G₂₃`. -/
def g23Nbrs : Nat → List Nat
  | 0 => [16, 17, 18, 21]
  | 1 => [6, 12, 15, 19, 22]
  | 2 => [3, 4, 7, 9, 14]
  | 3 => [2, 5, 8, 10, 15]
  | 4 => [2, 9, 11, 13, 18]
  | 5 => [3, 10, 12, 13, 18]
  | 6 => [1, 9, 13, 16, 21]
  | 7 => [2, 14, 16, 18, 19]
  | 8 => [3, 15, 17, 18, 19]
  | 9 => [2, 4, 6, 10, 16, 22]
  | 10 => [3, 5, 9, 17, 22]
  | 11 => [4, 14, 18, 20]
  | 12 => [1, 5, 15, 18, 20]
  | 13 => [4, 5, 6, 18, 21]
  | 14 => [2, 7, 11, 15, 21]
  | 15 => [1, 3, 8, 12, 14, 21]
  | 16 => [0, 6, 7, 9, 18]
  | 17 => [0, 8, 10, 18]
  | 18 => [0, 4, 5, 7, 8, 11, 12, 13, 16, 17, 19, 20]
  | 19 => [1, 7, 8, 18, 22]
  | 20 => [11, 12, 18, 22]
  | 21 => [0, 6, 13, 14, 15]
  | 22 => [1, 9, 10, 19, 20]
  | _ => []

theorem g23Nbrs_symm :
    ∀ u v : Fin 23, adjListBool g23Nbrs u.val v.val = adjListBool g23Nbrs v.val u.val :=
  checkAdjSymm_sound (by decide)

theorem g23Nbrs_irr : ∀ u : Fin 23, adjListBool g23Nbrs u.val u.val = false :=
  checkAdjIrr_sound (by decide)

/-- The compact 23-vertex, 60-edge induced unit-distance graph `G₂₃`. -/
abbrev G23 : SimpleGraph (Fin 23) :=
  graphOfAdjList 23 g23Nbrs g23Nbrs_symm g23Nbrs_irr

def ptsG23_Z12 (v : Fin 23) : BiquadZ × BiquadZ :=
  match v.val with
  | 0 => (⟨40, 0, 0, 0⟩, ⟨0, 6, 2, 0⟩)
  | 1 => (⟨26, 0, 0, 0⟩, ⟨0, 12, -2, 0⟩)
  | 2 => (⟨19, 0, 0, -1⟩, ⟨0, 5, -1, 0⟩)
  | 3 => (⟨19, 0, 0, 1⟩, ⟨0, 7, -1, 0⟩)
  | 4 => (⟨24, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩)
  | 5 => (⟨24, 0, 0, 0⟩, ⟨0, 12, 0, 0⟩)
  | 6 => (⟨23, 0, 0, -1⟩, ⟨0, 11, 1, 0⟩)
  | 7 => (⟨25, 0, 0, -1⟩, ⟨0, 11, -1, 0⟩)
  | 8 => (⟨25, 0, 0, 1⟩, ⟨0, 1, -1, 0⟩)
  | 9 => (⟨29, 0, 0, -1⟩, ⟨0, 5, 1, 0⟩)
  | 10 => (⟨29, 0, 0, 1⟩, ⟨0, 7, 1, 0⟩)
  | 11 => (⟨36, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩)
  | 12 => (⟨36, 0, 0, 0⟩, ⟨0, 12, 0, 0⟩)
  | 13 => (⟨18, 0, 0, 0⟩, ⟨0, 6, 0, 0⟩)
  | 14 => (⟨31, 0, 0, -1⟩, ⟨0, 5, -1, 0⟩)
  | 15 => (⟨31, 0, 0, 1⟩, ⟨0, 7, -1, 0⟩)
  | 16 => (⟨35, 0, 0, -1⟩, ⟨0, 11, 1, 0⟩)
  | 17 => (⟨35, 0, 0, 1⟩, ⟨0, 1, 1, 0⟩)
  | 18 => (⟨30, 0, 0, 0⟩, ⟨0, 6, 0, 0⟩)
  | 19 => (⟨20, 0, 0, 0⟩, ⟨0, 6, -2, 0⟩)
  | 20 => (⟨42, 0, 0, 0⟩, ⟨0, 6, 0, 0⟩)
  | 21 => (⟨28, 0, 0, 0⟩, ⟨0, 6, 2, 0⟩)
  | _ => (⟨32, 0, 0, 0⟩, ⟨0, 6, -2, 0⟩)

theorem check_ptsG23_Z12 :
    BiquadZ.checkInducedBiquadZ 23 12 (adjListBool g23Nbrs) ptsG23_Z12 = true := by
  decide

/-- Exact induced unit-distance embedding of `G₂₃` in `ℚ(√3, √11)²`. -/
theorem g23_in_BiquadK :
    IsInducedUnitDistanceEmbedding G23
      (fun v => ((ptsG23_Z12 v).1.toBiquadK 12, (ptsG23_Z12 v).2.toBiquadK 12)) :=
  BiquadZ.isInducedUDG_of_biquadZ (by decide) (adjListBool g23Nbrs) graphOfAdjList_adj
    ptsG23_Z12 check_ptsG23_Z12

/-- Unconditional induced Euclidean unit-distance embedding of `G₂₃` in `ℝ × ℝ`. -/
theorem g23_in_real :
    IsInducedUnitDistanceEmbedding G23
      (fun v => (BiquadK.toReal ((ptsG23_Z12 v).1.toBiquadK 12),
                 BiquadK.toReal ((ptsG23_Z12 v).2.toBiquadK 12))) :=
  BiquadZ.isInducedUDG_real_of_biquadZ (by decide) (adjListBool g23Nbrs) graphOfAdjList_adj
    ptsG23_Z12 check_ptsG23_Z12

def g23PrimalSets : List (List Nat × Nat) := [
  ([1, 2, 10, 18, 21], 23),
  ([3, 4, 6, 12, 14, 17, 22], 5),
  ([0, 4, 6, 7, 8, 12, 22], 3),
  ([4, 5, 14, 16, 17, 19, 20], 9),
  ([3, 9, 11, 12, 17, 19, 21], 14),
  ([1, 8, 10, 13, 14, 16, 20], 6),
  ([2, 10, 13, 15, 16, 19, 20], 17),
  ([0, 5, 6, 7, 11, 15, 22], 13),
  ([2, 6, 10, 15, 18], 10),
  ([4, 5, 6, 7, 15, 17, 22], 4),
  ([0, 1, 8, 9, 13, 14, 20], 1),
  ([1, 3, 9, 14, 18], 17),
  ([3, 4, 12, 16, 17, 21, 22], 10),
  ([0, 3, 9, 11, 12, 13, 19], 2),
  ([0, 7, 8, 9, 11, 12, 13], 22),
  ([3, 13, 14, 16, 17, 19, 20], 8),
  ([0, 4, 5, 6, 8, 14, 22], 10),
  ([1, 4, 5, 7, 8, 20, 21], 9),
  ([2, 6, 15, 18, 22], 6),
  ([0, 5, 6, 7, 8, 11, 22], 5),
  ([4, 5, 15, 16, 17, 19, 20], 6)
]

theorem check_g23Primal :
    checkPrimalCert 23 (adjListBool g23Nbrs) 56 g23PrimalSets = true := by
  decide

def g23Weights : Nat → Nat
  | 0 => 1
  | 1 => 1
  | 2 => 1
  | 3 => 1
  | 4 => 1
  | 5 => 1
  | 6 => 1
  | 7 => 1
  | 8 => 1
  | 9 => 1
  | 10 => 1
  | 11 => 1
  | 12 => 1
  | 13 => 1
  | 14 => 1
  | 15 => 1
  | 16 => 1
  | 17 => 1
  | 18 => 3
  | 19 => 1
  | 20 => 1
  | 21 => 1
  | 22 => 1
  | _ => 0

def g23DualTree : IndepBoundTree :=
  .branch 18
    (.cover 1 [.tri 1 9 10 22, .tri 1 14 15 21, .edge 1 1 6, .edge 1 2 3])
    (.branch 9
      (.branch 15
        (.cover 1 [.edge 1 0 17, .edge 1 5 13, .edge 1 7 19, .edge 1 11 20])
        (.branch 5
          (.branch 14
            (.cover 1 [.edge 1 0 17, .edge 1 1 19, .singleton 1 8, .singleton 1 20])
            (.cover 1 [.edge 1 0 21, .edge 1 1 19, .edge 1 11 20, .edge 1 8 17, .singleton 1 7]))
          (.branch 8
            (.cover 1 [.edge 1 0 21, .edge 1 1 12, .edge 1 7 14, .edge 1 11 20, .singleton 1 13])
            (.branch 14
              (.cover 1 [.edge 1 0 17, .edge 1 1 19, .edge 1 12 20, .singleton 1 3, .singleton 1 13])
              (.cover 1 [.edge 1 0 17, .edge 1 7 19, .edge 1 11 20, .edge 1 13 21, .edge 1 1 12, .singleton 1 3])))))
      (.branch 15
        (.branch 4
          (.cover 1 [.edge 1 5 10, .edge 1 6 16, .edge 1 20 22, .edge 1 0 17, .edge 1 7 19])
          (.branch 7
            (.cover 1 [.edge 1 0 17, .edge 1 6 13, .edge 1 11 20, .edge 1 5 10, .singleton 1 22])
            (.branch 10
              (.cover 1 [.edge 1 0 16, .edge 1 6 13, .edge 1 11 20, .singleton 1 2, .singleton 1 19])
              (.cover 1 [.edge 1 0 17, .edge 1 5 13, .edge 1 11 20, .edge 1 19 22, .edge 1 6 16, .singleton 1 2]))))
        (.branch 1
          (.branch 2
            (.cover 1 [.edge 1 0 16, .edge 1 8 17, .edge 1 11 20, .edge 1 5 10, .edge 1 13 21])
            (.cover 1 [.tri 1 3 5 10, .c5 1 0 16 7 14 21, .edge 1 4 13, .edge 1 8 17, .edge 1 11 20]))
          (.branch 2
            (.branch 0
              (.cover 1 [.c5 1 5 10 22 20 12, .edge 1 6 13, .edge 1 8 19, .singleton 1 11])
              (.branch 5
                (.cover 1 [.edge 1 6 16, .edge 1 8 17, .edge 1 11 20, .edge 1 19 22, .singleton 1 21])
                (.cover 1 [.tri 1 6 13 21, .c5 1 8 17 10 22 19, .edge 1 11 20, .singleton 1 12, .singleton 1 16])))
            (.branch 5
              (.branch 0
                (.cover 1 [.edge 1 4 11, .edge 1 8 19, .edge 1 7 14, .edge 1 20 22, .singleton 1 6])
                (.cover 1 [.c5 1 6 16 7 14 21, .edge 1 4 11, .edge 1 8 17, .edge 1 19 22, .singleton 1 20]))
              (.branch 21
                (.cover 1 [.c5 1 3 8 19 22 10, .edge 1 4 11, .edge 1 7 16, .edge 1 12 20, .singleton 1 17])
                (.branch 7
                  (.cover 1 [.edge 1 0 17, .edge 1 6 13, .edge 1 12 20, .edge 1 3 8, .edge 1 4 11, .edge 1 10 22])
                  (.cover 1 [.c5 1 3 8 19 22 10, .edge 1 0 17, .edge 1 11 14, .edge 1 12 20, .edge 1 4 13, .edge 1 6 16]))))))))

theorem check_g23Dual :
    checkIndepBound (adjListBool g23Nbrs) g23Weights (List.range 23) 7 g23DualTree = true := by
  decide

/-- Exact fractional chromatic number **`χ_f(G₂₃) = 25 / 7 > 32 / 9 > 39 / 11 > 7 / 2`**. -/
theorem g23_chi_f_exact : HasFractionalChromaticNumber G23 (25 / 7) := by
  refine hasFractionalChromaticNumber_of_primal_dual
    (fractionalColoringOfCert (G := G23) (adjListBool g23Nbrs) graphOfAdjList_adj
      56 g23PrimalSets check_g23Primal) ?_
    (fractionalCliqueOfTree (G := G23) (adjListBool g23Nbrs) graphOfAdjList_adj
      g23Weights 7 (by decide) g23DualTree check_g23Dual) ?_
  · rw [fractionalColoringOfCert_totalWeight]
    have hnum : (g23PrimalSets.map Prod.snd).sum = 200 := by decide
    rw [hnum]; norm_num
  · rw [fractionalCliqueOfTree_totalWeight]
    have hsum : (∑ v : Fin 23, g23Weights v.val) = 25 := by rw [sum_fin_nat_eq_range]; decide
    rw [hsum]; norm_num

end CompactG23

/-! ## 2. Compact 69-Vertex Induced Unit-Distance Witness `G_{AS29,69}` (`202 / 55`) -/

section CompactG69

/-- Adjacency list of the 69-vertex, 246-edge induced planar unit-distance graph `G_{AS29,69}`. -/
def g69Nbrs : Nat → List Nat
  | 0 => [2, 4, 5]
  | 1 => [3, 16, 23, 40, 59]
  | 2 => [0, 4, 16, 24, 41, 57, 59]
  | 3 => [1, 4, 10, 17, 25, 41, 42, 58]
  | 4 => [0, 2, 3, 7, 41, 43, 50]
  | 5 => [0, 12, 27, 43, 57]
  | 6 => [15, 18, 46, 47, 53, 61]
  | 7 => [4, 17, 29, 50, 63]
  | 8 => [13, 15, 29, 38, 61, 63, 68]
  | 9 => [13, 30, 39, 62, 68]
  | 10 => [3, 17, 18, 31, 33, 50, 61, 62, 68]
  | 11 => [19, 20, 27, 28, 31, 40, 41, 59]
  | 12 => [5, 21, 27, 29, 32, 41]
  | 13 => [8, 9, 15, 18, 36, 60, 68]
  | 14 => [28, 30, 39, 45, 55, 56, 64, 65, 66]
  | 15 => [6, 8, 13, 47, 49]
  | 16 => [1, 2, 17, 28, 35, 55, 59]
  | 17 => [3, 7, 10, 16, 29, 30, 36, 55, 68]
  | 18 => [6, 10, 13, 25, 34, 36, 61, 62]
  | 19 => [11, 22, 25, 31, 34, 65]
  | 20 => [11, 21, 23, 24, 31, 35, 44, 50, 59]
  | 21 => [12, 20, 25, 32, 33, 36, 43, 45, 50, 65]
  | 22 => [19, 26, 34, 40, 52]
  | 23 => [1, 20, 25, 35, 37, 40, 52]
  | 24 => [2, 20, 35, 38, 41, 53, 63, 67]
  | 25 => [3, 18, 19, 21, 23, 34, 36, 39, 41, 42, 53, 54, 65]
  | 26 => [22, 42, 54]
  | 27 => [5, 11, 12, 41, 55, 65]
  | 28 => [11, 14, 16, 30, 34, 35, 40, 41, 46, 61]
  | 29 => [7, 8, 12, 17, 36, 41, 47, 61]
  | 30 => [9, 14, 17, 28, 36, 42, 62]
  | 31 => [10, 11, 19, 20, 33, 44, 46, 52, 53, 55]
  | 32 => [12, 21, 45, 47, 48, 53, 55, 57]
  | 33 => [10, 21, 31, 45, 54, 56, 58]
  | 34 => [18, 19, 22, 25, 28, 46]
  | 35 => [16, 20, 23, 24, 28, 36, 46, 51, 66]
  | 36 => [13, 17, 18, 21, 25, 29, 30, 35, 47, 66]
  | 37 => [23, 39, 44, 51, 52]
  | 38 => [8, 24, 44, 49, 51, 53, 60]
  | 39 => [9, 14, 25, 37, 45, 53, 54, 60]
  | 40 => [1, 11, 22, 23, 28, 42, 52]
  | 41 => [2, 3, 4, 11, 12, 24, 25, 27, 28, 29, 53, 61, 64]
  | 42 => [3, 25, 26, 30, 40, 54, 62]
  | 43 => [4, 5, 21, 57, 58, 64, 65]
  | 44 => [20, 31, 37, 38, 45, 51, 61]
  | 45 => [14, 21, 32, 33, 39, 44, 48, 61, 64]
  | 46 => [6, 28, 31, 34, 35, 51, 52, 53]
  | 47 => [6, 15, 29, 32, 36, 53]
  | 48 => [32, 45, 60, 66, 67]
  | 49 => [15, 38, 60]
  | 50 => [4, 7, 10, 20, 21, 61, 63]
  | 51 => [35, 37, 38, 44, 46]
  | 52 => [22, 23, 31, 37, 40, 46, 54]
  | 53 => [6, 24, 25, 31, 32, 38, 39, 41, 46, 47, 55, 60, 68]
  | 54 => [25, 26, 33, 39, 42, 52, 56]
  | 55 => [14, 16, 17, 27, 31, 32, 53, 57, 65, 66]
  | 56 => [14, 33, 54, 58, 65]
  | 57 => [2, 5, 32, 43, 55, 64, 67]
  | 58 => [3, 33, 43, 56, 64]
  | 59 => [1, 2, 11, 16, 20]
  | 60 => [13, 38, 39, 48, 49, 53, 66]
  | 61 => [6, 8, 10, 18, 28, 29, 41, 44, 45, 50]
  | 62 => [9, 10, 18, 30, 42]
  | 63 => [7, 8, 24, 50, 68]
  | 64 => [14, 41, 43, 45, 57, 58, 67]
  | 65 => [14, 19, 21, 25, 27, 43, 55, 56]
  | 66 => [14, 35, 36, 48, 55, 60, 67]
  | 67 => [24, 48, 57, 64, 66]
  | 68 => [8, 9, 10, 13, 17, 53, 63]
  | _ => []

theorem g69Nbrs_symm :
    ∀ u v : Fin 69, adjListBool g69Nbrs u.val v.val = adjListBool g69Nbrs v.val u.val :=
  checkAdjSymm_sound (by decide)

theorem g69Nbrs_irr : ∀ u : Fin 69, adjListBool g69Nbrs u.val u.val = false :=
  checkAdjIrr_sound (by decide)

/-- The compact 69-vertex, 246-edge induced unit-distance graph `G_{AS29,69}`. -/
abbrev G_AS29_69 : SimpleGraph (Fin 69) :=
  graphOfAdjList 69 g69Nbrs g69Nbrs_symm g69Nbrs_irr

def ptsG69_Z12 (v : Fin 69) : BiquadZ × BiquadZ :=
  match v.val with
  | 0 => (⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩)
  | 1 => (⟨12, 0, 0, -2⟩, ⟨0, 10, 0, 0⟩)
  | 2 => (⟨12, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩)
  | 3 => (⟨12, 0, 0, 0⟩, ⟨0, 12, 0, 0⟩)
  | 4 => (⟨6, 0, 0, 0⟩, ⟨0, 6, 0, 0⟩)
  | 5 => (⟨3, 0, 0, 1⟩, ⟨0, 1, -3, 0⟩)
  | 6 => (⟨40, 0, 0, 0⟩, ⟨0, 6, 2, 0⟩)
  | 7 => (⟨11, 0, 0, 1⟩, ⟨0, 1, 1, 0⟩)
  | 8 => (⟨33, 0, 0, 1⟩, ⟨0, 1, 3, 0⟩)
  | 9 => (⟨33, 0, 0, 1⟩, ⟨0, 13, 3, 0⟩)
  | 10 => (⟨22, 0, 0, 0⟩, ⟨0, 12, 2, 0⟩)
  | 11 => (⟨13, 0, 0, -1⟩, ⟨0, 11, -1, 0⟩)
  | 12 => (⟨13, 0, 0, 1⟩, ⟨0, 1, -1, 0⟩)
  | 13 => (⟨39, 0, 0, 1⟩, ⟨0, 7, 3, 0⟩)
  | 14 => (⟨26, 0, 0, 0⟩, ⟨0, 12, -2, 0⟩)
  | 15 => (⟨45, 0, 0, 1⟩, ⟨0, 1, 3, 0⟩)
  | 16 => (⟨17, 0, 0, -1⟩, ⟨0, 5, 1, 0⟩)
  | 17 => (⟨17, 0, 0, 1⟩, ⟨0, 7, 1, 0⟩)
  | 18 => (⟨34, 0, 0, 0⟩, ⟨0, 12, 2, 0⟩)
  | 19 => (⟨19, 0, 0, -1⟩, ⟨0, 17, -1, 0⟩)
  | 20 => (⟨19, 0, 0, -1⟩, ⟨0, 5, -1, 0⟩)
  | 21 => (⟨19, 0, 0, 1⟩, ⟨0, 7, -1, 0⟩)
  | 22 => (⟨24, 0, 0, -2⟩, ⟨0, 22, 0, 0⟩)
  | 23 => (⟨24, 0, 0, -2⟩, ⟨0, 10, 0, 0⟩)
  | 24 => (⟨24, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩)
  | 25 => (⟨24, 0, 0, 0⟩, ⟨0, 12, 0, 0⟩)
  | 26 => (⟨24, 0, 0, 0⟩, ⟨0, 24, 0, 0⟩)
  | 27 => (⟨8, 0, 0, 0⟩, ⟨0, 6, -2, 0⟩)
  | 28 => (⟨23, 0, 0, -1⟩, ⟨0, 11, 1, 0⟩)
  | 29 => (⟨23, 0, 0, 1⟩, ⟨0, 1, 1, 0⟩)
  | 30 => (⟨23, 0, 0, 1⟩, ⟨0, 13, 1, 0⟩)
  | 31 => (⟨25, 0, 0, -1⟩, ⟨0, 11, -1, 0⟩)
  | 32 => (⟨25, 0, 0, 1⟩, ⟨0, 1, -1, 0⟩)
  | 33 => (⟨25, 0, 0, 1⟩, ⟨0, 13, -1, 0⟩)
  | 34 => (⟨29, 0, 0, -1⟩, ⟨0, 17, 1, 0⟩)
  | 35 => (⟨29, 0, 0, -1⟩, ⟨0, 5, 1, 0⟩)
  | 36 => (⟨29, 0, 0, 1⟩, ⟨0, 7, 1, 0⟩)
  | 37 => (⟨36, 0, 0, -2⟩, ⟨0, 10, 0, 0⟩)
  | 38 => (⟨36, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩)
  | 39 => (⟨36, 0, 0, 0⟩, ⟨0, 12, 0, 0⟩)
  | 40 => (⟨18, 0, 0, -2⟩, ⟨0, 16, 0, 0⟩)
  | 41 => (⟨18, 0, 0, 0⟩, ⟨0, 6, 0, 0⟩)
  | 42 => (⟨18, 0, 0, 0⟩, ⟨0, 18, 0, 0⟩)
  | 43 => (⟨9, 0, 0, 1⟩, ⟨0, 7, -3, 0⟩)
  | 44 => (⟨31, 0, 0, -1⟩, ⟨0, 5, -1, 0⟩)
  | 45 => (⟨31, 0, 0, 1⟩, ⟨0, 7, -1, 0⟩)
  | 46 => (⟨35, 0, 0, -1⟩, ⟨0, 11, 1, 0⟩)
  | 47 => (⟨35, 0, 0, 1⟩, ⟨0, 1, 1, 0⟩)
  | 48 => (⟨37, 0, 0, 1⟩, ⟨0, 1, -1, 0⟩)
  | 49 => (⟨48, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩)
  | 50 => (⟨16, 0, 0, 0⟩, ⟨0, 6, 2, 0⟩)
  | 51 => (⟨41, 0, 0, -1⟩, ⟨0, 5, 1, 0⟩)
  | 52 => (⟨30, 0, 0, -2⟩, ⟨0, 16, 0, 0⟩)
  | 53 => (⟨30, 0, 0, 0⟩, ⟨0, 6, 0, 0⟩)
  | 54 => (⟨30, 0, 0, 0⟩, ⟨0, 18, 0, 0⟩)
  | 55 => (⟨20, 0, 0, 0⟩, ⟨0, 6, -2, 0⟩)
  | 56 => (⟨20, 0, 0, 0⟩, ⟨0, 18, -2, 0⟩)
  | 57 => (⟨15, 0, 0, 1⟩, ⟨0, 1, -3, 0⟩)
  | 58 => (⟨15, 0, 0, 1⟩, ⟨0, 13, -3, 0⟩)
  | 59 => (⟨7, 0, 0, -1⟩, ⟨0, 5, -1, 0⟩)
  | 60 => (⟨42, 0, 0, 0⟩, ⟨0, 6, 0, 0⟩)
  | 61 => (⟨28, 0, 0, 0⟩, ⟨0, 6, 2, 0⟩)
  | 62 => (⟨28, 0, 0, 0⟩, ⟨0, 18, 2, 0⟩)
  | 63 => (⟨21, 0, 0, 1⟩, ⟨0, 1, 3, 0⟩)
  | 64 => (⟨21, 0, 0, 1⟩, ⟨0, 7, -3, 0⟩)
  | 65 => (⟨14, 0, 0, 0⟩, ⟨0, 12, -2, 0⟩)
  | 66 => (⟨32, 0, 0, 0⟩, ⟨0, 6, -2, 0⟩)
  | 67 => (⟨27, 0, 0, 1⟩, ⟨0, 1, -3, 0⟩)
  | _ => (⟨27, 0, 0, 1⟩, ⟨0, 7, 3, 0⟩)

def g69Chunk1 : List (Fin 69) := (List.finRange 69).take 23
def g69Chunk2 : List (Fin 69) := ((List.finRange 69).drop 23).take 23
def g69Chunk3 : List (Fin 69) := (List.finRange 69).drop 46

theorem check_ptsG69_Z12 :
    BiquadZ.checkInducedBiquadZ 69 12 (adjListBool g69Nbrs) ptsG69_Z12 = true :=
  checkInducedBiquadZ_chunks (c1 := g69Chunk1) (c2 := g69Chunk2) (c3 := g69Chunk3)
    (by decide) (by decide) (by decide) (by decide)

/-- Exact induced unit-distance embedding of `G_{AS29,69}` in `ℚ(√3, √11)²`. -/
theorem g69_in_BiquadK :
    IsInducedUnitDistanceEmbedding G_AS29_69
      (fun v => ((ptsG69_Z12 v).1.toBiquadK 12, (ptsG69_Z12 v).2.toBiquadK 12)) :=
  BiquadZ.isInducedUDG_of_biquadZ (by decide) (adjListBool g69Nbrs) graphOfAdjList_adj
    ptsG69_Z12 check_ptsG69_Z12

/-- Unconditional induced Euclidean unit-distance embedding of `G_{AS29,69}` in `ℝ × ℝ`. -/
theorem g69_in_real :
    IsInducedUnitDistanceEmbedding G_AS29_69
      (fun v => (BiquadK.toReal ((ptsG69_Z12 v).1.toBiquadK 12),
                 BiquadK.toReal ((ptsG69_Z12 v).2.toBiquadK 12))) :=
  BiquadZ.isInducedUDG_real_of_biquadZ (by decide) (adjListBool g69Nbrs) graphOfAdjList_adj
    ptsG69_Z12 check_ptsG69_Z12

def g69PrimalSets1 : List (List Nat × Nat) := [
  ([0, 1, 6, 7, 8, 9, 10, 19, 20, 36, 41, 42, 43, 45, 51, 52, 55, 56, 60, 67], 28),
  ([0, 1, 7, 8, 10, 11, 12, 24, 25, 26, 30, 37, 43, 45, 46, 47, 55, 56, 60], 4),
  ([0, 3, 6, 8, 12, 22, 23, 24, 28, 31, 36, 45, 50, 51, 54, 57, 59, 60, 62, 65], 12),
  ([0, 3, 7, 12, 14, 15, 16, 19, 20, 26, 33, 36, 48, 51, 52, 53, 57, 61, 62], 12),
  ([0, 3, 7, 12, 14, 16, 19, 20, 26, 33, 36, 43, 48, 49, 51, 52, 53, 61, 62], 2),
  ([0, 3, 7, 14, 15, 16, 24, 27, 31, 32, 34, 36, 40, 43, 51, 54, 60, 61, 62, 68], 12),
  ([0, 3, 7, 14, 16, 20, 26, 27, 33, 34, 36, 40, 48, 49, 51, 53, 57, 61, 62], 5),
  ([0, 3, 7, 14, 16, 20, 26, 27, 33, 34, 36, 43, 48, 49, 51, 52, 53, 61, 62], 1),
  ([0, 6, 7, 8, 10, 16, 20, 32, 34, 36, 39, 41, 42, 49, 51, 52, 58, 65, 67], 4),
  ([0, 6, 7, 8, 10, 16, 20, 34, 36, 40, 41, 45, 51, 54, 57, 58, 60, 65], 4),
  ([0, 6, 7, 8, 10, 19, 21, 26, 30, 35, 39, 41, 44, 48, 49, 52, 55, 56, 59], 2),
  ([0, 6, 7, 10, 16, 20, 32, 34, 36, 38, 39, 41, 42, 52, 58, 65, 67], 8),
  ([0, 6, 8, 12, 17, 24, 25, 26, 28, 31, 43, 45, 49, 50, 51, 56, 59, 62, 66], 2),
  ([0, 6, 8, 14, 16, 31, 32, 34, 36, 40, 41, 43, 50, 51, 54, 60, 62, 67], 12),
  ([0, 6, 8, 16, 31, 34, 36, 40, 41, 45, 50, 51, 54, 57, 58, 60, 62, 65], 2),
  ([0, 6, 12, 13, 17, 22, 24, 25, 28, 31, 43, 45, 49, 50, 51, 56, 59, 62, 66], 12),
  ([0, 6, 16, 23, 31, 34, 36, 41, 45, 50, 51, 54, 57, 58, 60, 62, 65, 68], 2),
  ([0, 7, 8, 10, 21, 26, 30, 34, 35, 39, 41, 44, 47, 48, 49, 52, 55, 56, 59], 1),
  ([0, 7, 9, 10, 14, 15, 16, 19, 20, 32, 36, 38, 40, 41, 43, 46, 54, 67], 20),
  ([0, 7, 10, 13, 21, 26, 30, 34, 35, 39, 40, 41, 44, 47, 48, 49, 55, 56, 59], 5),
  ([0, 8, 9, 17, 18, 22, 31, 35, 37, 41, 42, 45, 47, 50, 57, 58, 59, 60, 65], 20),
  ([0, 8, 17, 18, 22, 23, 33, 39, 41, 42, 44, 46, 47, 49, 50, 57, 59, 65, 66], 4),
  ([0, 8, 17, 18, 22, 31, 35, 37, 41, 45, 47, 50, 54, 57, 58, 59, 60, 65], 4),
  ([0, 8, 17, 24, 25, 26, 27, 28, 31, 43, 45, 47, 49, 50, 51, 56, 59, 62, 66], 1),
  ([0, 13, 14, 17, 21, 31, 34, 35, 37, 38, 40, 41, 47, 48, 54, 57, 58, 59, 62, 63], 32),
  ([0, 13, 17, 24, 25, 26, 27, 28, 31, 45, 47, 49, 50, 51, 56, 57, 59, 62, 66], 5),
  ([0, 14, 15, 16, 24, 25, 26, 27, 29, 32, 33, 40, 43, 44, 46, 50, 60, 62, 68], 4),
  ([1, 2, 5, 10, 11, 13, 14, 21, 29, 34, 35, 42, 44, 48, 49, 52, 53, 58, 63], 20),
  ([1, 2, 6, 7, 8, 9, 10, 12, 20, 25, 26, 28, 43, 45, 51, 52, 55, 56, 60, 67], 28),
  ([1, 2, 7, 8, 9, 10, 12, 19, 20, 28, 36, 42, 43, 45, 49, 51, 52, 53, 56, 67], 28)
]

def g69PrimalSets2 : List (List Nat × Nat) := [
  ([1, 2, 7, 11, 12, 13, 25, 26, 30, 33, 35, 38, 43, 47, 48, 52, 55, 61], 12),
  ([1, 4, 5, 6, 10, 11, 13, 25, 26, 29, 30, 35, 38, 45, 52, 55, 56, 67], 20),
  ([1, 4, 8, 9, 12, 17, 18, 20, 22, 28, 45, 49, 51, 53, 54, 57, 65, 66], 20),
  ([1, 4, 8, 10, 11, 12, 24, 25, 26, 30, 37, 45, 46, 47, 55, 56, 60], 8),
  ([1, 4, 11, 12, 14, 17, 22, 24, 25, 33, 46, 47, 57, 60, 61, 62], 4),
  ([1, 4, 11, 12, 22, 24, 25, 30, 33, 37, 46, 47, 55, 60, 61, 64, 68], 56),
  ([2, 3, 5, 7, 11, 13, 21, 26, 30, 34, 35, 38, 39, 47, 48, 52, 55, 56, 61, 64], 12),
  ([2, 3, 5, 11, 13, 26, 29, 30, 33, 34, 35, 44, 48, 49, 50, 52, 53, 64, 65], 4),
  ([2, 3, 7, 12, 15, 19, 20, 26, 33, 36, 38, 39, 40, 43, 46, 48, 55, 61, 62, 68], 12),
  ([2, 3, 9, 14, 15, 18, 19, 21, 27, 29, 35, 40, 44, 48, 53, 54], 4),
  ([2, 3, 9, 15, 18, 19, 21, 23, 27, 28, 29, 44, 53, 54, 63, 64, 66], 56),
  ([2, 3, 9, 18, 19, 20, 26, 27, 28, 29, 43, 45, 49, 51, 52, 53, 56, 63, 66], 4),
  ([2, 3, 9, 18, 19, 20, 27, 28, 29, 43, 45, 49, 51, 53, 54, 63, 66], 8),
  ([2, 7, 10, 12, 13, 20, 25, 26, 30, 37, 38, 40, 43, 45, 46, 47, 55, 56], 4),
  ([2, 7, 12, 13, 20, 25, 26, 30, 33, 37, 38, 40, 43, 46, 47, 48, 55, 61], 2),
  ([2, 7, 12, 20, 25, 26, 30, 33, 37, 38, 40, 46, 47, 48, 55, 61, 64, 68], 2),
  ([2, 14, 15, 17, 20, 25, 26, 27, 32, 33, 37, 38, 40, 43, 46, 61, 62, 63], 4),
  ([2, 14, 15, 17, 20, 25, 26, 27, 32, 33, 37, 40, 43, 46, 60, 61, 62, 63, 67], 20),
  ([3, 5, 11, 15, 16, 18, 22, 23, 24, 29, 30, 32, 33, 39, 44, 46, 50, 64, 65, 66, 68], 76),
  ([4, 5, 6, 10, 13, 19, 21, 24, 28, 29, 39, 42, 44, 48, 49, 52, 55, 56, 59, 64], 12),
  ([4, 5, 10, 11, 13, 14, 21, 29, 34, 35, 42, 44, 48, 49, 52, 53, 58, 63], 4),
  ([4, 8, 9, 17, 18, 19, 21, 27, 28, 42, 44, 49, 52, 53, 56, 57, 59, 66], 12),
  ([4, 8, 17, 18, 21, 22, 23, 24, 27, 28, 31, 39, 42, 47, 49, 51, 56, 57, 59, 66], 12),
  ([4, 10, 13, 19, 20, 27, 28, 29, 42, 45, 49, 51, 52, 53, 56, 57, 63, 66], 4),
  ([4, 10, 13, 19, 21, 23, 27, 28, 29, 42, 44, 49, 53, 56, 59, 63, 64, 66], 2),
  ([4, 10, 13, 19, 21, 27, 28, 29, 42, 44, 49, 52, 53, 56, 57, 59, 63, 66], 2),
  ([4, 13, 14, 17, 21, 27, 34, 35, 37, 40, 48, 49, 53, 54, 57, 58, 59, 61, 62, 63], 32),
  ([4, 13, 14, 17, 25, 26, 27, 31, 35, 37, 38, 40, 47, 48, 57, 58, 59, 61, 62, 63], 32),
  ([5, 6, 7, 8, 10, 19, 21, 26, 30, 35, 39, 40, 41, 44, 48, 49, 55, 56, 59], 12),
  ([5, 6, 13, 17, 31, 32, 34, 35, 38, 39, 41, 42, 50, 59, 65, 67], 4),
  ([5, 6, 16, 23, 31, 32, 34, 36, 38, 39, 41, 42, 50, 58, 65, 67, 68], 56)
]

def g69PrimalSets : List (List Nat × Nat) := g69PrimalSets1 ++ g69PrimalSets2

theorem check_g69Primal :
    checkPrimalCert 69 (adjListBool g69Nbrs) 220 g69PrimalSets = true :=
  show checkPrimalCert 69 (adjListBool g69Nbrs) 220 (g69PrimalSets1 ++ g69PrimalSets2) = true from
  checkPrimalCert_split (sets1 := g69PrimalSets1) (sets2 := g69PrimalSets2)
    (r1 := List.range 35) (r2 := List.range' 35 34)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

def g69Weights : Nat → Nat
  | 0 => 8
  | 1 => 0
  | 2 => 20
  | 3 => 18
  | 4 => 20
  | 5 => 8
  | 6 => 20
  | 7 => 6
  | 8 => 6
  | 9 => 0
  | 10 => 24
  | 11 => 24
  | 12 => 20
  | 13 => 6
  | 14 => 24
  | 15 => 8
  | 16 => 15
  | 17 => 24
  | 18 => 24
  | 19 => 20
  | 20 => 24
  | 21 => 33
  | 22 => 8
  | 23 => 6
  | 24 => 18
  | 25 => 68
  | 26 => 8
  | 27 => 20
  | 28 => 33
  | 29 => 24
  | 30 => 15
  | 31 => 33
  | 32 => 24
  | 33 => 15
  | 34 => 20
  | 35 => 24
  | 36 => 33
  | 37 => 0
  | 38 => 20
  | 39 => 18
  | 40 => 6
  | 41 => 68
  | 42 => 20
  | 43 => 6
  | 44 => 15
  | 45 => 24
  | 46 => 24
  | 47 => 20
  | 48 => 6
  | 49 => 8
  | 50 => 15
  | 51 => 6
  | 52 => 6
  | 53 => 68
  | 54 => 20
  | 55 => 33
  | 56 => 6
  | 57 => 6
  | 58 => 0
  | 59 => 6
  | 60 => 20
  | 61 => 33
  | 62 => 6
  | 63 => 0
  | 64 => 6
  | 65 => 24
  | 66 => 15
  | 67 => 0
  | 68 => 6
  | _ => 0

def g69DualSub_0 : IndepBoundTree :=
  .branch 31
    (.cover 1 [.tri 6 7 17 29, .tri 6 32 45 48, .tri 8 0 2 4, .tri 8 5 12 27, .tri 8 6 15 47, .tri 8 38 49 60, .tri 6 8 13 68, .tri 6 43 57 64, .edge 18 17 29, .edge 18 32 45, .edge 12 4 50, .edge 12 60 66, .edge 12 6 47, .edge 12 12 27, .edge 6 2 59, .edge 6 38 51, .edge 8 22 26, .edge 6 2 24, .edge 6 24 38, .singleton 6 24, .singleton 3 50, .singleton 6 56, .singleton 6 62, .singleton 3 66])
    (.branch 55
      (.branch 10
        (.branch 29
          (.cover 1 [.tri 8 0 2 4, .tri 8 38 49 60, .tri 6 38 44 51, .c5 6 38 44 45 48 60, .edge 8 6 15, .edge 8 22 26, .edge 6 5 43, .edge 6 13 60, .edge 18 20 24, .edge 6 20 59, .edge 12 2 4, .edge 6 45 64, .edge 3 44 45, .singleton 2 5, .singleton 12 6, .singleton 9 45, .singleton 6 52, .singleton 6 56])
          (.cover 1 [.tri 8 0 2 4, .tri 8 6 15 47, .tri 8 38 49 60, .tri 6 38 44 51, .c5 6 38 44 45 48 60, .edge 8 5 12, .edge 12 6 47, .edge 6 4 7, .edge 8 22 26, .edge 6 8 13, .edge 18 20 24, .edge 6 20 59, .edge 6 45 64, .edge 3 44 45, .edge 6 2 4, .singleton 6 2, .singleton 12 12, .singleton 6 43, .singleton 9 45, .singleton 6 52, .singleton 6 56, .singleton 6 60]))
        (.cover 1 [.tri 8 0 2 4, .tri 8 6 15 47, .tri 8 38 49 60, .tri 6 4 7 50, .tri 6 38 44 51, .tri 6 8 13 68, .c5 6 2 4 50 20 24, .c5 6 38 44 45 48 60, .edge 12 6 47, .edge 3 20 50, .edge 6 33 56, .edge 8 22 26, .edge 20 12 29, .edge 9 33 45, .edge 12 20 24, .edge 3 20 59, .edge 6 45 64, .edge 3 44 45, .edge 6 5 43, .edge 3 2 59, .singleton 3 2, .singleton 2 5, .singleton 4 29, .singleton 6 52, .singleton 6 60, .singleton 6 62]))
      (.branch 10
        (.cover 1 [.tri 6 32 45 48, .tri 8 0 2 4, .tri 8 5 12 27, .tri 8 6 15 47, .tri 8 38 49 60, .tri 6 38 44 51, .tri 6 43 57 64, .edge 12 60 66, .edge 12 6 47, .edge 12 12 27, .edge 8 22 26, .edge 18 32 45, .edge 6 7 29, .edge 6 20 59, .edge 12 2 4, .edge 6 8 13, .edge 18 20 24, .edge 6 38 44, .singleton 18 29, .singleton 3 44, .singleton 6 52, .singleton 6 56, .singleton 3 66])
        (.cover 1 [.tri 6 7 17 29, .tri 6 32 45 48, .tri 8 0 2 4, .tri 8 5 12 27, .tri 8 6 15 47, .tri 8 38 49 60, .tri 6 38 44 51, .tri 6 8 13 68, .tri 6 43 57 64, .c5 12 2 4 50 20 24, .edge 18 17 29, .edge 12 60 66, .edge 12 6 47, .edge 12 12 27, .edge 6 33 56, .edge 6 20 59, .edge 8 22 26, .edge 3 20 50, .edge 9 33 45, .edge 3 20 24, .edge 3 24 38, .edge 9 32 45, .edge 3 38 44, .singleton 9 32, .singleton 6 44, .singleton 6 52, .singleton 6 62, .singleton 3 66])))

def g69DualSub_1 : IndepBoundTree :=
  .branch 61
    (.branch 14
      (.branch 32
        (.cover 1 [.tri 8 0 2 4, .tri 8 38 49 60, .tri 6 2 16 59, .c5 6 2 4 7 17 16, .edge 8 5 27, .edge 8 22 26, .edge 6 13 15, .edge 6 4 43, .edge 18 24 35, .edge 6 35 51, .edge 6 17 68, .edge 12 38 60, .edge 3 16 17, .singleton 2 15, .singleton 9 17, .singleton 12 27, .singleton 6 40, .singleton 6 62])
        (.cover 1 [.tri 8 0 2 4, .tri 8 5 12 27, .tri 8 38 49 60, .tri 6 2 16 59, .c5 6 2 4 7 17 16, .edge 8 15 47, .edge 12 12 27, .edge 6 48 60, .edge 8 22 26, .edge 6 4 43, .edge 18 24 35, .edge 6 35 51, .edge 6 17 68, .edge 3 16 17, .edge 6 38 60, .singleton 6 13, .singleton 9 17, .singleton 6 38, .singleton 6 40, .singleton 12 47, .singleton 6 57, .singleton 6 62]))
      (.cover 1 [.tri 8 0 2 4, .tri 8 5 12 27, .tri 8 38 49 60, .tri 6 2 16 59, .tri 6 48 60 66, .tri 6 43 57 64, .c5 6 2 4 7 17 16, .c5 6 24 35 66 60 38, .edge 12 12 27, .edge 6 30 62, .edge 3 35 66, .edge 8 22 26, .edge 20 32 47, .edge 9 17 30, .edge 12 24 35, .edge 6 17 68, .edge 3 35 51, .edge 3 16 17, .edge 6 13 15, .edge 3 38 51, .singleton 6 4, .singleton 2 15, .singleton 4 32, .singleton 3 38, .singleton 6 40, .singleton 6 56]))
    (.branch 14
      (.cover 1 [.tri 6 7 17 29, .tri 8 0 2 4, .tri 8 5 12 27, .tri 8 6 15 47, .tri 8 38 49 60, .tri 6 2 16 59, .tri 6 8 13 68, .edge 12 4 50, .edge 12 6 47, .edge 12 12 27, .edge 8 22 26, .edge 18 17 29, .edge 6 32 48, .edge 6 35 51, .edge 12 38 60, .edge 6 43 57, .edge 18 24 35, .edge 6 2 16, .singleton 3 16, .singleton 18 32, .singleton 6 40, .singleton 3 50, .singleton 6 62])
      (.cover 1 [.tri 6 7 17 29, .tri 6 32 45 48, .tri 8 0 2 4, .tri 8 5 12 27, .tri 8 6 15 47, .tri 8 38 49 60, .tri 6 2 16 59, .tri 6 8 13 68, .tri 6 43 57 64, .c5 12 24 35 66 60 38, .edge 18 32 45, .edge 12 4 50, .edge 12 6 47, .edge 12 12 27, .edge 6 30 62, .edge 6 35 51, .edge 8 22 26, .edge 3 35 66, .edge 9 17 30, .edge 3 24 35, .edge 3 2 24, .edge 9 17 29, .edge 3 2 16, .singleton 6 16, .singleton 9 29, .singleton 6 40, .singleton 3 50, .singleton 6 56]))

def g69DualSub_2 : IndepBoundTree :=
  .branch 20
    (.cover 1 [.tri 8 0 2 4, .tri 8 38 49 60, .tri 6 22 40 52, .edge 6 46 51, .edge 8 5 12, .edge 8 15 47, .edge 12 2 4, .edge 6 30 62, .edge 6 33 56, .edge 6 48 60, .edge 6 13 68, .edge 6 43 64, .edge 2 22 26, .edge 6 38 60, .singleton 6 7, .singleton 12 12, .singleton 6 26, .singleton 9 30, .singleton 9 33, .singleton 6 38, .singleton 18 46, .singleton 12 47])
    (.branch 35
      (.cover 1 [.tri 8 0 2 4, .tri 8 38 49 60, .tri 6 22 40 52, .edge 6 11 59, .edge 8 5 12, .edge 8 15 47, .edge 12 38 60, .edge 6 30 62, .edge 6 33 56, .edge 6 4 7, .edge 6 13 68, .edge 6 43 64, .edge 2 22 26, .edge 6 2 4, .singleton 6 2, .singleton 18 11, .singleton 12 12, .singleton 6 26, .singleton 9 30, .singleton 9 33, .singleton 12 47, .singleton 6 48])
      (.branch 11
        (.cover 1 [.tri 8 0 2 4, .tri 8 38 49 60, .edge 8 5 12, .edge 8 15 47, .edge 6 30 62, .edge 6 33 56, .edge 6 4 7, .edge 6 48 60, .edge 8 22 26, .edge 6 13 68, .edge 6 43 64, .edge 12 2 24, .edge 6 24 38, .edge 6 46 51, .edge 6 46 52, .edge 6 38 60, .singleton 6 4, .singleton 12 12, .singleton 9 30, .singleton 9 33, .singleton 12 46, .singleton 12 47])
        (.cover 1 [.tri 8 0 2 4, .tri 8 38 49 60, .tri 6 22 40 52, .edge 6 46 51, .edge 8 5 12, .edge 8 15 47, .edge 6 30 62, .edge 6 33 56, .edge 6 2 59, .edge 6 4 7, .edge 6 48 60, .edge 6 13 68, .edge 6 43 64, .edge 2 22 26, .edge 6 2 24, .edge 12 24 38, .singleton 6 4, .singleton 12 12, .singleton 6 26, .singleton 9 30, .singleton 9 33, .singleton 18 46, .singleton 12 47, .singleton 6 60])))

def g69DualSub_3 : IndepBoundTree :=
  .branch 29
    (.cover 1 [.tri 8 0 2 4, .tri 8 38 49 60, .tri 6 22 40 52, .edge 12 2 4, .edge 6 30 62, .edge 6 33 56, .edge 6 5 43, .edge 2 22 26, .edge 20 6 46, .edge 6 10 68, .edge 6 45 48, .edge 6 45 64, .edge 4 46 51, .edge 12 38 60, .edge 6 13 15, .edge 9 10 33, .singleton 2 5, .singleton 9 10, .singleton 2 15, .singleton 6 26, .singleton 9 30, .singleton 12 45, .singleton 2 51])
    (.cover 1 [.tri 8 0 2 4, .tri 8 6 15 47, .tri 8 38 49 60, .tri 6 22 40 52, .tri 6 8 13 68, .edge 8 5 12, .edge 12 2 4, .edge 12 6 47, .edge 6 30 62, .edge 6 33 56, .edge 2 22 26, .edge 9 10 33, .edge 6 45 48, .edge 6 45 64, .edge 6 46 51, .edge 12 38 60, .singleton 6 7, .singleton 15 10, .singleton 12 12, .singleton 6 26, .singleton 9 30, .singleton 6 43, .singleton 12 45, .singleton 18 46])

def g69DualSub_4 : IndepBoundTree :=
  .branch 29
    (.cover 1 [.tri 6 35 46 51, .tri 8 0 2 4, .tri 8 38 49 60, .tri 6 22 40 52, .c5 6 38 44 45 48 60, .edge 6 11 59, .edge 6 5 43, .edge 2 22 26, .edge 18 6 46, .edge 18 24 35, .edge 2 6 15, .edge 9 44 45, .edge 12 2 4, .edge 6 45 64, .edge 6 13 15, .edge 6 38 60, .singleton 2 5, .singleton 18 11, .singleton 6 26, .singleton 15 30, .singleton 3 45, .singleton 6 56])
    (.branch 46
      (.cover 1 [.tri 8 0 2 4, .tri 8 38 49 60, .tri 6 8 13 15, .c5 6 38 44 45 48 60, .edge 8 5 12, .edge 2 15 47, .edge 6 4 7, .edge 8 22 26, .edge 6 38 60, .edge 12 2 24, .edge 6 11 40, .edge 6 11 59, .edge 9 44 45, .edge 6 45 64, .edge 6 4 43, .singleton 12 11, .singleton 12 12, .singleton 6 24, .singleton 15 30, .singleton 3 45, .singleton 18 47, .singleton 6 56])
      (.branch 45
        (.cover 1 [.tri 8 0 2 4, .tri 8 6 15 47, .tri 8 38 49 60, .tri 6 22 40 52, .edge 6 11 59, .edge 8 5 12, .edge 12 6 47, .edge 6 4 7, .edge 2 22 26, .edge 18 24 35, .edge 6 35 51, .edge 12 38 60, .edge 6 4 43, .edge 6 8 13, .singleton 12 2, .singleton 18 11, .singleton 12 12, .singleton 6 26, .singleton 15 30, .singleton 6 56])
        (.cover 1 [.tri 8 0 2 4, .tri 8 6 15 47, .tri 8 38 49 60, .tri 6 38 44 51, .tri 6 22 40 52, .edge 18 24 35, .edge 6 11 59, .edge 8 5 12, .edge 12 6 47, .edge 6 4 7, .edge 6 48 60, .edge 6 38 44, .edge 6 43 64, .edge 2 22 26, .edge 6 13 60, .edge 6 2 4, .singleton 6 2, .singleton 6 8, .singleton 18 11, .singleton 12 12, .singleton 6 26, .singleton 15 30, .singleton 6 35, .singleton 3 44, .singleton 6 56])))

def g69DualSub_5 : IndepBoundTree :=
  .branch 29
    (.branch 45
      (.cover 1 [.tri 6 35 46 51, .tri 8 0 2 4, .tri 8 38 49 60, .tri 6 22 40 52, .edge 6 11 59, .edge 12 4 50, .edge 6 30 62, .edge 6 5 43, .edge 6 13 68, .edge 2 22 26, .edge 18 6 46, .edge 18 24 35, .edge 2 6 15, .edge 12 38 60, .singleton 12 2, .singleton 2 5, .singleton 18 11, .singleton 6 15, .singleton 6 26, .singleton 9 30, .singleton 3 50, .singleton 6 56])
      (.branch 46
        (.cover 1 [.tri 8 0 2 4, .tri 8 38 49 60, .edge 12 4 50, .edge 12 38 44, .edge 6 30 62, .edge 6 33 56, .edge 6 48 60, .edge 8 22 26, .edge 6 5 43, .edge 6 13 15, .edge 12 2 24, .edge 6 11 40, .edge 6 11 59, .singleton 2 5, .singleton 12 11, .singleton 2 15, .singleton 6 24, .singleton 9 30, .singleton 9 33, .singleton 3 44, .singleton 3 50, .singleton 6 60, .singleton 6 64, .singleton 6 68])
        (.cover 1 [.tri 8 0 2 4, .tri 8 38 49 60, .tri 6 38 44 51, .tri 6 22 40 52, .edge 18 24 35, .edge 6 11 59, .edge 8 6 15, .edge 12 4 50, .edge 6 30 62, .edge 6 33 56, .edge 6 48 60, .edge 6 38 44, .edge 6 5 43, .edge 6 13 68, .edge 2 22 26, .singleton 12 2, .singleton 2 5, .singleton 12 6, .singleton 18 11, .singleton 6 26, .singleton 9 30, .singleton 9 33, .singleton 6 35, .singleton 3 44, .singleton 3 50, .singleton 6 60, .singleton 6 64])))
    (.branch 45
      (.branch 46
        (.cover 1 [.tri 8 0 2 4, .tri 8 38 49 60, .tri 6 4 7 50, .tri 6 8 13 15, .edge 8 5 12, .edge 12 38 60, .edge 2 15 47, .edge 6 30 62, .edge 8 22 26, .edge 6 4 50, .edge 12 2 24, .edge 6 11 40, .edge 6 11 59, .singleton 12 11, .singleton 12 12, .singleton 6 24, .singleton 9 30, .singleton 6 43, .singleton 18 47, .singleton 3 50, .singleton 6 56, .singleton 6 68])
        (.cover 1 [.tri 8 0 2 4, .tri 8 6 15 47, .tri 8 38 49 60, .tri 6 4 7 50, .tri 6 22 40 52, .tri 6 8 13 68, .edge 6 11 59, .edge 8 5 12, .edge 12 6 47, .edge 12 38 60, .edge 6 30 62, .edge 6 4 50, .edge 2 22 26, .edge 18 24 35, .edge 6 35 51, .singleton 12 2, .singleton 18 11, .singleton 12 12, .singleton 6 26, .singleton 9 30, .singleton 6 43, .singleton 3 50, .singleton 6 56]))
      (.branch 46
        (.cover 1 [.tri 8 0 2 4, .tri 8 38 49 60, .tri 6 4 7 50, .tri 6 8 13 15, .edge 8 5 12, .edge 12 38 44, .edge 2 15 47, .edge 6 30 62, .edge 6 33 56, .edge 6 48 60, .edge 8 22 26, .edge 6 4 50, .edge 6 43 64, .edge 12 2 24, .edge 6 11 40, .edge 6 11 59, .singleton 12 11, .singleton 12 12, .singleton 6 24, .singleton 9 30, .singleton 9 33, .singleton 3 44, .singleton 18 47, .singleton 3 50, .singleton 6 60, .singleton 6 68])
        (.cover 1 [.tri 8 0 2 4, .tri 8 6 15 47, .tri 8 38 49 60, .tri 6 4 7 50, .tri 6 38 44 51, .tri 6 22 40 52, .tri 6 8 13 68, .edge 18 24 35, .edge 6 11 59, .edge 8 5 12, .edge 12 6 47, .edge 6 30 62, .edge 6 33 56, .edge 6 48 60, .edge 6 4 50, .edge 6 38 44, .edge 6 43 64, .edge 2 22 26, .singleton 12 2, .singleton 18 11, .singleton 12 12, .singleton 6 26, .singleton 9 30, .singleton 9 33, .singleton 6 35, .singleton 3 44, .singleton 3 50, .singleton 6 60])))

def g69DualSub_6 : IndepBoundTree :=
  .branch 35
    (.branch 32
      (.cover 1 [.tri 8 0 2 4, .tri 8 38 49 60, .tri 6 22 40 52, .edge 12 38 60, .edge 6 30 62, .edge 6 33 56, .edge 6 13 15, .edge 2 22 26, .edge 20 11 27, .edge 6 7 17, .edge 4 11 59, .edge 6 14 64, .edge 6 17 68, .edge 12 2 4, .edge 6 5 43, .edge 9 14 30, .singleton 2 5, .singleton 9 14, .singleton 2 15, .singleton 12 17, .singleton 6 26, .singleton 9 33, .singleton 2 59])
      (.cover 1 [.tri 8 0 2 4, .tri 8 5 12 27, .tri 8 38 49 60, .tri 6 22 40 52, .tri 6 43 57 64, .edge 8 15 47, .edge 12 12 27, .edge 12 38 60, .edge 6 30 62, .edge 6 33 56, .edge 2 22 26, .edge 9 14 30, .edge 6 7 17, .edge 6 11 59, .edge 6 17 68, .edge 12 2 4, .singleton 18 11, .singleton 6 13, .singleton 15 14, .singleton 12 17, .singleton 6 26, .singleton 9 33, .singleton 12 47, .singleton 6 48]))
    (.branch 11
      (.cover 1 [.tri 8 0 2 4, .tri 8 38 49 60, .tri 6 48 60 66, .tri 6 5 43 57, .c5 6 2 4 7 17 16, .edge 6 14 64, .edge 2 5 12, .edge 6 30 62, .edge 6 33 56, .edge 8 22 26, .edge 6 2 4, .edge 18 12 32, .edge 6 32 47, .edge 9 14 66, .edge 12 24 38, .edge 6 46 51, .edge 6 46 52, .edge 8 15 47, .edge 9 16 17, .edge 6 17 68, .edge 9 14 30, .edge 6 13 60, .singleton 3 17, .singleton 6 24, .singleton 9 33, .singleton 12 46, .singleton 6 47])
      (.branch 14
        (.branch 32
          (.cover 1 [.tri 8 0 2 4, .tri 8 38 49 60, .tri 6 2 16 59, .tri 6 22 40 52, .c5 6 2 4 7 17 16, .edge 18 20 24, .edge 6 46 51, .edge 8 5 27, .edge 3 16 17, .edge 6 13 15, .edge 6 4 43, .edge 2 22 26, .edge 6 17 68, .edge 12 38 60, .singleton 2 15, .singleton 9 17, .singleton 6 20, .singleton 6 26, .singleton 12 27, .singleton 15 33, .singleton 18 46, .singleton 6 62])
          (.branch 17
            (.cover 1 [.tri 8 0 2 4, .tri 8 5 12 27, .tri 8 38 49 60, .tri 6 22 40 52, .edge 6 46 51, .edge 8 15 47, .edge 12 12 27, .edge 6 48 60, .edge 2 22 26, .edge 18 20 24, .edge 6 20 59, .edge 12 2 4, .edge 6 13 60, .edge 6 43 57, .singleton 6 26, .singleton 15 33, .singleton 12 38, .singleton 18 46, .singleton 12 47, .singleton 6 62])
            (.cover 1 [.tri 8 0 2 4, .tri 8 5 12 27, .tri 8 38 49 60, .tri 6 2 16 59, .tri 6 22 40 52, .edge 18 20 24, .edge 6 46 51, .edge 8 15 47, .edge 12 12 27, .edge 6 4 7, .edge 6 48 60, .edge 6 2 16, .edge 6 13 68, .edge 2 22 26, .edge 6 4 43, .edge 6 38 60, .singleton 3 16, .singleton 6 20, .singleton 6 26, .singleton 15 33, .singleton 6 38, .singleton 18 46, .singleton 12 47, .singleton 6 57, .singleton 6 62])))
        (.cover 1 [.tri 8 0 2 4, .tri 8 5 12 27, .tri 8 38 49 60, .tri 6 2 16 59, .tri 6 48 60 66, .tri 6 22 40 52, .tri 6 43 57 64, .c5 6 2 4 7 17 16, .edge 18 20 24, .edge 6 46 51, .edge 12 12 27, .edge 3 16 17, .edge 6 30 62, .edge 6 33 56, .edge 6 60 66, .edge 2 22 26, .edge 20 32 47, .edge 9 17 30, .edge 6 17 68, .edge 6 13 15, .singleton 6 4, .singleton 2 15, .singleton 6 20, .singleton 6 26, .singleton 4 32, .singleton 9 33, .singleton 12 38, .singleton 18 46, .singleton 3 66])))

def g69DualSub_7 : IndepBoundTree :=
  .branch 20
    (.cover 1 [.tri 6 14 45 64, .tri 6 32 45 48, .tri 8 0 2 4, .tri 8 5 12 27, .tri 8 6 15 47, .tri 8 38 49 60, .tri 6 22 40 52, .edge 12 12 27, .edge 2 22 26, .edge 12 6 46, .edge 15 14 66, .edge 12 32 47, .edge 6 46 51, .edge 12 33 45, .edge 12 2 4, .edge 3 14 56, .edge 3 33 56, .edge 6 8 38, .edge 6 13 60, .edge 6 43 57, .edge 6 38 60, .singleton 6 26, .singleton 6 32, .singleton 6 46, .singleton 6 62])
    (.branch 45
      (.cover 1 [.tri 6 35 46 51, .tri 8 0 2 4, .tri 8 5 12 27, .tri 8 6 15 47, .tri 8 38 49 60, .tri 6 22 40 52, .c5 12 24 35 66 60 38, .edge 12 4 50, .edge 12 6 47, .edge 12 12 27, .edge 6 8 13, .edge 2 22 26, .edge 3 35 66, .edge 6 11 59, .edge 3 35 46, .edge 6 2 24, .edge 6 2 57, .singleton 18 11, .singleton 6 26, .singleton 6 43, .singleton 15 46, .singleton 3 50, .singleton 6 56, .singleton 6 62])
      (.branch 32
        (.cover 1 [.tri 6 35 46 51, .tri 8 0 2 4, .tri 8 38 49 60, .tri 6 8 13 15, .tri 6 22 40 52, .c5 12 24 35 66 60 38, .edge 12 4 50, .edge 2 6 15, .edge 6 33 56, .edge 2 22 26, .edge 20 11 27, .edge 18 6 46, .edge 4 11 59, .edge 6 14 64, .edge 3 14 66, .edge 6 2 24, .edge 2 2 59, .edge 6 5 43, .singleton 4 2, .singleton 2 5, .singleton 15 14, .singleton 6 26, .singleton 9 33, .singleton 6 35, .singleton 15 44, .singleton 3 50, .singleton 6 62])
        (.cover 1 [.tri 6 35 46 51, .tri 8 0 2 4, .tri 8 5 12 27, .tri 8 6 15 47, .tri 8 38 49 60, .tri 6 48 60 66, .tri 6 22 40 52, .tri 6 43 57 64, .c5 6 24 35 66 60 38, .edge 12 4 50, .edge 12 6 47, .edge 12 12 27, .edge 6 33 56, .edge 6 38 44, .edge 6 8 13, .edge 2 22 26, .edge 6 11 59, .edge 12 35 46, .edge 3 14 66, .edge 12 2 24, .singleton 18 11, .singleton 21 14, .singleton 6 26, .singleton 9 33, .singleton 9 44, .singleton 6 46, .singleton 3 50, .singleton 6 62])))

def g69DualSub_8 : IndepBoundTree :=
  .branch 14
    (.cover 1 [.tri 8 0 2 4, .tri 8 5 12 27, .tri 8 6 15 47, .tri 8 38 49 60, .tri 6 22 40 52, .tri 6 8 13 68, .edge 15 10 33, .edge 6 10 62, .edge 12 2 16, .edge 12 12 27, .edge 2 22 26, .edge 12 6 46, .edge 6 7 29, .edge 6 32 48, .edge 6 46 51, .edge 12 38 60, .edge 6 4 43, .edge 12 29 47, .edge 6 32 57, .singleton 6 4, .singleton 3 10, .singleton 3 16, .singleton 6 26, .singleton 6 29, .singleton 12 32, .singleton 6 46])
    (.branch 32
      (.cover 1 [.tri 8 0 2 4, .tri 8 38 49 60, .tri 6 8 13 15, .tri 6 22 40 52, .edge 6 7 29, .edge 6 10 68, .edge 8 5 27, .edge 12 2 16, .edge 12 60 66, .edge 2 6 15, .edge 6 30 62, .edge 6 33 56, .edge 6 43 64, .edge 2 22 26, .edge 18 6 46, .edge 9 10 33, .edge 6 46 51, .singleton 12 4, .singleton 9 10, .singleton 3 16, .singleton 6 26, .singleton 12 27, .singleton 18 29, .singleton 9 30, .singleton 12 38, .singleton 3 66])
      (.branch 29
        (.cover 1 [.tri 8 0 2 4, .tri 8 38 49 60, .tri 6 48 60 66, .tri 6 5 43 57, .tri 6 22 40 52, .edge 6 45 64, .edge 12 2 16, .edge 2 5 27, .edge 6 30 62, .edge 6 33 56, .edge 6 60 66, .edge 2 22 26, .edge 20 6 46, .edge 9 33 45, .edge 6 10 68, .edge 4 46 51, .edge 2 38 51, .edge 6 13 15, .singleton 12 4, .singleton 18 10, .singleton 2 15, .singleton 3 16, .singleton 6 26, .singleton 18 27, .singleton 9 30, .singleton 10 38, .singleton 9 45, .singleton 3 66])
        (.cover 1 [.tri 8 0 2 4, .tri 8 5 12 27, .tri 8 6 15 47, .tri 8 38 49 60, .tri 6 48 60 66, .tri 6 22 40 52, .tri 6 8 13 68, .tri 6 43 57 64, .edge 15 33 45, .edge 12 2 16, .edge 12 6 47, .edge 12 12 27, .edge 6 30 62, .edge 6 4 7, .edge 6 60 66, .edge 2 22 26, .edge 6 46 51, .singleton 6 4, .singleton 24 10, .singleton 3 16, .singleton 6 26, .singleton 9 30, .singleton 12 38, .singleton 9 45, .singleton 18 46, .singleton 6 56, .singleton 3 66])))

def g69DualSub_9 : IndepBoundTree :=
  .cover 1 [.tri 6 35 46 51, .tri 8 0 2 4, .tri 8 5 12 27, .tri 8 6 15 47, .tri 8 38 49 60, .tri 6 2 16 59, .tri 6 4 7 50, .tri 6 22 40 52, .tri 6 8 13 68, .c5 12 24 35 66 60 38, .edge 12 11 27, .edge 6 30 62, .edge 2 22 26, .edge 3 35 66, .edge 12 12 29, .edge 12 29 47, .edge 9 10 50, .edge 12 6 46, .edge 3 35 46, .edge 6 2 16, .edge 6 4 43, .singleton 15 10, .singleton 12 11, .singleton 3 16, .singleton 6 24, .singleton 6 26, .singleton 9 30, .singleton 3 46, .singleton 6 56, .singleton 6 57]

def g69DualSub_10 : IndepBoundTree :=
  .branch 10
    (.cover 1 [.tri 8 0 2 4, .tri 8 5 12 27, .tri 8 6 15 47, .tri 8 38 49 60, .tri 6 22 40 52, .tri 6 43 57 64, .edge 15 14 30, .edge 6 14 56, .edge 12 38 44, .edge 12 6 47, .edge 2 22 26, .edge 12 11 27, .edge 6 7 29, .edge 6 11 59, .edge 6 32 48, .edge 12 2 4, .edge 6 13 60, .edge 12 12 29, .edge 6 8 29, .singleton 6 11, .singleton 3 14, .singleton 6 26, .singleton 18 32, .singleton 3 44, .singleton 6 60])
    (.branch 29
      (.cover 1 [.tri 8 0 2 4, .tri 8 38 49 60, .tri 6 5 43 57, .tri 6 22 40 52, .edge 6 14 64, .edge 6 32 48, .edge 8 6 15, .edge 12 4 50, .edge 12 38 44, .edge 2 5 27, .edge 6 30 62, .edge 6 33 56, .edge 6 13 68, .edge 2 22 26, .edge 18 11 27, .edge 9 14 30, .edge 6 11 59, .singleton 12 2, .singleton 12 6, .singleton 9 14, .singleton 6 26, .singleton 18 32, .singleton 9 33, .singleton 3 44, .singleton 3 50, .singleton 12 60])
      (.cover 1 [.tri 8 0 2 4, .tri 8 5 12 27, .tri 8 6 15 47, .tri 8 38 49 60, .tri 6 4 7 50, .tri 6 22 40 52, .tri 6 8 13 68, .tri 6 43 57 64, .edge 12 38 44, .edge 12 6 47, .edge 6 30 62, .edge 6 33 56, .edge 6 4 50, .edge 2 22 26, .edge 9 14 30, .edge 12 11 27, .edge 12 12 32, .edge 6 11 59, .edge 6 32 48, .singleton 12 2, .singleton 6 11, .singleton 15 14, .singleton 6 26, .singleton 6 32, .singleton 9 33, .singleton 3 44, .singleton 3 50, .singleton 12 60]))

def g69DualSub_11 : IndepBoundTree :=
  .branch 14
    (.branch 29
      (.cover 1 [.tri 8 0 2 4, .tri 8 38 49 60, .tri 6 2 16 59, .tri 6 38 44 51, .tri 6 5 43 57, .tri 6 22 40 52, .edge 20 6 46, .edge 20 11 27, .edge 6 32 48, .edge 6 2 4, .edge 6 38 44, .edge 2 22 26, .edge 6 13 60, .singleton 6 4, .singleton 2 5, .singleton 4 11, .singleton 8 15, .singleton 9 16, .singleton 18 24, .singleton 6 26, .singleton 18 32, .singleton 3 44, .singleton 4 46, .singleton 6 60])
      (.cover 1 [.tri 8 0 2 4, .tri 8 5 12 27, .tri 8 6 15 47, .tri 8 38 49 60, .tri 6 2 16 59, .tri 6 38 44 51, .tri 6 22 40 52, .edge 12 6 46, .edge 12 11 27, .edge 6 4 7, .edge 6 2 16, .edge 6 38 44, .edge 2 22 26, .edge 12 12 32, .edge 12 32 47, .edge 6 4 43, .edge 6 13 60, .edge 6 48 60, .singleton 6 8, .singleton 12 11, .singleton 3 16, .singleton 18 24, .singleton 6 26, .singleton 3 44, .singleton 12 46, .singleton 6 57]))
    (.branch 29
      (.branch 11
        (.branch 46
          (.cover 1 [.tri 8 0 2 4, .tri 8 38 49 60, .tri 6 48 60 66, .tri 6 5 43 57, .edge 12 2 16, .edge 12 38 44, .edge 8 22 26, .edge 6 60 66, .edge 6 13 15, .singleton 12 4, .singleton 2 5, .singleton 2 15, .singleton 3 16, .singleton 18 24, .singleton 15 30, .singleton 24 32, .singleton 3 44, .singleton 6 56, .singleton 6 64, .singleton 3 66])
          (.cover 1 [.tri 8 0 2 4, .tri 8 38 49 60, .tri 6 38 44 51, .tri 6 48 60 66, .tri 6 5 43 57, .edge 8 6 15, .edge 12 2 16, .edge 8 22 26, .edge 6 38 44, .edge 6 60 66, .singleton 12 4, .singleton 2 5, .singleton 12 6, .singleton 6 13, .singleton 3 16, .singleton 18 24, .singleton 15 30, .singleton 24 32, .singleton 3 44, .singleton 6 52, .singleton 6 56, .singleton 6 64, .singleton 3 66]))
        (.cover 1 [.tri 8 0 2 4, .tri 8 38 49 60, .tri 6 2 16 59, .tri 6 38 44 51, .tri 6 48 60 66, .tri 6 5 43 57, .tri 6 22 40 52, .edge 20 6 46, .edge 2 5 27, .edge 6 2 4, .edge 6 38 44, .edge 6 60 66, .edge 2 22 26, .edge 6 13 15, .singleton 6 4, .singleton 2 15, .singleton 9 16, .singleton 18 24, .singleton 6 26, .singleton 18 27, .singleton 15 30, .singleton 24 32, .singleton 3 44, .singleton 4 46, .singleton 6 56, .singleton 6 64, .singleton 3 66]))
      (.cover 1 [.tri 8 0 2 4, .tri 8 5 12 27, .tri 8 6 15 47, .tri 8 38 49 60, .tri 6 2 16 59, .tri 6 38 44 51, .tri 6 48 60 66, .tri 6 22 40 52, .tri 6 43 57 64, .edge 12 6 46, .edge 12 11 27, .edge 6 4 7, .edge 6 2 16, .edge 6 38 44, .edge 6 60 66, .edge 2 22 26, .edge 12 12 32, .edge 12 32 47, .edge 6 8 13, .singleton 6 4, .singleton 12 11, .singleton 3 16, .singleton 18 24, .singleton 6 26, .singleton 15 30, .singleton 3 44, .singleton 12 46, .singleton 6 56, .singleton 3 66]))

def g69DualSub_12 : IndepBoundTree :=
  .branch 14
    (.branch 29
      (.branch 11
        (.branch 46
          (.cover 1 [.tri 8 0 2 4, .tri 8 38 49 60, .tri 6 5 43 57, .edge 6 32 48, .edge 12 2 16, .edge 12 4 50, .edge 12 38 44, .edge 8 22 26, .edge 6 13 15, .singleton 2 5, .singleton 2 15, .singleton 3 16, .singleton 18 24, .singleton 18 32, .singleton 15 33, .singleton 3 44, .singleton 3 50, .singleton 12 60, .singleton 6 62, .singleton 6 68])
          (.cover 1 [.tri 8 0 2 4, .tri 8 38 49 60, .tri 6 38 44 51, .tri 6 5 43 57, .edge 6 32 48, .edge 8 6 15, .edge 12 2 16, .edge 12 4 50, .edge 8 22 26, .edge 6 38 44, .edge 6 13 68, .singleton 2 5, .singleton 12 6, .singleton 3 16, .singleton 18 24, .singleton 18 32, .singleton 15 33, .singleton 3 44, .singleton 3 50, .singleton 6 52, .singleton 12 60, .singleton 6 62]))
        (.cover 1 [.tri 8 0 2 4, .tri 8 38 49 60, .tri 6 2 16 59, .tri 6 38 44 51, .tri 6 5 43 57, .tri 6 22 40 52, .edge 20 6 46, .edge 6 32 48, .edge 12 4 50, .edge 2 5 27, .edge 6 2 16, .edge 6 38 44, .edge 6 13 68, .edge 2 22 26, .singleton 8 15, .singleton 3 16, .singleton 18 24, .singleton 6 26, .singleton 18 27, .singleton 18 32, .singleton 15 33, .singleton 3 44, .singleton 4 46, .singleton 3 50, .singleton 12 60, .singleton 6 62]))
      (.cover 1 [.tri 8 0 2 4, .tri 8 5 12 27, .tri 8 6 15 47, .tri 8 38 49 60, .tri 6 2 16 59, .tri 6 4 7 50, .tri 6 38 44 51, .tri 6 22 40 52, .tri 6 8 13 68, .edge 12 6 46, .edge 12 11 27, .edge 6 2 16, .edge 6 4 50, .edge 6 38 44, .edge 2 22 26, .edge 12 12 32, .edge 12 32 47, .edge 6 48 60, .edge 6 43 57, .singleton 12 11, .singleton 3 16, .singleton 18 24, .singleton 6 26, .singleton 15 33, .singleton 3 44, .singleton 12 46, .singleton 3 50, .singleton 6 60, .singleton 6 62]))
    (.cover 1 [.tri 8 0 2 4, .tri 8 5 12 27, .tri 8 6 15 47, .tri 8 38 49 60, .tri 6 2 16 59, .tri 6 4 7 50, .tri 6 38 44 51, .tri 6 48 60 66, .tri 6 22 40 52, .tri 6 8 13 68, .tri 6 43 57 64, .edge 12 6 46, .edge 12 11 27, .edge 6 30 62, .edge 6 33 56, .edge 6 2 16, .edge 6 4 50, .edge 6 38 44, .edge 6 60 66, .edge 2 22 26, .edge 12 12 29, .edge 12 29 47, .singleton 12 11, .singleton 3 16, .singleton 18 24, .singleton 6 26, .singleton 9 30, .singleton 24 32, .singleton 9 33, .singleton 3 44, .singleton 12 46, .singleton 3 50, .singleton 3 66])

def g69DualSub_13 : IndepBoundTree :=
  .branch 31
    (.branch 14
      (.branch 18
        (.cover 1 [.tri 8 26 42 54, .tri 8 38 49 60, .edge 6 7 17, .edge 8 15 47, .edge 12 42 54, .edge 6 16 59, .edge 6 48 60, .edge 8 0 5, .edge 6 22 40, .edge 6 17 68, .edge 6 23 35, .edge 6 35 51, .edge 6 38 60, .edge 9 16 17, .edge 6 8 38, .singleton 3 17, .singleton 2 22, .singleton 12 35, .singleton 12 47, .singleton 6 57])
        (.cover 1 [.tri 8 6 15 47, .tri 8 26 42 54, .tri 8 38 49 60, .tri 6 8 13 68, .edge 6 7 17, .edge 8 22 34, .edge 12 6 47, .edge 12 42 54, .edge 6 16 59, .edge 6 48 60, .edge 8 0 5, .edge 9 16 17, .edge 6 23 35, .edge 6 35 51, .edge 6 38 60, .singleton 9 17, .singleton 12 34, .singleton 12 35, .singleton 6 38, .singleton 6 40, .singleton 6 57, .singleton 6 62]))
      (.cover 1 [.tri 8 6 15 47, .tri 8 26 42 54, .tri 8 38 49 60, .tri 6 30 42 62, .tri 6 48 60 66, .tri 6 8 13 68, .c5 6 35 51 38 60 66, .edge 6 7 17, .edge 12 39 54, .edge 12 6 47, .edge 6 16 59, .edge 3 35 66, .edge 8 0 5, .edge 20 18 34, .edge 9 17 30, .edge 6 23 35, .edge 6 22 40, .edge 9 16 17, .singleton 4 18, .singleton 2 22, .singleton 9 35, .singleton 6 38, .singleton 6 39, .singleton 6 42, .singleton 6 56, .singleton 6 57]))
    (.branch 55
      (.cover 1 [.tri 6 10 18 62, .tri 6 35 46 51, .tri 8 6 15 47, .tri 8 19 22 34, .tri 8 26 42 54, .tri 8 38 49 60, .tri 6 8 13 68, .tri 6 23 40 52, .edge 18 10 18, .edge 18 35 46, .edge 12 30 42, .edge 12 38 44, .edge 12 6 47, .edge 12 19 34, .edge 6 48 60, .edge 6 54 56, .edge 8 0 5, .edge 6 39 54, .edge 6 39 60, .singleton 6 7, .singleton 3 30, .singleton 6 39, .singleton 3 44, .singleton 6 59])
      (.branch 17
        (.cover 1 [.tri 6 35 46 51, .tri 8 6 15 47, .tri 8 19 22 34, .tri 8 26 42 54, .tri 8 38 49 60, .tri 6 48 60 66, .tri 6 23 40 52, .edge 12 38 44, .edge 12 6 47, .edge 12 19 34, .edge 8 0 5, .edge 18 35 46, .edge 6 14 56, .edge 6 18 62, .edge 12 42 54, .edge 6 8 13, .edge 18 14 39, .edge 6 60 66, .singleton 18 18, .singleton 3 44, .singleton 6 57, .singleton 6 59, .singleton 3 66])
        (.cover 1 [.tri 6 10 18 62, .tri 6 35 46 51, .tri 8 6 15 47, .tri 8 19 22 34, .tri 8 26 42 54, .tri 8 38 49 60, .tri 6 48 60 66, .tri 6 8 13 68, .tri 6 23 40 52, .c5 12 14 30 42 54 39, .edge 18 10 18, .edge 12 38 44, .edge 12 6 47, .edge 12 19 34, .edge 6 16 59, .edge 6 14 56, .edge 8 0 5, .edge 3 14 30, .edge 9 16 35, .edge 3 14 39, .edge 3 39 60, .edge 9 35 46, .edge 3 60 66, .singleton 6 7, .singleton 3 44, .singleton 9 46, .singleton 6 57, .singleton 6 66])))

def g69DualSub_14 : IndepBoundTree :=
  .branch 14
    (.cover 1 [.tri 8 26 42 54, .tri 8 38 49 60, .tri 6 5 43 57, .edge 6 32 48, .edge 8 6 15, .edge 8 22 34, .edge 12 42 54, .edge 6 7 50, .edge 6 16 59, .edge 6 38 51, .edge 6 8 68, .edge 6 23 40, .edge 2 0 5, .edge 6 38 60, .singleton 6 0, .singleton 12 6, .singleton 9 16, .singleton 18 32, .singleton 12 34, .singleton 9 50, .singleton 6 60, .singleton 6 62])
    (.branch 32
      (.cover 1 [.tri 8 26 42 54, .tri 8 38 49 60, .edge 8 6 15, .edge 8 22 34, .edge 6 7 50, .edge 6 16 59, .edge 6 38 51, .edge 6 42 62, .edge 8 0 5, .edge 6 8 68, .edge 6 23 40, .edge 12 39 54, .edge 6 39 60, .edge 6 43 65, .edge 6 56 65, .edge 6 38 60, .singleton 12 6, .singleton 9 16, .singleton 12 34, .singleton 6 42, .singleton 9 50, .singleton 12 65])
      (.cover 1 [.tri 8 26 42 54, .tri 8 38 49 60, .tri 6 5 43 57, .edge 6 56 65, .edge 8 6 15, .edge 8 22 34, .edge 6 7 50, .edge 6 16 59, .edge 6 38 51, .edge 6 42 62, .edge 6 8 68, .edge 6 23 40, .edge 2 0 5, .edge 18 39 45, .edge 6 45 48, .edge 6 38 60, .edge 6 42 54, .singleton 6 0, .singleton 12 6, .singleton 9 16, .singleton 12 34, .singleton 9 50, .singleton 6 54, .singleton 6 60, .singleton 18 65]))

def g69DualSub_15 : IndepBoundTree :=
  .branch 18
    (.cover 1 [.tri 8 26 42 54, .tri 8 38 49 60, .tri 6 5 43 57, .edge 12 42 54, .edge 6 7 50, .edge 6 16 59, .edge 6 22 40, .edge 2 0 5, .edge 20 32 47, .edge 6 17 68, .edge 6 23 35, .edge 4 32 48, .edge 6 35 51, .edge 12 38 60, .edge 6 8 15, .edge 9 16 17, .singleton 6 0, .singleton 2 15, .singleton 9 17, .singleton 2 22, .singleton 12 35, .singleton 2 48, .singleton 9 50])
    (.cover 1 [.tri 8 6 15 47, .tri 8 26 42 54, .tri 8 38 49 60, .tri 6 5 43 57, .tri 6 8 13 68, .edge 8 22 34, .edge 12 6 47, .edge 12 42 54, .edge 6 7 50, .edge 6 16 59, .edge 2 0 5, .edge 9 16 17, .edge 6 23 35, .edge 6 32 48, .edge 6 35 51, .edge 12 38 60, .singleton 6 0, .singleton 15 17, .singleton 18 32, .singleton 12 34, .singleton 12 35, .singleton 6 40, .singleton 9 50, .singleton 6 62])

def g69DualSub_16 : IndepBoundTree :=
  .branch 17
    (.branch 18
      (.cover 1 [.tri 6 32 45 48, .tri 8 26 42 54, .tri 8 38 49 60, .tri 6 5 43 57, .c5 6 35 51 38 60 66, .edge 6 56 65, .edge 6 22 40, .edge 2 0 5, .edge 18 32 47, .edge 18 39 45, .edge 2 15 47, .edge 9 35 66, .edge 6 23 35, .edge 12 42 54, .edge 6 8 15, .edge 6 38 60, .singleton 6 0, .singleton 2 22, .singleton 3 35, .singleton 15 50, .singleton 6 59, .singleton 18 65])
      (.branch 32
        (.cover 1 [.tri 8 26 42 54, .tri 8 38 49 60, .tri 6 8 13 15, .c5 6 35 51 38 60 66, .edge 8 22 34, .edge 2 6 15, .edge 6 42 62, .edge 8 0 5, .edge 6 38 60, .edge 12 39 54, .edge 6 43 65, .edge 6 56 65, .edge 9 35 66, .edge 6 23 35, .edge 6 40 42, .singleton 18 6, .singleton 12 34, .singleton 3 35, .singleton 6 39, .singleton 15 50, .singleton 6 59, .singleton 12 65])
        (.branch 35
          (.cover 1 [.tri 8 6 15 47, .tri 8 26 42 54, .tri 8 38 49 60, .tri 6 5 43 57, .edge 6 56 65, .edge 8 22 34, .edge 12 6 47, .edge 6 42 62, .edge 2 0 5, .edge 18 39 45, .edge 6 45 48, .edge 12 38 60, .edge 6 40 42, .edge 6 8 13, .singleton 6 0, .singleton 12 34, .singleton 15 50, .singleton 12 54, .singleton 6 59, .singleton 18 65])
          (.cover 1 [.tri 8 6 15 47, .tri 8 26 42 54, .tri 8 38 49 60, .tri 6 48 60 66, .tri 6 5 43 57, .edge 18 39 45, .edge 6 56 65, .edge 8 22 34, .edge 12 6 47, .edge 6 38 51, .edge 6 42 62, .edge 6 60 66, .edge 6 23 40, .edge 2 0 5, .edge 6 8 38, .edge 6 42 54, .singleton 6 0, .singleton 6 13, .singleton 12 34, .singleton 6 45, .singleton 15 50, .singleton 6 54, .singleton 6 59, .singleton 18 65, .singleton 3 66]))))
    (.branch 18
      (.branch 32
        (.cover 1 [.tri 8 26 42 54, .tri 8 38 49 60, .c5 6 35 51 38 60 66, .edge 12 30 42, .edge 6 7 50, .edge 6 16 59, .edge 8 0 5, .edge 6 8 15, .edge 6 22 40, .edge 9 16 35, .edge 12 39 54, .edge 6 43 65, .edge 6 56 65, .edge 9 35 66, .edge 6 39 60, .singleton 2 15, .singleton 2 22, .singleton 6 23, .singleton 3 30, .singleton 6 38, .singleton 9 50, .singleton 12 65, .singleton 6 68])
        (.cover 1 [.tri 8 26 42 54, .tri 8 38 49 60, .tri 6 48 60 66, .tri 6 5 43 57, .c5 6 35 51 38 60 66, .edge 18 39 45, .edge 6 56 65, .edge 8 15 47, .edge 12 30 42, .edge 6 7 50, .edge 6 16 59, .edge 3 35 66, .edge 6 22 40, .edge 6 8 38, .edge 2 0 5, .edge 9 16 35, .edge 6 23 35, .singleton 6 0, .singleton 2 22, .singleton 3 30, .singleton 6 45, .singleton 12 47, .singleton 9 50, .singleton 12 54, .singleton 18 65, .singleton 6 68]))
      (.cover 1 [.tri 6 32 45 48, .tri 8 6 15 47, .tri 8 26 42 54, .tri 8 38 49 60, .tri 6 30 42 62, .tri 6 5 43 57, .tri 6 8 13 68, .c5 6 35 51 38 60 66, .edge 6 56 65, .edge 8 22 34, .edge 12 6 47, .edge 6 7 50, .edge 6 16 59, .edge 6 30 42, .edge 6 38 60, .edge 2 0 5, .edge 18 32 45, .edge 9 16 35, .edge 9 35 66, .edge 6 23 40, .edge 12 39 54, .singleton 6 0, .singleton 3 30, .singleton 12 34, .singleton 6 39, .singleton 9 50, .singleton 18 65]))

def g69DualSub_17 : IndepBoundTree :=
  .branch 10
    (.branch 46
      (.cover 1 [.tri 8 26 42 54, .tri 8 38 49 60, .c5 12 38 44 45 39 60, .edge 6 20 59, .edge 8 19 22, .edge 6 45 48, .edge 6 54 56, .edge 8 0 5, .edge 6 8 15, .edge 6 20 23, .edge 3 20 44, .edge 6 42 54, .edge 6 39 45, .edge 6 40 42, .singleton 6 7, .singleton 2 15, .singleton 12 19, .singleton 9 20, .singleton 6 43])
      (.cover 1 [.tri 8 19 22 34, .tri 8 26 42 54, .tri 8 38 49 60, .tri 6 38 44 51, .tri 6 23 40 52, .c5 6 38 44 45 39 60, .edge 6 20 59, .edge 8 6 15, .edge 12 19 34, .edge 12 42 54, .edge 8 0 5, .edge 3 20 44, .edge 6 45 48, .edge 6 39 60, .edge 6 39 45, .singleton 12 6, .singleton 6 7, .singleton 6 8, .singleton 15 20, .singleton 6 43, .singleton 6 45, .singleton 6 56]))
    (.cover 1 [.tri 8 19 22 34, .tri 8 26 42 54, .tri 8 38 49 60, .tri 6 33 54 56, .tri 6 38 44 51, .tri 6 23 40 52, .c5 6 38 44 45 39 60, .edge 6 20 59, .edge 12 19 34, .edge 6 7 50, .edge 6 42 62, .edge 8 0 5, .edge 6 8 68, .edge 20 6 46, .edge 9 20 50, .edge 3 20 44, .edge 9 33 45, .edge 6 45 48, .edge 6 39 60, .edge 6 42 54, .edge 3 39 45, .singleton 8 15, .singleton 6 20, .singleton 3 39, .singleton 6 43, .singleton 4 46])

def g69DualSub_18 : IndepBoundTree :=
  .branch 46
    (.cover 1 [.tri 8 26 42 54, .tri 8 38 49 60, .tri 6 5 43 57, .edge 12 38 60, .edge 6 7 50, .edge 6 16 59, .edge 6 8 15, .edge 2 0 5, .edge 20 19 65, .edge 6 10 62, .edge 6 10 68, .edge 6 20 23, .edge 4 56 65, .edge 12 42 54, .edge 6 22 40, .edge 9 10 50, .singleton 6 0, .singleton 3 10, .singleton 2 15, .singleton 9 16, .singleton 18 20, .singleton 2 22, .singleton 2 56])
    (.cover 1 [.tri 8 19 22 34, .tri 8 26 42 54, .tri 8 38 49 60, .tri 6 5 43 57, .tri 6 23 40 52, .edge 8 6 15, .edge 12 19 34, .edge 12 38 60, .edge 6 7 50, .edge 6 16 59, .edge 2 0 5, .edge 9 20 50, .edge 6 10 62, .edge 6 10 68, .edge 6 56 65, .edge 12 42 54, .singleton 6 0, .singleton 12 6, .singleton 6 8, .singleton 12 10, .singleton 9 16, .singleton 15 20, .singleton 6 51, .singleton 18 65])

def g69DualSub_19 : IndepBoundTree :=
  .branch 46
    (.cover 1 [.tri 6 14 56 65, .tri 8 26 42 54, .tri 8 38 49 60, .tri 6 5 43 57, .edge 6 32 48, .edge 6 16 59, .edge 6 8 15, .edge 2 0 5, .edge 15 20 44, .edge 18 19 65, .edge 18 14 39, .edge 6 20 23, .edge 2 19 22, .edge 12 42 54, .edge 6 22 40, .edge 12 38 60, .singleton 6 0, .singleton 6 7, .singleton 2 15, .singleton 9 16, .singleton 3 20, .singleton 18 32])
    (.branch 65
      (.cover 1 [.tri 8 26 42 54, .tri 8 38 49 60, .tri 6 38 44 51, .tri 6 22 40 52, .edge 6 20 23, .edge 8 6 15, .edge 12 42 54, .edge 2 22 34, .edge 6 16 59, .edge 8 0 5, .edge 9 20 44, .edge 6 32 48, .edge 6 32 57, .edge 12 39 60, .edge 6 8 38, .singleton 12 6, .singleton 6 7, .singleton 9 16, .singleton 9 20, .singleton 12 32, .singleton 18 34, .singleton 6 39])
      (.cover 1 [.tri 8 19 22 34, .tri 8 26 42 54, .tri 8 38 49 60, .tri 6 38 44 51, .tri 6 5 43 57, .tri 6 23 40 52, .edge 6 32 48, .edge 8 6 15, .edge 12 19 34, .edge 12 42 54, .edge 6 16 59, .edge 2 0 5, .edge 18 14 39, .edge 9 20 44, .edge 6 14 56, .edge 6 8 38, .singleton 6 0, .singleton 12 6, .singleton 6 7, .singleton 9 16, .singleton 15 20, .singleton 18 32, .singleton 12 60]))

def g69DualSub_20 : IndepBoundTree :=
  .branch 20
    (.branch 46
      (.cover 1 [.tri 6 14 56 65, .tri 8 26 42 54, .tri 8 38 49 60, .tri 6 5 43 57, .edge 6 32 48, .edge 12 33 54, .edge 6 42 62, .edge 6 8 15, .edge 2 0 5, .edge 18 19 65, .edge 18 14 39, .edge 2 19 22, .edge 12 38 60, .edge 6 40 42, .singleton 6 0, .singleton 6 7, .singleton 2 15, .singleton 15 16, .singleton 6 22, .singleton 18 32, .singleton 3 33, .singleton 6 68])
      (.branch 65
        (.cover 1 [.tri 8 26 42 54, .tri 8 38 49 60, .tri 6 22 40 52, .edge 8 6 15, .edge 12 33 54, .edge 2 22 34, .edge 6 38 51, .edge 6 42 62, .edge 8 0 5, .edge 6 8 68, .edge 6 32 48, .edge 6 32 57, .edge 12 39 60, .singleton 12 6, .singleton 6 7, .singleton 15 16, .singleton 12 32, .singleton 3 33, .singleton 18 34, .singleton 6 38, .singleton 6 39, .singleton 6 42])
        (.cover 1 [.tri 8 19 22 34, .tri 8 26 42 54, .tri 8 38 49 60, .tri 6 33 54 56, .tri 6 5 43 57, .edge 18 14 39, .edge 6 32 48, .edge 8 6 15, .edge 12 19 34, .edge 6 38 51, .edge 6 42 62, .edge 6 33 54, .edge 6 8 68, .edge 2 0 5, .edge 6 40 42, .edge 6 38 60, .singleton 6 0, .singleton 12 6, .singleton 6 7, .singleton 6 14, .singleton 15 16, .singleton 18 32, .singleton 3 33, .singleton 6 52, .singleton 6 60])))
    (.branch 46
      (.branch 65
        (.cover 1 [.tri 8 26 42 54, .tri 8 38 49 60, .edge 12 33 54, .edge 12 38 44, .edge 6 7 50, .edge 6 16 59, .edge 6 42 62, .edge 8 0 5, .edge 6 8 15, .edge 6 22 40, .edge 6 32 48, .edge 6 32 57, .edge 12 39 60, .singleton 2 15, .singleton 9 16, .singleton 2 22, .singleton 6 23, .singleton 12 32, .singleton 3 33, .singleton 6 39, .singleton 6 42, .singleton 3 44, .singleton 9 50, .singleton 6 68])
        (.cover 1 [.tri 8 26 42 54, .tri 8 38 49 60, .tri 6 33 54 56, .tri 6 5 43 57, .edge 18 14 39, .edge 6 32 48, .edge 8 19 22, .edge 12 38 44, .edge 6 7 50, .edge 6 16 59, .edge 6 42 62, .edge 6 33 54, .edge 6 8 15, .edge 6 23 40, .edge 2 0 5, .singleton 6 0, .singleton 6 14, .singleton 2 15, .singleton 9 16, .singleton 12 19, .singleton 18 32, .singleton 3 33, .singleton 6 42, .singleton 3 44, .singleton 9 50, .singleton 12 60, .singleton 6 68]))
      (.branch 65
        (.cover 1 [.tri 8 26 42 54, .tri 8 38 49 60, .tri 6 38 44 51, .tri 6 22 40 52, .edge 8 6 15, .edge 12 33 54, .edge 2 22 34, .edge 6 7 50, .edge 6 16 59, .edge 6 42 62, .edge 8 0 5, .edge 6 38 44, .edge 6 8 68, .edge 6 32 48, .edge 6 32 57, .edge 12 39 60, .singleton 12 6, .singleton 9 16, .singleton 6 23, .singleton 12 32, .singleton 3 33, .singleton 18 34, .singleton 6 39, .singleton 6 42, .singleton 3 44, .singleton 9 50])
        (.cover 1 [.tri 8 19 22 34, .tri 8 26 42 54, .tri 8 38 49 60, .tri 6 33 54 56, .tri 6 38 44 51, .tri 6 5 43 57, .tri 6 23 40 52, .edge 18 14 39, .edge 6 32 48, .edge 8 6 15, .edge 12 19 34, .edge 6 7 50, .edge 6 16 59, .edge 6 42 62, .edge 6 33 54, .edge 6 38 44, .edge 6 8 68, .edge 2 0 5, .singleton 6 0, .singleton 12 6, .singleton 6 14, .singleton 9 16, .singleton 18 32, .singleton 3 33, .singleton 6 42, .singleton 3 44, .singleton 9 50, .singleton 12 60])))

def g69DualSub_21 : IndepBoundTree :=
  .branch 10
    (.cover 1 [.tri 6 20 23 35, .tri 6 35 46 51, .tri 8 6 15 47, .tri 8 19 22 34, .tri 8 26 42 54, .tri 8 38 49 60, .c5 12 38 44 45 39 60, .edge 12 30 42, .edge 12 6 47, .edge 12 19 34, .edge 6 20 59, .edge 6 45 48, .edge 6 54 56, .edge 8 0 5, .edge 6 8 13, .edge 12 20 35, .edge 6 39 45, .edge 6 40 52, .singleton 6 7, .singleton 3 30, .singleton 6 43, .singleton 3 44, .singleton 18 46, .singleton 6 54])
    (.cover 1 [.tri 6 20 23 35, .tri 6 35 46 51, .tri 8 6 15 47, .tri 8 19 22 34, .tri 8 26 42 54, .tri 8 38 49 60, .tri 6 30 42 62, .tri 6 33 54 56, .tri 6 8 13 68, .c5 12 38 44 45 39 60, .edge 12 6 47, .edge 12 19 34, .edge 6 20 59, .edge 6 7 50, .edge 6 45 48, .edge 8 0 5, .edge 6 30 42, .edge 9 20 50, .edge 3 20 35, .edge 9 35 46, .edge 6 33 45, .edge 3 33 54, .edge 3 39 54, .edge 6 40 52, .singleton 24 18, .singleton 3 30, .singleton 3 39, .singleton 6 43, .singleton 3 44, .singleton 9 46])

def g69DualSub_22 : IndepBoundTree :=
  .branch 14
    (.cover 1 [.tri 6 20 23 35, .tri 6 35 46 51, .tri 8 6 15 47, .tri 8 19 22 34, .tri 8 26 42 54, .tri 8 38 49 60, .tri 6 5 43 57, .edge 12 19 34, .edge 2 0 5, .edge 12 32 47, .edge 15 20 44, .edge 12 6 46, .edge 6 32 48, .edge 12 16 35, .edge 3 20 59, .edge 12 42 54, .edge 3 16 59, .edge 6 8 38, .edge 6 13 60, .edge 6 40 52, .edge 6 38 60, .singleton 6 0, .singleton 6 7, .singleton 6 32, .singleton 6 46])
    (.branch 35
      (.cover 1 [.tri 6 32 45 48, .tri 8 6 15 47, .tri 8 19 22 34, .tri 8 26 42 54, .tri 8 38 49 60, .tri 6 5 43 57, .c5 12 38 44 45 39 60, .edge 12 30 42, .edge 12 6 47, .edge 12 19 34, .edge 6 8 13, .edge 2 0 5, .edge 3 44 45, .edge 6 56 65, .edge 3 32 45, .edge 6 39 54, .edge 6 52 54, .singleton 6 0, .singleton 6 7, .singleton 3 30, .singleton 15 32, .singleton 6 40, .singleton 6 59, .singleton 18 65])
      (.branch 32
        (.cover 1 [.tri 8 19 22 34, .tri 8 26 42 54, .tri 8 38 49 60, .tri 6 38 44 51, .tri 6 8 13 15, .tri 6 23 40 52, .edge 12 30 42, .edge 12 60 66, .edge 2 6 15, .edge 6 16 59, .edge 8 0 5, .edge 18 6 46, .edge 12 19 65, .edge 6 34 46, .edge 9 20 44, .edge 12 39 54, .edge 6 43 65, .edge 6 56 65, .singleton 6 7, .singleton 9 16, .singleton 15 20, .singleton 3 30, .singleton 6 34, .singleton 6 38, .singleton 6 39, .singleton 3 66])
        (.branch 46
          (.cover 1 [.tri 8 26 42 54, .tri 8 38 49 60, .tri 6 48 60 66, .tri 6 5 43 57, .tri 6 8 13 15, .c5 6 38 44 45 39 60, .edge 12 30 42, .edge 2 15 47, .edge 6 16 59, .edge 6 38 44, .edge 2 0 5, .edge 20 19 65, .edge 6 20 23, .edge 12 39 45, .edge 4 56 65, .edge 3 44 45, .edge 2 54 56, .edge 6 22 40, .singleton 6 0, .singleton 6 7, .singleton 9 16, .singleton 18 20, .singleton 2 22, .singleton 3 30, .singleton 3 45, .singleton 18 47, .singleton 10 54, .singleton 9 66])
          (.cover 1 [.tri 8 6 15 47, .tri 8 19 22 34, .tri 8 26 42 54, .tri 8 38 49 60, .tri 6 38 44 51, .tri 6 48 60 66, .tri 6 5 43 57, .tri 6 23 40 52, .c5 6 38 44 45 39 60, .edge 12 30 42, .edge 12 6 47, .edge 12 19 34, .edge 6 16 59, .edge 6 8 13, .edge 2 0 5, .edge 12 39 45, .edge 6 56 65, .edge 3 20 44, .singleton 6 0, .singleton 6 7, .singleton 9 16, .singleton 21 20, .singleton 3 30, .singleton 6 45, .singleton 12 54, .singleton 18 65, .singleton 9 66]))))

def g69DualSub_23 : IndepBoundTree :=
  .branch 20
    (.cover 1 [.tri 8 6 15 47, .tri 8 19 22 34, .tri 8 26 42 54, .tri 8 38 49 60, .tri 6 5 43 57, .tri 6 8 13 68, .edge 15 16 17, .edge 6 7 17, .edge 12 33 54, .edge 12 19 34, .edge 2 0 5, .edge 12 32 47, .edge 6 18 62, .edge 6 32 48, .edge 6 46 51, .edge 12 38 60, .edge 6 40 42, .edge 12 6 18, .edge 6 46 52, .singleton 6 0, .singleton 3 17, .singleton 6 18, .singleton 6 32, .singleton 3 33, .singleton 6 42, .singleton 12 46])
    (.branch 46
      (.cover 1 [.tri 8 26 42 54, .tri 8 38 49 60, .tri 6 5 43 57, .tri 6 8 13 15, .edge 6 17 68, .edge 6 18 62, .edge 8 19 22, .edge 12 33 54, .edge 12 38 44, .edge 2 15 47, .edge 6 7 50, .edge 6 16 59, .edge 6 23 40, .edge 2 0 5, .edge 18 32 47, .edge 9 16 17, .edge 6 32 48, .singleton 6 0, .singleton 9 17, .singleton 18 18, .singleton 12 19, .singleton 3 33, .singleton 12 42, .singleton 3 44, .singleton 9 50, .singleton 12 60])
      (.branch 18
        (.cover 1 [.tri 8 26 42 54, .tri 8 38 49 60, .tri 6 38 44 51, .tri 6 5 43 57, .tri 6 22 40 52, .edge 6 23 35, .edge 12 33 54, .edge 2 19 22, .edge 6 7 50, .edge 6 16 59, .edge 6 38 44, .edge 2 0 5, .edge 20 32 47, .edge 9 16 35, .edge 6 17 68, .edge 4 32 48, .edge 2 48 60, .edge 6 8 15, .singleton 6 0, .singleton 2 15, .singleton 18 17, .singleton 18 19, .singleton 3 33, .singleton 9 35, .singleton 12 42, .singleton 3 44, .singleton 9 50, .singleton 10 60])
        (.cover 1 [.tri 8 6 15 47, .tri 8 19 22 34, .tri 8 26 42 54, .tri 8 38 49 60, .tri 6 38 44 51, .tri 6 5 43 57, .tri 6 8 13 68, .tri 6 23 40 52, .edge 15 16 35, .edge 12 33 54, .edge 12 6 47, .edge 12 19 34, .edge 6 7 50, .edge 6 42 62, .edge 6 38 44, .edge 2 0 5, .edge 6 32 48, .singleton 6 0, .singleton 24 17, .singleton 18 32, .singleton 3 33, .singleton 9 35, .singleton 6 42, .singleton 3 44, .singleton 9 50, .singleton 6 59, .singleton 12 60])))

def g69DualSub_24 : IndepBoundTree :=
  .cover 1 [.tri 6 32 45 48, .tri 8 6 15 47, .tri 8 19 22 34, .tri 8 26 42 54, .tri 8 38 49 60, .tri 6 30 42 62, .tri 6 33 54 56, .tri 6 5 43 57, .tri 6 8 13 68, .c5 12 38 44 45 39 60, .edge 12 19 65, .edge 6 7 50, .edge 2 0 5, .edge 3 44 45, .edge 12 6 18, .edge 12 18 34, .edge 9 17 30, .edge 12 32 47, .edge 3 32 45, .edge 6 33 54, .edge 6 40 42, .singleton 6 0, .singleton 15 17, .singleton 3 32, .singleton 3 33, .singleton 6 39, .singleton 9 50, .singleton 6 52, .singleton 6 59, .singleton 12 65]

def g69DualSub_25 : IndepBoundTree :=
  .branch 17
    (.cover 1 [.tri 8 6 15 47, .tri 8 19 22 34, .tri 8 26 42 54, .tri 8 38 49 60, .tri 6 5 43 57, .tri 6 23 40 52, .edge 15 20 50, .edge 6 20 59, .edge 12 60 66, .edge 12 6 47, .edge 2 0 5, .edge 12 19 65, .edge 6 18 62, .edge 6 46 51, .edge 6 56 65, .edge 12 42 54, .edge 6 8 38, .edge 12 18 34, .edge 6 13 18, .singleton 6 0, .singleton 3 20, .singleton 6 38, .singleton 18 46, .singleton 6 65, .singleton 3 66])
    (.branch 18
      (.cover 1 [.tri 8 26 42 54, .tri 8 38 49 60, .tri 6 5 43 57, .tri 6 22 40 52, .edge 6 20 23, .edge 6 46 51, .edge 8 15 47, .edge 12 30 42, .edge 12 60 66, .edge 2 19 22, .edge 6 7 50, .edge 6 16 59, .edge 6 8 68, .edge 2 0 5, .edge 18 19 65, .edge 9 20 50, .edge 6 56 65, .singleton 6 0, .singleton 9 16, .singleton 9 20, .singleton 3 30, .singleton 12 38, .singleton 18 46, .singleton 12 47, .singleton 12 54, .singleton 3 66])
      (.cover 1 [.tri 8 6 15 47, .tri 8 19 22 34, .tri 8 26 42 54, .tri 8 38 49 60, .tri 6 30 42 62, .tri 6 5 43 57, .tri 6 8 13 68, .tri 6 23 40 52, .edge 12 60 66, .edge 12 6 47, .edge 6 7 50, .edge 6 16 59, .edge 6 30 42, .edge 2 0 5, .edge 9 20 50, .edge 12 19 65, .edge 12 34 46, .edge 6 46 51, .edge 6 56 65, .singleton 6 0, .singleton 9 16, .singleton 15 20, .singleton 3 30, .singleton 12 38, .singleton 6 46, .singleton 12 54, .singleton 6 65, .singleton 3 66]))

def g69DualSub_26 : IndepBoundTree :=
  .branch 17
    (.branch 18
      (.branch 20
        (.cover 1 [.tri 8 26 42 54, .tri 8 38 49 60, .tri 6 33 54 56, .tri 6 48 60 66, .tri 6 5 43 57, .tri 6 22 40 52, .edge 20 19 65, .edge 20 32 47, .edge 6 46 51, .edge 6 42 54, .edge 6 60 66, .edge 2 0 5, .edge 6 8 38, .singleton 6 0, .singleton 8 15, .singleton 2 22, .singleton 4 32, .singleton 9 33, .singleton 6 38, .singleton 18 39, .singleton 6 42, .singleton 18 46, .singleton 4 65, .singleton 3 66])
        (.branch 32
          (.cover 1 [.tri 8 26 42 54, .tri 8 38 49 60, .tri 6 33 54 56, .tri 6 38 44 51, .tri 6 22 40 52, .edge 12 60 66, .edge 2 19 22, .edge 6 42 54, .edge 8 0 5, .edge 6 38 44, .edge 6 8 15, .edge 18 19 65, .edge 6 43 65, .singleton 2 15, .singleton 6 23, .singleton 9 33, .singleton 18 39, .singleton 6 42, .singleton 3 44, .singleton 24 46, .singleton 15 50, .singleton 6 59, .singleton 3 66])
          (.cover 1 [.tri 8 26 42 54, .tri 8 38 49 60, .tri 6 33 54 56, .tri 6 38 44 51, .tri 6 48 60 66, .tri 6 5 43 57, .tri 6 22 40 52, .edge 20 19 65, .edge 8 15 47, .edge 6 42 54, .edge 6 38 44, .edge 6 60 66, .edge 2 0 5, .singleton 6 0, .singleton 6 8, .singleton 2 22, .singleton 6 23, .singleton 9 33, .singleton 18 39, .singleton 6 42, .singleton 3 44, .singleton 24 46, .singleton 12 47, .singleton 15 50, .singleton 6 59, .singleton 4 65, .singleton 3 66])))
      (.cover 1 [.tri 8 6 15 47, .tri 8 19 22 34, .tri 8 26 42 54, .tri 8 38 49 60, .tri 6 33 54 56, .tri 6 38 44 51, .tri 6 48 60 66, .tri 6 5 43 57, .tri 6 23 40 52, .edge 15 20 50, .edge 12 19 65, .edge 12 32 47, .edge 6 20 59, .edge 6 42 62, .edge 6 33 54, .edge 6 60 66, .edge 2 0 5, .edge 12 6 46, .edge 12 34 46, .edge 3 20 44, .edge 6 38 44, .edge 6 8 13, .singleton 6 0, .singleton 12 32, .singleton 3 33, .singleton 18 39, .singleton 6 42, .singleton 12 65, .singleton 3 66]))
    (.branch 18
      (.branch 20
        (.branch 32
          (.cover 1 [.tri 8 26 42 54, .tri 8 38 49 60, .tri 6 33 54 56, .tri 6 22 40 52, .edge 6 46 51, .edge 12 30 42, .edge 12 60 66, .edge 2 19 22, .edge 8 0 5, .edge 6 33 54, .edge 6 8 15, .edge 18 19 65, .edge 6 43 65, .singleton 6 7, .singleton 2 15, .singleton 15 16, .singleton 3 30, .singleton 3 33, .singleton 12 38, .singleton 18 39, .singleton 18 46, .singleton 3 66, .singleton 6 68])
          (.cover 1 [.tri 8 26 42 54, .tri 8 38 49 60, .tri 6 33 54 56, .tri 6 48 60 66, .tri 6 5 43 57, .tri 6 22 40 52, .edge 20 19 65, .edge 6 46 51, .edge 8 15 47, .edge 12 30 42, .edge 6 33 54, .edge 6 60 66, .edge 6 8 68, .edge 2 0 5, .singleton 6 0, .singleton 6 7, .singleton 15 16, .singleton 2 22, .singleton 3 30, .singleton 3 33, .singleton 12 38, .singleton 18 39, .singleton 18 46, .singleton 12 47, .singleton 4 65, .singleton 3 66]))
        (.cover 1 [.tri 8 26 42 54, .tri 8 38 49 60, .tri 6 33 54 56, .tri 6 38 44 51, .tri 6 48 60 66, .tri 6 5 43 57, .tri 6 22 40 52, .edge 20 19 65, .edge 20 32 47, .edge 12 30 42, .edge 6 7 50, .edge 6 16 59, .edge 6 33 54, .edge 6 38 44, .edge 6 60 66, .edge 6 8 68, .edge 2 0 5, .singleton 6 0, .singleton 8 15, .singleton 9 16, .singleton 2 22, .singleton 6 23, .singleton 3 30, .singleton 4 32, .singleton 3 33, .singleton 18 39, .singleton 3 44, .singleton 24 46, .singleton 9 50, .singleton 4 65, .singleton 3 66]))
      (.cover 1 [.tri 8 6 15 47, .tri 8 19 22 34, .tri 8 26 42 54, .tri 8 38 49 60, .tri 6 30 42 62, .tri 6 33 54 56, .tri 6 38 44 51, .tri 6 48 60 66, .tri 6 5 43 57, .tri 6 8 13 68, .tri 6 23 40 52, .edge 12 19 65, .edge 12 32 47, .edge 6 7 50, .edge 6 16 59, .edge 6 30 42, .edge 6 33 54, .edge 6 60 66, .edge 2 0 5, .edge 9 20 50, .edge 12 6 46, .edge 12 34 46, .edge 9 20 44, .singleton 6 0, .singleton 9 16, .singleton 6 20, .singleton 3 30, .singleton 12 32, .singleton 3 33, .singleton 6 38, .singleton 18 39, .singleton 12 65, .singleton 3 66]))

def g69DualSub_27 : IndepBoundTree :=
  .branch 10
    (.cover 1 [.tri 8 0 2 4, .tri 8 26 42 54, .tri 6 8 13 15, .edge 6 7 29, .edge 8 5 27, .edge 8 19 22, .edge 12 42 54, .edge 6 44 51, .edge 6 48 66, .edge 6 2 59, .edge 6 23 52, .edge 6 57 64, .edge 2 15 49, .edge 6 2 4, .singleton 6 4, .singleton 12 19, .singleton 12 27, .singleton 18 29, .singleton 9 44, .singleton 6 49, .singleton 6 56, .singleton 9 66])
    (.branch 17
      (.cover 1 [.tri 8 0 2 4, .tri 8 26 42 54, .tri 6 8 13 15, .edge 6 18 62, .edge 8 5 27, .edge 8 19 22, .edge 12 2 4, .edge 6 44 51, .edge 6 48 66, .edge 6 54 56, .edge 6 23 52, .edge 6 57 64, .edge 2 15 49, .edge 6 42 54, .singleton 18 18, .singleton 12 19, .singleton 12 27, .singleton 6 42, .singleton 9 44, .singleton 6 49, .singleton 6 59, .singleton 9 66])
      (.branch 18
        (.cover 1 [.tri 8 0 2 4, .tri 8 26 42 54, .edge 8 5 27, .edge 8 19 22, .edge 6 44 51, .edge 6 48 66, .edge 6 2 59, .edge 6 54 56, .edge 8 15 49, .edge 6 23 52, .edge 6 57 64, .edge 12 3 4, .edge 6 3 42, .edge 6 7 29, .edge 6 8 29, .edge 6 42 54, .singleton 6 2, .singleton 12 19, .singleton 12 27, .singleton 12 29, .singleton 9 44, .singleton 9 66])
        (.cover 1 [.tri 8 0 2 4, .tri 8 26 42 54, .tri 6 8 13 15, .edge 6 7 29, .edge 8 5 27, .edge 8 19 22, .edge 6 44 51, .edge 6 48 66, .edge 6 2 59, .edge 6 42 62, .edge 6 54 56, .edge 6 23 52, .edge 6 57 64, .edge 2 15 49, .edge 12 3 4, .edge 6 3 42, .singleton 6 2, .singleton 12 19, .singleton 12 27, .singleton 18 29, .singleton 9 44, .singleton 6 49, .singleton 6 54, .singleton 9 66])))

def g69DualSub_28 : IndepBoundTree :=
  .branch 11
    (.cover 1 [.tri 8 0 2 4, .tri 8 26 42 54, .tri 6 30 42 62, .c5 12 2 4 3 17 16, .c5 6 14 30 42 54 56, .edge 6 35 51, .edge 8 22 34, .edge 6 48 66, .edge 6 3 17, .edge 6 7 17, .edge 8 15 49, .edge 6 5 57, .edge 6 52 54, .edge 6 23 35, .edge 3 16 35, .edge 6 14 64, .edge 3 14 30, .edge 9 35 66, .singleton 2 5, .singleton 6 13, .singleton 9 14, .singleton 12 34])
    (.cover 1 [.tri 8 0 2 4, .tri 8 19 22 34, .tri 8 26 42 54, .tri 6 2 16 59, .tri 6 30 42 62, .tri 6 23 40 52, .c5 6 2 4 3 17 16, .c5 6 14 30 42 54 56, .edge 6 35 51, .edge 8 5 27, .edge 12 19 34, .edge 6 48 66, .edge 8 15 49, .edge 12 3 17, .edge 3 16 35, .edge 6 7 17, .edge 6 14 64, .edge 3 14 30, .edge 9 35 66, .singleton 6 4, .singleton 6 13, .singleton 9 14, .singleton 12 27, .singleton 6 35, .singleton 6 54, .singleton 6 57])

def g69DualSub_29 : IndepBoundTree :=
  .branch 11
    (.cover 1 [.tri 8 0 2 4, .tri 8 26 42 54, .tri 6 8 13 15, .edge 12 2 4, .edge 6 44 51, .edge 6 48 66, .edge 6 5 57, .edge 2 15 49, .edge 20 18 34, .edge 6 14 56, .edge 6 14 64, .edge 4 18 62, .edge 6 23 35, .edge 12 42 54, .edge 6 22 52, .edge 9 14 66, .singleton 2 5, .singleton 3 14, .singleton 2 22, .singleton 18 35, .singleton 9 44, .singleton 6 49, .singleton 2 62])
    (.cover 1 [.tri 8 0 2 4, .tri 8 19 22 34, .tri 8 26 42 54, .tri 6 8 13 15, .tri 6 23 40 52, .edge 8 5 27, .edge 12 2 4, .edge 12 19 34, .edge 6 44 51, .edge 6 48 66, .edge 2 15 49, .edge 9 35 66, .edge 6 14 56, .edge 6 14 64, .edge 6 18 62, .edge 12 42 54, .singleton 12 14, .singleton 18 18, .singleton 12 27, .singleton 15 35, .singleton 9 44, .singleton 6 49, .singleton 6 57, .singleton 6 59])

def g69DualSub_30 : IndepBoundTree :=
  .branch 11
    (.branch 14
      (.cover 1 [.tri 6 10 18 62, .tri 8 0 2 4, .tri 8 26 42 54, .tri 6 8 13 15, .edge 6 7 29, .edge 6 44 51, .edge 6 5 57, .edge 2 15 49, .edge 15 16 35, .edge 18 18 34, .edge 18 3 10, .edge 6 23 35, .edge 2 22 34, .edge 12 42 54, .edge 6 22 52, .edge 12 2 4, .singleton 2 5, .singleton 18 29, .singleton 3 35, .singleton 9 44, .singleton 6 48, .singleton 6 49])
      (.branch 18
        (.cover 1 [.tri 8 0 2 4, .tri 8 26 42 54, .edge 12 30 42, .edge 6 44 51, .edge 6 48 66, .edge 6 54 56, .edge 8 15 49, .edge 6 5 57, .edge 6 22 52, .edge 15 16 35, .edge 9 35 66, .edge 12 3 4, .edge 6 7 29, .edge 6 8 29, .singleton 12 2, .singleton 6 3, .singleton 2 5, .singleton 2 22, .singleton 6 23, .singleton 12 29, .singleton 3 30, .singleton 9 44, .singleton 6 54, .singleton 6 64])
        (.cover 1 [.tri 8 0 2 4, .tri 8 26 42 54, .tri 6 30 42 62, .tri 6 8 13 15, .edge 18 3 10, .edge 6 7 29, .edge 8 22 34, .edge 6 44 51, .edge 6 48 66, .edge 6 54 56, .edge 6 30 42, .edge 6 5 57, .edge 2 15 49, .edge 15 16 35, .edge 9 35 66, .edge 6 23 52, .edge 12 2 4, .singleton 2 5, .singleton 6 10, .singleton 18 29, .singleton 3 30, .singleton 12 34, .singleton 9 44, .singleton 6 49, .singleton 6 54, .singleton 6 64])))
    (.branch 14
      (.branch 18
        (.cover 1 [.tri 8 0 2 4, .tri 8 26 42 54, .tri 6 2 16 59, .tri 6 22 40 52, .edge 6 23 35, .edge 8 5 27, .edge 12 42 54, .edge 2 19 22, .edge 6 44 51, .edge 8 15 49, .edge 9 16 35, .edge 12 3 4, .edge 6 7 29, .edge 6 8 29, .edge 6 2 57, .singleton 6 3, .singleton 18 19, .singleton 12 27, .singleton 12 29, .singleton 9 35, .singleton 9 44, .singleton 6 48])
        (.cover 1 [.tri 8 0 2 4, .tri 8 19 22 34, .tri 8 26 42 54, .tri 6 2 16 59, .tri 6 8 13 15, .tri 6 23 40 52, .edge 6 7 29, .edge 8 5 27, .edge 12 19 34, .edge 12 42 54, .edge 6 44 51, .edge 2 15 49, .edge 18 3 10, .edge 9 16 35, .edge 6 10 62, .edge 6 2 57, .singleton 12 4, .singleton 12 27, .singleton 18 29, .singleton 15 35, .singleton 9 44, .singleton 6 48, .singleton 6 49]))
      (.branch 18
        (.cover 1 [.tri 8 0 2 4, .tri 8 26 42 54, .tri 6 2 16 59, .tri 6 22 40 52, .edge 6 23 35, .edge 8 5 27, .edge 12 30 42, .edge 2 19 22, .edge 6 44 51, .edge 6 48 66, .edge 6 54 56, .edge 8 15 49, .edge 6 57 64, .edge 9 35 66, .edge 9 16 35, .edge 12 3 4, .edge 6 7 29, .edge 6 8 29, .singleton 6 2, .singleton 6 3, .singleton 18 19, .singleton 12 27, .singleton 12 29, .singleton 3 30, .singleton 9 44, .singleton 6 54])
        (.cover 1 [.tri 8 0 2 4, .tri 8 19 22 34, .tri 8 26 42 54, .tri 6 2 16 59, .tri 6 30 42 62, .tri 6 8 13 15, .tri 6 23 40 52, .edge 18 3 10, .edge 6 7 29, .edge 8 5 27, .edge 12 19 34, .edge 6 44 51, .edge 6 48 66, .edge 6 54 56, .edge 6 30 42, .edge 6 57 64, .edge 2 15 49, .edge 9 35 66, .edge 9 16 35, .edge 6 2 4, .singleton 6 4, .singleton 6 10, .singleton 12 27, .singleton 18 29, .singleton 3 30, .singleton 6 35, .singleton 9 44, .singleton 6 49, .singleton 6 54])))

def g69DualSub_31 : IndepBoundTree :=
  .branch 10
    (.branch 65
      (.cover 1 [.tri 8 0 2 4, .tri 8 26 42 54, .edge 6 45 48, .edge 8 5 12, .edge 12 42 54, .edge 6 44 51, .edge 6 4 7, .edge 8 15 49, .edge 6 22 52, .edge 6 20 23, .edge 6 20 59, .edge 6 45 64, .edge 6 2 4, .edge 9 20 44, .edge 6 2 57, .singleton 6 8, .singleton 12 12, .singleton 3 20, .singleton 2 22, .singleton 12 45])
      (.cover 1 [.tri 8 0 2 4, .tri 8 5 12 27, .tri 8 26 42 54, .tri 6 43 57 64, .edge 6 45 48, .edge 8 19 22, .edge 12 12 27, .edge 12 42 54, .edge 6 44 51, .edge 6 4 7, .edge 8 15 49, .edge 9 44 45, .edge 6 20 23, .edge 6 20 59, .edge 6 2 4, .singleton 6 2, .singleton 6 8, .singleton 12 19, .singleton 12 20, .singleton 9 45, .singleton 6 52, .singleton 6 56]))
    (.cover 1 [.tri 8 0 2 4, .tri 8 5 12 27, .tri 8 26 42 54, .tri 6 4 7 50, .tri 6 33 54 56, .tri 6 43 57 64, .c5 6 2 4 50 20 59, .edge 12 3 42, .edge 6 45 48, .edge 12 12 27, .edge 3 20 50, .edge 6 44 51, .edge 8 15 49, .edge 20 19 65, .edge 9 33 45, .edge 6 20 23, .edge 6 22 52, .edge 9 44 45, .singleton 6 2, .singleton 6 3, .singleton 6 8, .singleton 9 20, .singleton 2 22, .singleton 6 54, .singleton 6 62, .singleton 4 65])

def g69DualSub_32 : IndepBoundTree :=
  .branch 65
    (.cover 1 [.tri 8 0 2 4, .tri 8 26 42 54, .tri 6 8 13 15, .edge 12 42 54, .edge 6 44 51, .edge 6 48 66, .edge 6 22 52, .edge 2 15 49, .edge 20 12 29, .edge 4 7 29, .edge 6 20 23, .edge 6 20 59, .edge 6 45 64, .edge 12 2 4, .edge 6 5 57, .edge 9 20 44, .singleton 2 5, .singleton 2 7, .singleton 3 20, .singleton 2 22, .singleton 18 45, .singleton 6 49, .singleton 9 66])
    (.cover 1 [.tri 8 0 2 4, .tri 8 5 12 27, .tri 8 26 42 54, .tri 6 8 13 15, .tri 6 43 57 64, .edge 8 19 22, .edge 12 12 27, .edge 12 42 54, .edge 6 44 51, .edge 6 48 66, .edge 2 15 49, .edge 9 44 45, .edge 6 7 29, .edge 6 20 23, .edge 6 20 59, .edge 12 2 4, .singleton 12 19, .singleton 12 20, .singleton 18 29, .singleton 15 45, .singleton 6 49, .singleton 6 52, .singleton 6 56, .singleton 9 66])

def g69DualSub_33 : IndepBoundTree :=
  .branch 29
    (.branch 65
      (.cover 1 [.tri 8 0 2 4, .tri 8 26 42 54, .edge 6 48 66, .edge 8 15 49, .edge 6 5 57, .edge 6 22 52, .edge 15 33 45, .edge 12 3 4, .edge 6 3 42, .edge 6 13 18, .edge 6 18 62, .edge 6 45 64, .edge 6 42 54, .singleton 12 2, .singleton 2 5, .singleton 12 18, .singleton 2 22, .singleton 3 45, .singleton 6 51, .singleton 6 54, .singleton 9 66])
      (.cover 1 [.tri 8 0 2 4, .tri 8 26 42 54, .tri 6 33 54 56, .tri 6 5 43 57, .edge 6 45 64, .edge 8 19 22, .edge 12 2 4, .edge 2 5 27, .edge 6 48 66, .edge 8 15 49, .edge 9 33 45, .edge 12 3 42, .edge 6 13 18, .edge 6 18 62, .edge 6 52 54, .singleton 6 3, .singleton 12 18, .singleton 12 19, .singleton 18 27, .singleton 9 45, .singleton 6 51, .singleton 9 66]))
    (.branch 65
      (.cover 1 [.tri 8 0 2 4, .tri 8 26 42 54, .tri 6 8 13 15, .edge 6 18 62, .edge 8 5 12, .edge 6 48 66, .edge 6 22 52, .edge 2 15 49, .edge 18 3 17, .edge 15 33 45, .edge 6 7 17, .edge 6 45 64, .edge 12 2 4, .edge 12 42 54, .singleton 12 12, .singleton 18 18, .singleton 2 22, .singleton 3 45, .singleton 6 49, .singleton 6 51, .singleton 6 57, .singleton 9 66])
      (.cover 1 [.tri 8 0 2 4, .tri 8 5 12 27, .tri 8 26 42 54, .tri 6 33 54 56, .tri 6 8 13 15, .tri 6 43 57 64, .edge 6 18 62, .edge 8 19 22, .edge 12 2 4, .edge 12 12 27, .edge 6 48 66, .edge 2 15 49, .edge 18 3 17, .edge 9 33 45, .edge 6 7 17, .edge 6 52 54, .singleton 18 18, .singleton 12 19, .singleton 12 42, .singleton 15 45, .singleton 6 49, .singleton 6 51, .singleton 9 66]))

def g69DualSub_34 : IndepBoundTree :=
  .branch 29
    (.branch 45
      (.branch 65
        (.cover 1 [.tri 8 0 2 4, .tri 8 26 42 54, .edge 12 4 50, .edge 6 2 59, .edge 8 15 49, .edge 6 5 57, .edge 6 22 52, .edge 12 3 42, .edge 6 13 18, .edge 6 18 62, .singleton 6 2, .singleton 6 3, .singleton 2 5, .singleton 12 18, .singleton 2 22, .singleton 6 23, .singleton 3 50, .singleton 6 51, .singleton 12 54, .singleton 15 66])
        (.cover 1 [.tri 8 0 2 4, .tri 8 26 42 54, .tri 6 5 43 57, .edge 8 19 22, .edge 12 4 50, .edge 2 5 27, .edge 6 2 59, .edge 6 54 56, .edge 8 15 49, .edge 6 23 52, .edge 12 3 42, .edge 6 13 18, .edge 6 18 62, .singleton 6 2, .singleton 6 3, .singleton 12 18, .singleton 12 19, .singleton 18 27, .singleton 3 50, .singleton 6 51, .singleton 6 54, .singleton 15 66]))
      (.cover 1 [.tri 8 0 2 4, .tri 8 26 42 54, .tri 6 33 54 56, .tri 6 5 43 57, .edge 12 4 50, .edge 2 5 27, .edge 6 44 51, .edge 6 48 66, .edge 6 2 59, .edge 8 15 49, .edge 6 33 54, .edge 6 23 52, .edge 20 19 65, .edge 4 27 65, .edge 12 3 42, .edge 6 13 18, .edge 6 18 62, .singleton 6 2, .singleton 6 3, .singleton 12 18, .singleton 8 22, .singleton 14 27, .singleton 3 33, .singleton 9 44, .singleton 3 50, .singleton 6 64, .singleton 9 66]))
    (.branch 45
      (.cover 1 [.tri 8 0 2 4, .tri 8 5 12 27, .tri 8 26 42 54, .tri 6 4 7 50, .tri 6 8 13 15, .edge 18 3 17, .edge 6 18 62, .edge 12 12 27, .edge 6 2 59, .edge 6 4 50, .edge 6 23 52, .edge 2 15 49, .edge 20 19 65, .edge 4 56 65, .edge 6 2 57, .edge 2 54 56, .edge 10 42 54, .singleton 6 17, .singleton 18 18, .singleton 8 22, .singleton 2 42, .singleton 6 43, .singleton 6 49, .singleton 3 50, .singleton 6 51, .singleton 15 66])
      (.cover 1 [.tri 8 0 2 4, .tri 8 5 12 27, .tri 8 26 42 54, .tri 6 4 7 50, .tri 6 33 54 56, .tri 6 8 13 15, .tri 6 43 57 64, .edge 18 3 17, .edge 6 18 62, .edge 12 12 27, .edge 6 44 51, .edge 6 48 66, .edge 6 2 59, .edge 6 4 50, .edge 6 33 54, .edge 6 23 52, .edge 2 15 49, .edge 20 19 65, .singleton 6 2, .singleton 6 17, .singleton 18 18, .singleton 8 22, .singleton 3 33, .singleton 12 42, .singleton 9 44, .singleton 6 49, .singleton 3 50, .singleton 4 65, .singleton 9 66]))

def g69DualSub_35 : IndepBoundTree :=
  .branch 61
    (.cover 1 [.tri 6 11 20 59, .tri 6 14 56 65, .tri 8 0 2 4, .tri 8 5 12 27, .tri 8 19 22 34, .tri 8 26 42 54, .tri 6 23 40 52, .tri 6 43 57 64, .edge 18 11 20, .edge 18 14 65, .edge 12 2 16, .edge 12 33 54, .edge 12 12 27, .edge 12 19 34, .edge 6 4 7, .edge 6 42 62, .edge 8 15 49, .edge 6 3 4, .edge 6 3 42, .singleton 6 3, .singleton 3 16, .singleton 3 33, .singleton 6 48, .singleton 6 51])
    (.branch 11
      (.cover 1 [.tri 6 14 45 64, .tri 6 14 56 65, .tri 8 0 2 4, .tri 8 26 42 54, .tri 6 4 7 50, .tri 6 5 43 57, .c5 12 3 10 33 54 42, .edge 12 14 65, .edge 8 22 34, .edge 12 2 16, .edge 6 45 48, .edge 2 5 12, .edge 6 44 51, .edge 6 10 62, .edge 8 15 49, .edge 6 23 52, .edge 9 44 45, .edge 6 10 50, .edge 3 33 45, .edge 3 4 50, .edge 3 3 4, .singleton 3 3, .singleton 6 8, .singleton 18 12, .singleton 3 16, .singleton 12 34, .singleton 6 65])
      (.cover 1 [.tri 6 14 45 64, .tri 6 14 56 65, .tri 8 0 2 4, .tri 8 5 12 27, .tri 8 19 22 34, .tri 8 26 42 54, .tri 6 2 16 59, .tri 6 4 7 50, .tri 6 23 40 52, .c5 12 3 10 33 54 42, .edge 12 12 27, .edge 12 19 34, .edge 6 45 48, .edge 6 44 51, .edge 6 10 62, .edge 8 15 49, .edge 6 2 16, .edge 9 20 44, .edge 9 20 50, .edge 12 14 45, .edge 6 3 10, .edge 6 43 57, .singleton 6 4, .singleton 6 8, .singleton 3 16, .singleton 6 20, .singleton 3 33, .singleton 18 65]))

def g69DualSub_36 : IndepBoundTree :=
  .cover 1 [.tri 6 11 20 59, .tri 6 14 56 65, .tri 6 20 23 35, .tri 8 0 2 4, .tri 8 5 12 27, .tri 8 19 22 34, .tri 8 26 42 54, .tri 6 30 42 62, .tri 6 43 57 64, .c5 12 2 4 3 17 16, .edge 12 33 54, .edge 12 12 27, .edge 12 19 34, .edge 6 35 51, .edge 6 48 66, .edge 6 7 17, .edge 8 15 49, .edge 12 11 20, .edge 3 16 35, .edge 6 3 17, .edge 6 40 52, .edge 18 14 65, .edge 9 35 66, .edge 6 30 42, .singleton 6 11, .singleton 6 13, .singleton 3 30, .singleton 3 33]

def g69DualSub_37 : IndepBoundTree :=
  .branch 14
    (.cover 1 [.tri 6 11 20 59, .tri 6 20 23 35, .tri 8 0 2 4, .tri 8 5 12 27, .tri 8 19 22 34, .tri 8 26 42 54, .tri 6 8 13 15, .edge 12 19 34, .edge 2 15 49, .edge 12 12 29, .edge 15 16 35, .edge 6 7 29, .edge 12 11 27, .edge 12 20 44, .edge 3 35 51, .edge 12 42 54, .edge 3 44 51, .edge 6 2 57, .edge 6 4 43, .edge 6 40 52, .edge 6 2 4, .singleton 6 11, .singleton 6 29, .singleton 6 48, .singleton 6 49])
    (.branch 11
      (.cover 1 [.tri 8 0 2 4, .tri 8 26 42 54, .tri 6 5 43 57, .tri 6 8 13 15, .edge 6 45 64, .edge 6 56 65, .edge 8 22 34, .edge 12 30 42, .edge 2 5 12, .edge 2 15 49, .edge 18 12 29, .edge 15 16 35, .edge 9 35 66, .edge 15 44 45, .edge 6 7 29, .edge 3 45 48, .edge 12 2 4, .edge 3 48 66, .edge 6 23 52, .singleton 3 30, .singleton 12 34, .singleton 6 49, .singleton 6 51, .singleton 12 54, .singleton 18 65, .singleton 3 66])
      (.branch 35
        (.cover 1 [.tri 8 0 2 4, .tri 8 5 12 27, .tri 8 19 22 34, .tri 8 26 42 54, .tri 6 8 13 15, .tri 6 43 57 64, .edge 15 44 45, .edge 6 45 48, .edge 12 30 42, .edge 12 19 34, .edge 6 2 59, .edge 2 15 49, .edge 12 12 29, .edge 12 27 65, .edge 6 7 29, .edge 6 56 65, .edge 6 2 4, .edge 6 52 54, .singleton 6 4, .singleton 6 29, .singleton 3 30, .singleton 6 40, .singleton 3 45, .singleton 6 49, .singleton 6 54, .singleton 6 65])
        (.branch 65
          (.cover 1 [.tri 8 0 2 4, .tri 8 26 42 54, .tri 6 2 16 59, .tri 6 8 13 15, .tri 6 22 40 52, .edge 6 20 23, .edge 12 30 42, .edge 2 22 34, .edge 6 44 51, .edge 6 48 66, .edge 6 2 16, .edge 2 15 49, .edge 20 12 29, .edge 9 20 44, .edge 4 7 29, .edge 6 45 64, .edge 2 4 7, .edge 6 5 57, .singleton 10 4, .singleton 2 5, .singleton 3 16, .singleton 9 20, .singleton 3 30, .singleton 18 34, .singleton 18 45, .singleton 6 49, .singleton 12 54, .singleton 9 66])
          (.cover 1 [.tri 8 0 2 4, .tri 8 5 12 27, .tri 8 19 22 34, .tri 8 26 42 54, .tri 6 2 16 59, .tri 6 8 13 15, .tri 6 23 40 52, .tri 6 43 57 64, .edge 15 20 44, .edge 12 30 42, .edge 12 12 27, .edge 12 19 34, .edge 6 48 66, .edge 6 54 56, .edge 6 2 16, .edge 2 15 49, .edge 6 7 29, .singleton 12 4, .singleton 3 16, .singleton 9 20, .singleton 18 29, .singleton 3 30, .singleton 24 45, .singleton 6 49, .singleton 6 51, .singleton 6 54, .singleton 9 66]))))

def g69DualSub_38 : IndepBoundTree :=
  .branch 20
    (.cover 1 [.tri 6 7 17 29, .tri 8 0 2 4, .tri 8 5 12 27, .tri 8 19 22 34, .tri 8 26 42 54, .tri 6 8 13 15, .c5 12 2 4 3 17 16, .edge 12 33 54, .edge 12 12 27, .edge 12 19 34, .edge 6 43 57, .edge 2 15 49, .edge 3 16 17, .edge 6 18 62, .edge 3 17 29, .edge 6 3 42, .edge 6 40 42, .singleton 18 18, .singleton 15 29, .singleton 3 33, .singleton 6 48, .singleton 6 49, .singleton 6 51, .singleton 6 52])
    (.branch 11
      (.cover 1 [.tri 6 7 17 29, .tri 8 0 2 4, .tri 8 26 42 54, .tri 6 5 43 57, .tri 6 8 13 15, .c5 12 2 4 3 17 16, .edge 12 33 54, .edge 2 5 12, .edge 6 44 51, .edge 2 15 49, .edge 20 18 34, .edge 18 12 29, .edge 4 18 62, .edge 6 23 35, .edge 3 16 35, .edge 6 3 42, .edge 2 42 62, .edge 6 22 52, .singleton 6 17, .singleton 2 22, .singleton 3 33, .singleton 15 35, .singleton 4 42, .singleton 9 44, .singleton 6 48, .singleton 6 49, .singleton 15 50])
      (.cover 1 [.tri 6 7 17 29, .tri 8 0 2 4, .tri 8 5 12 27, .tri 8 19 22 34, .tri 8 26 42 54, .tri 6 2 16 59, .tri 6 8 13 15, .tri 6 23 40 52, .c5 6 2 4 3 17 16, .edge 12 33 54, .edge 12 12 27, .edge 12 19 34, .edge 6 4 50, .edge 6 44 51, .edge 6 43 57, .edge 2 15 49, .edge 12 17 29, .edge 6 18 62, .edge 3 16 35, .edge 12 3 42, .singleton 18 18, .singleton 6 29, .singleton 3 33, .singleton 21 35, .singleton 9 44, .singleton 6 48, .singleton 6 49, .singleton 9 50]))

def g69DualSub_39 : IndepBoundTree :=
  .cover 1 [.tri 6 7 17 29, .tri 8 0 2 4, .tri 8 5 12 27, .tri 8 19 22 34, .tri 8 26 42 54, .tri 6 30 42 62, .tri 6 33 54 56, .tri 6 8 13 15, .tri 6 43 57 64, .c5 12 2 4 3 17 16, .edge 12 18 34, .edge 6 48 66, .edge 2 15 49, .edge 3 16 17, .edge 12 19 65, .edge 12 27 65, .edge 9 33 45, .edge 12 12 29, .edge 3 17 29, .edge 6 30 42, .edge 6 40 52, .singleton 6 3, .singleton 12 18, .singleton 3 29, .singleton 3 30, .singleton 15 45, .singleton 6 49, .singleton 6 51, .singleton 6 54, .singleton 9 66]

def g69DualSub_40 : IndepBoundTree :=
  .branch 11
    (.branch 45
      (.cover 1 [.tri 8 0 2 4, .tri 8 26 42 54, .tri 6 5 43 57, .tri 6 8 13 15, .edge 15 35 66, .edge 6 35 51, .edge 6 56 65, .edge 12 4 50, .edge 2 5 12, .edge 2 15 49, .edge 20 18 34, .edge 4 18 62, .edge 3 23 35, .edge 12 42 54, .edge 6 22 52, .singleton 12 2, .singleton 18 12, .singleton 2 22, .singleton 3 23, .singleton 6 49, .singleton 3 50, .singleton 2 62, .singleton 18 65])
      (.branch 18
        (.branch 35
          (.branch 65
            (.cover 1 [.tri 8 0 2 4, .tri 8 26 42 54, .edge 8 5 12, .edge 12 4 50, .edge 12 33 54, .edge 8 15 49, .edge 6 22 52, .edge 6 57 64, .singleton 12 2, .singleton 6 8, .singleton 12 12, .singleton 2 22, .singleton 3 33, .singleton 12 42, .singleton 15 44, .singleton 6 48, .singleton 3 50])
            (.cover 1 [.tri 8 0 2 4, .tri 8 26 42 54, .tri 6 33 54 56, .tri 6 5 43 57, .edge 12 4 50, .edge 2 5 12, .edge 6 42 54, .edge 8 15 49, .edge 6 22 52, .singleton 12 2, .singleton 6 8, .singleton 18 12, .singleton 2 22, .singleton 9 33, .singleton 6 42, .singleton 15 44, .singleton 6 48, .singleton 3 50, .singleton 6 64]))
          (.cover 1 [.tri 8 0 2 4, .tri 8 26 42 54, .tri 6 33 54 56, .tri 6 5 43 57, .edge 12 4 50, .edge 2 5 12, .edge 6 44 51, .edge 6 48 66, .edge 6 42 54, .edge 8 15 49, .edge 6 22 52, .singleton 12 2, .singleton 6 8, .singleton 18 12, .singleton 2 22, .singleton 6 23, .singleton 9 33, .singleton 6 42, .singleton 9 44, .singleton 3 50, .singleton 6 64, .singleton 24 65, .singleton 9 66]))
        (.cover 1 [.tri 8 0 2 4, .tri 8 26 42 54, .tri 6 33 54 56, .tri 6 5 43 57, .tri 6 8 13 15, .edge 8 22 34, .edge 12 4 50, .edge 2 5 12, .edge 6 44 51, .edge 6 48 66, .edge 6 42 62, .edge 6 33 54, .edge 2 15 49, .edge 9 35 66, .edge 6 23 35, .singleton 12 2, .singleton 18 12, .singleton 3 33, .singleton 12 34, .singleton 9 35, .singleton 6 42, .singleton 9 44, .singleton 6 49, .singleton 3 50, .singleton 6 52, .singleton 6 64, .singleton 24 65])))
    (.cover 1 [.tri 8 0 2 4, .tri 8 5 12 27, .tri 8 19 22 34, .tri 8 26 42 54, .tri 6 33 54 56, .tri 6 8 13 15, .tri 6 23 40 52, .tri 6 43 57 64, .edge 12 4 50, .edge 12 12 27, .edge 6 2 59, .edge 2 15 49, .edge 15 35 66, .edge 15 44 45, .edge 12 18 34, .edge 12 19 65, .edge 9 33 45, .edge 6 18 62, .edge 6 35 51, .edge 6 42 54, .singleton 6 2, .singleton 6 18, .singleton 3 35, .singleton 6 42, .singleton 6 48, .singleton 6 49, .singleton 3 50, .singleton 12 65])

def g69DualSub_41 : IndepBoundTree :=
  .branch 11
    (.branch 35
      (.branch 45
        (.cover 1 [.tri 8 0 2 4, .tri 8 26 42 54, .tri 6 4 7 50, .tri 6 30 42 62, .tri 6 5 43 57, .tri 6 8 13 15, .edge 20 12 29, .edge 20 18 34, .edge 6 56 65, .edge 6 2 4, .edge 6 30 42, .edge 2 15 49, .edge 6 52 54, .singleton 6 2, .singleton 18 3, .singleton 2 5, .singleton 4 18, .singleton 8 22, .singleton 4 29, .singleton 3 30, .singleton 6 49, .singleton 9 50, .singleton 6 54, .singleton 18 65])
        (.branch 18
          (.cover 1 [.tri 8 0 2 4, .tri 8 26 42 54, .tri 6 4 7 50, .tri 6 33 54 56, .tri 6 5 43 57, .edge 12 30 42, .edge 2 5 12, .edge 6 2 4, .edge 8 15 49, .edge 6 33 54, .edge 6 22 52, .edge 18 12 29, .edge 6 8 29, .singleton 6 2, .singleton 18 3, .singleton 2 22, .singleton 3 30, .singleton 3 33, .singleton 15 44, .singleton 6 48, .singleton 9 50, .singleton 6 64, .singleton 24 65])
          (.cover 1 [.tri 8 0 2 4, .tri 8 26 42 54, .tri 6 4 7 50, .tri 6 30 42 62, .tri 6 33 54 56, .tri 6 5 43 57, .tri 6 8 13 15, .edge 20 12 29, .edge 8 22 34, .edge 6 2 4, .edge 6 30 42, .edge 6 33 54, .edge 2 15 49, .singleton 6 2, .singleton 18 3, .singleton 2 5, .singleton 4 29, .singleton 3 30, .singleton 3 33, .singleton 12 34, .singleton 15 44, .singleton 6 48, .singleton 6 49, .singleton 9 50, .singleton 6 52, .singleton 6 64, .singleton 24 65])))
      (.branch 45
        (.branch 18
          (.cover 1 [.tri 8 0 2 4, .tri 8 26 42 54, .tri 6 4 7 50, .tri 6 5 43 57, .edge 6 56 65, .edge 12 2 16, .edge 12 30 42, .edge 2 5 12, .edge 8 15 49, .edge 6 4 50, .edge 6 22 52, .edge 18 12 29, .edge 6 8 29, .singleton 18 3, .singleton 3 16, .singleton 2 22, .singleton 6 23, .singleton 3 30, .singleton 3 50, .singleton 6 51, .singleton 12 54, .singleton 18 65, .singleton 15 66])
          (.cover 1 [.tri 8 0 2 4, .tri 8 26 42 54, .tri 6 4 7 50, .tri 6 30 42 62, .tri 6 5 43 57, .tri 6 8 13 15, .edge 20 12 29, .edge 6 56 65, .edge 8 22 34, .edge 12 2 16, .edge 6 4 50, .edge 6 30 42, .edge 6 23 52, .edge 2 15 49, .singleton 18 3, .singleton 2 5, .singleton 3 16, .singleton 4 29, .singleton 3 30, .singleton 12 34, .singleton 6 49, .singleton 3 50, .singleton 6 51, .singleton 12 54, .singleton 18 65, .singleton 15 66]))
        (.cover 1 [.tri 8 0 2 4, .tri 8 26 42 54, .tri 6 4 7 50, .tri 6 30 42 62, .tri 6 33 54 56, .tri 6 5 43 57, .tri 6 8 13 15, .edge 20 12 29, .edge 20 18 34, .edge 12 2 16, .edge 6 44 51, .edge 6 48 66, .edge 6 4 50, .edge 6 30 42, .edge 6 33 54, .edge 6 23 52, .edge 2 15 49, .singleton 18 3, .singleton 2 5, .singleton 3 16, .singleton 4 18, .singleton 8 22, .singleton 4 29, .singleton 3 30, .singleton 3 33, .singleton 9 44, .singleton 6 49, .singleton 3 50, .singleton 6 64, .singleton 24 65, .singleton 9 66])))
    (.cover 1 [.tri 8 0 2 4, .tri 8 5 12 27, .tri 8 19 22 34, .tri 8 26 42 54, .tri 6 2 16 59, .tri 6 4 7 50, .tri 6 30 42 62, .tri 6 33 54 56, .tri 6 8 13 15, .tri 6 23 40 52, .tri 6 43 57 64, .edge 12 12 29, .edge 12 18 34, .edge 6 4 50, .edge 6 30 42, .edge 2 15 49, .edge 15 35 66, .edge 15 44 45, .edge 12 19 65, .edge 12 27 65, .edge 9 16 35, .edge 9 33 45, .singleton 6 2, .singleton 18 3, .singleton 12 18, .singleton 12 29, .singleton 3 30, .singleton 6 48, .singleton 6 49, .singleton 3 50, .singleton 6 51, .singleton 6 54])

def g69DualSub_42 : IndepBoundTree :=
  .branch 31
    (.branch 17
      (.cover 1 [.tri 8 0 2 4, .tri 8 6 15 47, .tri 8 26 42 54, .tri 8 38 49 60, .tri 6 48 60 66, .edge 8 5 27, .edge 12 2 4, .edge 12 6 47, .edge 6 38 51, .edge 6 54 56, .edge 6 60 66, .edge 6 57 64, .edge 6 18 62, .edge 6 24 38, .edge 6 39 54, .edge 6 8 13, .singleton 18 18, .singleton 8 22, .singleton 6 23, .singleton 12 24, .singleton 12 27, .singleton 12 39, .singleton 12 42, .singleton 6 59, .singleton 3 66])
      (.cover 1 [.tri 8 0 2 4, .tri 8 6 15 47, .tri 8 26 42 54, .tri 8 38 49 60, .tri 6 48 60 66, .tri 6 8 13 68, .edge 8 5 27, .edge 6 2 59, .edge 6 38 51, .edge 6 54 56, .edge 6 60 66, .edge 6 57 64, .edge 12 6 18, .edge 12 29 47, .edge 6 2 24, .edge 12 3 4, .edge 6 3 42, .edge 6 7 29, .edge 6 18 62, .edge 6 24 38, .edge 6 39 54, .singleton 6 18, .singleton 8 22, .singleton 6 23, .singleton 6 24, .singleton 12 27, .singleton 6 29, .singleton 12 39, .singleton 6 42, .singleton 3 66]))
    (.branch 55
      (.branch 10
        (.cover 1 [.tri 8 0 2 4, .tri 8 6 15 47, .tri 8 26 42 54, .tri 8 38 49 60, .tri 6 38 44 51, .edge 8 19 22, .edge 12 6 47, .edge 12 42 54, .edge 6 2 59, .edge 6 48 60, .edge 6 38 44, .edge 6 23 52, .edge 6 2 24, .edge 6 7 29, .edge 6 39 60, .edge 6 8 13, .singleton 12 4, .singleton 8 5, .singleton 12 19, .singleton 12 24, .singleton 18 29, .singleton 12 39, .singleton 3 44, .singleton 6 56, .singleton 6 64])
        (.cover 1 [.tri 8 0 2 4, .tri 8 6 15 47, .tri 8 26 42 54, .tri 8 38 49 60, .tri 6 38 44 51, .tri 6 8 13 68, .edge 8 19 22, .edge 6 2 59, .edge 6 48 60, .edge 6 54 56, .edge 6 38 44, .edge 6 23 52, .edge 12 6 18, .edge 12 29 47, .edge 6 2 24, .edge 12 3 4, .edge 6 3 42, .edge 6 7 29, .edge 6 18 62, .edge 6 39 54, .edge 6 39 60, .singleton 8 5, .singleton 6 18, .singleton 12 19, .singleton 12 24, .singleton 6 29, .singleton 6 39, .singleton 6 42, .singleton 3 44, .singleton 6 64]))
      (.cover 1 [.tri 18 3 10 17, .tri 6 7 17 29, .tri 6 10 18 62, .tri 8 0 2 4, .tri 8 6 15 47, .tri 8 26 42 54, .tri 8 38 49 60, .tri 6 38 44 51, .tri 6 48 60 66, .tri 6 8 13 68, .edge 12 6 18, .edge 12 29 47, .edge 8 5 27, .edge 8 19 22, .edge 12 2 4, .edge 12 42 54, .edge 6 38 44, .edge 6 60 66, .edge 6 23 52, .edge 6 57 64, .singleton 6 18, .singleton 12 19, .singleton 18 24, .singleton 12 27, .singleton 6 29, .singleton 18 39, .singleton 3 44, .singleton 6 56, .singleton 6 59, .singleton 3 66]))

def g69DualSub_43 : IndepBoundTree :=
  .cover 1 [.tri 20 6 18 61, .tri 6 7 17 29, .tri 8 0 2 4, .tri 8 26 42 54, .tri 8 38 49 60, .tri 6 2 16 59, .tri 6 30 42 62, .tri 6 48 60 66, .tri 6 8 13 68, .c5 6 2 4 3 17 16, .c5 6 14 30 42 54 39, .c5 6 24 35 66 60 38, .edge 8 5 27, .edge 8 15 47, .edge 6 3 4, .edge 12 29 47, .edge 6 29 61, .edge 12 14 39, .edge 12 24 35, .edge 8 22 34, .edge 6 3 17, .edge 6 14 56, .edge 4 18 34, .edge 6 23 35, .edge 3 16 17, .edge 3 17 30, .edge 6 38 51, .edge 6 57 64, .singleton 12 27, .singleton 8 34, .singleton 6 40, .singleton 6 54, .singleton 7 61, .singleton 3 66]

def g69DualSub_44 : IndepBoundTree :=
  .branch 61
    (.branch 35
      (.cover 1 [.tri 8 0 2 4, .tri 8 19 22 34, .tri 8 26 42 54, .tri 8 38 49 60, .tri 6 30 42 62, .edge 8 15 47, .edge 12 19 34, .edge 12 38 60, .edge 6 4 7, .edge 6 54 56, .edge 6 30 42, .edge 6 13 68, .edge 6 3 4, .edge 6 11 59, .edge 6 39 54, .edge 6 40 52, .singleton 12 2, .singleton 12 3, .singleton 8 5, .singleton 18 11, .singleton 3 30, .singleton 12 39, .singleton 12 47, .singleton 6 48, .singleton 6 64])
      (.cover 1 [.tri 8 0 2 4, .tri 8 19 22 34, .tri 8 26 42 54, .tri 8 38 49 60, .tri 6 30 42 62, .tri 6 23 40 52, .edge 8 15 47, .edge 6 4 7, .edge 6 48 60, .edge 6 54 56, .edge 6 30 42, .edge 6 13 68, .edge 12 11 19, .edge 12 34 46, .edge 12 2 24, .edge 6 3 4, .edge 6 11 59, .edge 6 24 38, .edge 6 39 54, .edge 6 39 60, .edge 6 46 51, .singleton 12 3, .singleton 8 5, .singleton 6 11, .singleton 3 30, .singleton 6 38, .singleton 6 39, .singleton 6 46, .singleton 12 47, .singleton 6 64]))
    (.branch 18
      (.cover 1 [.tri 6 35 46 51, .tri 8 0 2 4, .tri 8 26 42 54, .tri 8 38 49 60, .tri 6 22 40 52, .edge 18 35 46, .edge 12 30 42, .edge 12 38 44, .edge 2 19 22, .edge 6 48 60, .edge 6 54 56, .edge 6 8 68, .edge 18 11 19, .edge 20 29 47, .edge 12 3 4, .edge 4 7 29, .edge 6 11 59, .edge 6 39 54, .edge 6 39 60, .edge 12 2 24, .singleton 6 3, .singleton 8 5, .singleton 2 7, .singleton 8 15, .singleton 6 23, .singleton 6 24, .singleton 3 30, .singleton 6 39, .singleton 3 44, .singleton 6 64])
      (.cover 1 [.tri 6 35 46 51, .tri 8 0 2 4, .tri 8 6 15 47, .tri 8 19 22 34, .tri 8 26 42 54, .tri 8 38 49 60, .tri 6 30 42 62, .tri 6 8 13 68, .tri 6 23 40 52, .edge 18 3 10, .edge 12 38 44, .edge 6 48 60, .edge 6 54 56, .edge 6 30 42, .edge 12 11 19, .edge 18 24 35, .edge 12 29 47, .edge 12 6 46, .edge 6 7 29, .edge 6 11 59, .edge 6 34 46, .edge 6 39 54, .edge 6 39 60, .edge 12 2 4, .singleton 8 5, .singleton 6 10, .singleton 6 11, .singleton 6 29, .singleton 3 30, .singleton 6 34, .singleton 6 39, .singleton 3 44, .singleton 6 64]))

def g69DualSub_45 : IndepBoundTree :=
  .branch 61
    (.cover 1 [.tri 6 35 46 51, .tri 8 0 2 4, .tri 8 19 22 34, .tri 8 26 42 54, .tri 8 38 49 60, .tri 6 2 16 59, .tri 6 30 42 62, .tri 6 48 60 66, .tri 6 23 40 52, .c5 6 2 4 3 17 16, .c5 6 14 30 42 54 39, .c5 6 24 35 66 60 38, .edge 8 15 47, .edge 6 24 38, .edge 20 11 27, .edge 4 11 19, .edge 12 3 17, .edge 12 14 39, .edge 12 34 46, .edge 6 35 46, .edge 6 7 17, .edge 6 14 56, .edge 6 24 35, .edge 6 5 57, .edge 6 13 68, .singleton 6 4, .singleton 2 5, .singleton 3 16, .singleton 8 19, .singleton 3 30, .singleton 12 47, .singleton 6 54, .singleton 6 64, .singleton 3 66])
    (.branch 17
      (.cover 1 [.tri 6 35 46 51, .tri 8 0 2 4, .tri 8 6 15 47, .tri 8 19 22 34, .tri 8 26 42 54, .tri 8 38 49 60, .tri 6 48 60 66, .tri 6 23 40 52, .c5 6 24 35 66 60 38, .edge 12 2 4, .edge 12 6 47, .edge 6 38 44, .edge 20 11 27, .edge 18 14 39, .edge 4 11 19, .edge 6 13 18, .edge 6 14 56, .edge 6 18 62, .edge 8 19 34, .edge 12 42 54, .edge 3 35 66, .edge 6 5 57, .edge 4 18 34, .edge 9 35 46, .singleton 2 5, .singleton 6 8, .singleton 8 18, .singleton 12 24, .singleton 9 44, .singleton 9 46, .singleton 6 59, .singleton 6 64])
      (.branch 35
        (.cover 1 [.tri 6 10 18 62, .tri 8 0 2 4, .tri 8 6 15 47, .tri 8 19 22 34, .tri 8 26 42 54, .tri 8 38 49 60, .tri 6 8 13 68, .c5 12 14 30 42 54 39, .edge 12 38 44, .edge 6 14 56, .edge 6 48 60, .edge 3 14 30, .edge 6 40 52, .edge 20 11 27, .edge 18 3 10, .edge 4 11 19, .edge 12 29 47, .edge 12 6 18, .edge 6 7 29, .edge 6 18 34, .edge 6 19 34, .edge 6 2 59, .edge 3 14 39, .edge 3 39 60, .edge 6 5 57, .edge 6 2 4, .singleton 6 4, .singleton 2 5, .singleton 2 19, .singleton 6 29, .singleton 3 44, .singleton 3 60, .singleton 6 64])
        (.branch 14
          (.cover 1 [.tri 6 10 18 62, .tri 8 0 2 4, .tri 8 6 15 47, .tri 8 19 22 34, .tri 8 26 42 54, .tri 8 38 49 60, .tri 6 2 16 59, .tri 6 38 44 51, .tri 6 8 13 68, .tri 6 23 40 52, .edge 12 42 54, .edge 6 48 60, .edge 6 2 16, .edge 6 38 44, .edge 20 11 27, .edge 18 3 10, .edge 12 6 46, .edge 4 11 19, .edge 12 29 47, .edge 12 34 46, .edge 6 7 29, .edge 6 5 57, .singleton 12 4, .singleton 2 5, .singleton 3 16, .singleton 18 18, .singleton 8 19, .singleton 18 24, .singleton 6 29, .singleton 3 44, .singleton 6 60])
          (.branch 18
            (.cover 1 [.tri 8 0 2 4, .tri 8 26 42 54, .tri 8 38 49 60, .tri 6 2 16 59, .tri 6 38 44 51, .tri 6 48 60 66, .tri 6 22 40 52, .edge 12 30 42, .edge 2 19 22, .edge 6 54 56, .edge 6 2 16, .edge 6 38 44, .edge 6 60 66, .edge 6 8 68, .edge 6 57 64, .edge 18 11 19, .edge 6 11 27, .edge 20 29 47, .edge 12 3 4, .edge 4 7 29, .edge 6 39 54, .edge 8 5 27, .singleton 6 3, .singleton 2 7, .singleton 8 15, .singleton 3 16, .singleton 6 23, .singleton 18 24, .singleton 6 27, .singleton 3 30, .singleton 12 39, .singleton 3 44, .singleton 24 46, .singleton 3 66])
            (.cover 1 [.tri 8 0 2 4, .tri 8 6 15 47, .tri 8 19 22 34, .tri 8 26 42 54, .tri 8 38 49 60, .tri 6 2 16 59, .tri 6 30 42 62, .tri 6 38 44 51, .tri 6 48 60 66, .tri 6 8 13 68, .tri 6 23 40 52, .edge 18 3 10, .edge 6 54 56, .edge 6 2 16, .edge 6 30 42, .edge 6 38 44, .edge 6 60 66, .edge 6 57 64, .edge 20 11 27, .edge 12 6 46, .edge 4 11 19, .edge 12 29 47, .edge 12 34 46, .edge 6 7 29, .edge 6 39 54, .singleton 12 4, .singleton 8 5, .singleton 6 10, .singleton 3 16, .singleton 8 19, .singleton 18 24, .singleton 6 29, .singleton 3 30, .singleton 12 39, .singleton 3 44, .singleton 3 66])))))

def g69DualSub_46 : IndepBoundTree :=
  .branch 36
    (.cover 1 [.tri 6 32 45 48, .tri 8 0 2 4, .tri 8 5 12 27, .tri 8 26 42 54, .tri 8 38 49 60, .tri 6 4 7 50, .tri 6 43 57 64, .edge 8 6 15, .edge 6 2 59, .edge 6 38 51, .edge 6 42 62, .edge 6 4 50, .edge 6 8 68, .edge 12 27 65, .edge 18 32 45, .edge 6 2 24, .edge 6 3 42, .edge 6 24 38, .edge 12 39 60, .edge 6 56 65, .edge 6 39 54, .singleton 12 3, .singleton 12 6, .singleton 12 12, .singleton 8 22, .singleton 6 23, .singleton 6 24, .singleton 3 50, .singleton 6 54, .singleton 6 65])
    (.branch 29
      (.cover 1 [.tri 6 32 45 48, .tri 8 0 2 4, .tri 8 26 42 54, .tri 8 38 49 60, .tri 6 5 43 57, .edge 18 32 45, .edge 12 4 50, .edge 12 60 66, .edge 2 5 27, .edge 6 2 59, .edge 6 38 51, .edge 6 13 68, .edge 20 6 18, .edge 18 27 65, .edge 6 2 24, .edge 12 3 42, .edge 4 18 62, .edge 6 24 38, .edge 6 56 65, .edge 12 39 54, .singleton 6 3, .singleton 8 15, .singleton 8 22, .singleton 6 23, .singleton 6 24, .singleton 6 39, .singleton 3 50, .singleton 2 62, .singleton 6 64, .singleton 3 66])
      (.branch 32
        (.cover 1 [.tri 8 0 2 4, .tri 8 26 42 54, .tri 8 38 49 60, .tri 6 4 7 50, .tri 6 8 13 15, .edge 6 17 68, .edge 12 60 66, .edge 2 6 15, .edge 6 2 59, .edge 6 38 51, .edge 6 4 50, .edge 6 43 64, .edge 18 6 18, .edge 20 27 65, .edge 18 3 17, .edge 6 2 24, .edge 6 18 62, .edge 6 24 38, .edge 12 39 54, .edge 4 56 65, .singleton 8 5, .singleton 8 22, .singleton 6 23, .singleton 6 24, .singleton 6 39, .singleton 12 42, .singleton 3 50, .singleton 2 56, .singleton 3 66])
        (.cover 1 [.tri 8 0 2 4, .tri 8 5 12 27, .tri 8 6 15 47, .tri 8 26 42 54, .tri 8 38 49 60, .tri 6 4 7 50, .tri 6 48 60 66, .tri 6 8 13 68, .tri 6 43 57 64, .edge 18 3 17, .edge 18 39 45, .edge 12 6 47, .edge 12 12 27, .edge 6 2 59, .edge 6 38 51, .edge 6 4 50, .edge 6 60 66, .edge 6 2 24, .edge 6 18 62, .edge 6 24 38, .edge 6 56 65, .edge 12 42 54, .singleton 6 17, .singleton 18 18, .singleton 8 22, .singleton 6 23, .singleton 6 24, .singleton 6 45, .singleton 3 50, .singleton 18 65, .singleton 3 66])))

def g69DualSub_47 : IndepBoundTree :=
  .branch 36
    (.cover 1 [.tri 20 27 55 65, .tri 6 32 45 48, .tri 8 0 2 4, .tri 8 26 42 54, .tri 8 38 49 60, .tri 6 4 7 50, .tri 6 33 54 56, .tri 6 38 44 51, .tri 6 43 57 64, .c5 6 2 4 50 20 24, .c5 6 3 10 33 54 42, .c5 6 38 44 45 39 60, .edge 8 5 12, .edge 8 6 15, .edge 6 39 60, .edge 12 12 32, .edge 6 32 55, .edge 12 3 10, .edge 12 20 24, .edge 8 19 22, .edge 6 10 62, .edge 4 19 65, .edge 6 20 23, .edge 6 39 45, .edge 3 33 45, .edge 3 44 45, .edge 6 2 59, .edge 6 8 68, .singleton 12 6, .singleton 8 19, .singleton 6 42, .singleton 3 50, .singleton 6 52, .singleton 7 55])
    (.branch 55
      (.cover 1 [.tri 6 10 18 62, .tri 8 0 2 4, .tri 8 6 15 47, .tri 8 26 42 54, .tri 8 38 49 60, .tri 6 4 7 50, .tri 6 33 54 56, .tri 6 38 44 51, .tri 6 8 13 68, .c5 6 2 4 50 20 24, .c5 6 3 10 33 54 42, .c5 6 38 44 45 39 60, .edge 8 19 22, .edge 6 3 42, .edge 20 12 29, .edge 4 29 47, .edge 12 6 18, .edge 6 10 18, .edge 12 20 24, .edge 12 39 45, .edge 6 3 10, .edge 6 20 23, .edge 6 45 48, .edge 6 5 43, .edge 6 2 59, .singleton 2 5, .singleton 12 19, .singleton 3 33, .singleton 3 44, .singleton 8 47, .singleton 3 50, .singleton 6 52, .singleton 6 60, .singleton 6 64])
      (.branch 10
        (.cover 1 [.tri 6 32 45 48, .tri 8 0 2 4, .tri 8 5 12 27, .tri 8 6 15 47, .tri 8 26 42 54, .tri 8 38 49 60, .tri 6 38 44 51, .tri 6 43 57 64, .c5 6 38 44 45 39 60, .edge 12 6 47, .edge 12 42 54, .edge 6 60 66, .edge 20 19 65, .edge 18 20 24, .edge 4 27 65, .edge 6 7 29, .edge 6 8 29, .edge 6 20 23, .edge 12 2 4, .edge 8 12 27, .edge 3 44 45, .edge 6 22 52, .edge 4 12 29, .edge 9 32 45, .singleton 6 13, .singleton 2 22, .singleton 8 29, .singleton 9 32, .singleton 12 39, .singleton 6 56, .singleton 6 59, .singleton 9 66])
        (.branch 45
          (.cover 1 [.tri 6 7 17 29, .tri 8 0 2 4, .tri 8 5 12 27, .tri 8 6 15 47, .tri 8 26 42 54, .tri 8 38 49 60, .tri 6 8 13 68, .c5 12 2 4 50 20 24, .edge 12 60 66, .edge 6 20 59, .edge 6 38 51, .edge 3 20 50, .edge 6 43 57, .edge 20 19 65, .edge 18 3 17, .edge 12 6 18, .edge 4 27 65, .edge 12 12 29, .edge 6 18 62, .edge 6 29 47, .edge 3 20 23, .edge 6 24 38, .edge 6 54 56, .edge 6 22 52, .edge 6 42 54, .singleton 6 18, .singleton 2 22, .singleton 3 23, .singleton 8 27, .singleton 6 42, .singleton 6 47, .singleton 3 66])
          (.branch 20
            (.cover 1 [.tri 6 7 17 29, .tri 8 0 2 4, .tri 8 5 12 27, .tri 8 6 15 47, .tri 8 26 42 54, .tri 8 38 49 60, .tri 6 33 54 56, .tri 6 48 60 66, .tri 6 8 13 68, .tri 6 43 57 64, .edge 12 2 4, .edge 6 38 51, .edge 6 33 54, .edge 6 60 66, .edge 20 19 65, .edge 18 3 17, .edge 12 6 18, .edge 12 12 32, .edge 4 27 65, .edge 12 32 47, .edge 6 18 62, .edge 6 22 52, .singleton 6 18, .singleton 2 22, .singleton 8 27, .singleton 18 29, .singleton 3 33, .singleton 6 38, .singleton 18 39, .singleton 12 42, .singleton 3 66])
            (.branch 29
              (.branch 65
                (.cover 1 [.tri 8 0 2 4, .tri 8 26 42 54, .tri 8 38 49 60, .tri 6 38 44 51, .tri 6 48 60 66, .edge 6 32 57, .edge 12 4 50, .edge 12 33 54, .edge 6 2 59, .edge 6 38 44, .edge 6 60 66, .edge 6 22 52, .edge 6 13 68, .edge 20 6 18, .edge 6 2 24, .edge 12 3 42, .edge 4 18 62, .singleton 6 3, .singleton 8 5, .singleton 8 15, .singleton 2 22, .singleton 6 23, .singleton 12 24, .singleton 18 32, .singleton 3 33, .singleton 18 39, .singleton 3 44, .singleton 3 50, .singleton 2 62, .singleton 6 64, .singleton 3 66])
                (.cover 1 [.tri 8 0 2 4, .tri 8 26 42 54, .tri 8 38 49 60, .tri 6 33 54 56, .tri 6 38 44 51, .tri 6 48 60 66, .tri 6 5 43 57, .edge 8 19 22, .edge 12 4 50, .edge 2 5 27, .edge 6 2 59, .edge 6 33 54, .edge 6 38 44, .edge 6 60 66, .edge 6 13 68, .edge 6 23 52, .edge 20 6 18, .edge 6 2 24, .edge 12 3 42, .edge 4 18 62, .singleton 6 3, .singleton 8 15, .singleton 12 19, .singleton 12 24, .singleton 18 27, .singleton 24 32, .singleton 3 33, .singleton 18 39, .singleton 3 44, .singleton 3 50, .singleton 2 62, .singleton 6 64, .singleton 3 66]))
              (.cover 1 [.tri 8 0 2 4, .tri 8 5 12 27, .tri 8 6 15 47, .tri 8 26 42 54, .tri 8 38 49 60, .tri 6 4 7 50, .tri 6 33 54 56, .tri 6 38 44 51, .tri 6 48 60 66, .tri 6 8 13 68, .tri 6 43 57 64, .edge 18 3 17, .edge 6 2 59, .edge 6 4 50, .edge 6 33 54, .edge 6 38 44, .edge 6 60 66, .edge 6 23 52, .edge 20 19 65, .edge 12 6 18, .edge 12 12 32, .edge 4 27 65, .edge 12 32 47, .edge 6 2 24, .edge 6 18 62, .singleton 6 17, .singleton 6 18, .singleton 8 22, .singleton 12 24, .singleton 8 27, .singleton 3 33, .singleton 18 39, .singleton 12 42, .singleton 3 44, .singleton 3 50, .singleton 3 66]))))))

def g69DualSub_48 : IndepBoundTree :=
  .branch 36
    (.branch 61
      (.branch 14
        (.cover 1 [.tri 8 0 2 4, .tri 8 5 12 27, .tri 8 26 42 54, .tri 8 38 49 60, .tri 6 2 16 59, .edge 8 22 34, .edge 12 12 27, .edge 12 42 54, .edge 6 4 7, .edge 6 38 51, .edge 6 2 16, .edge 6 23 40, .edge 6 3 4, .edge 6 24 38, .edge 6 32 48, .edge 6 43 57, .singleton 12 3, .singleton 8 15, .singleton 3 16, .singleton 12 24, .singleton 18 32, .singleton 12 34, .singleton 12 60, .singleton 6 62, .singleton 6 68])
        (.cover 1 [.tri 8 0 2 4, .tri 8 5 12 27, .tri 8 26 42 54, .tri 8 38 49 60, .tri 6 2 16 59, .tri 6 43 57 64, .edge 8 22 34, .edge 6 4 7, .edge 6 38 51, .edge 6 42 62, .edge 6 2 16, .edge 6 23 40, .edge 12 12 32, .edge 12 27 65, .edge 6 3 4, .edge 6 3 42, .edge 6 24 38, .edge 6 32 48, .edge 12 39 54, .edge 6 39 60, .edge 6 56 65, .singleton 6 3, .singleton 8 15, .singleton 3 16, .singleton 12 24, .singleton 6 32, .singleton 12 34, .singleton 6 60, .singleton 6 65, .singleton 6 68]))
      (.cover 1 [.tri 18 14 39 45, .tri 6 14 56 65, .tri 6 32 45 48, .tri 8 0 2 4, .tri 8 5 12 27, .tri 8 26 42 54, .tri 8 38 49 60, .tri 6 2 16 59, .tri 6 4 7 50, .tri 6 43 57 64, .edge 12 12 32, .edge 12 27 65, .edge 8 6 15, .edge 8 22 34, .edge 12 38 60, .edge 12 42 54, .edge 6 2 16, .edge 6 4 50, .edge 6 8 68, .edge 6 23 40, .singleton 18 3, .singleton 12 6, .singleton 3 16, .singleton 18 24, .singleton 6 32, .singleton 12 34, .singleton 3 50, .singleton 6 51, .singleton 6 62, .singleton 6 65]))
    (.branch 61
      (.cover 1 [.tri 6 14 56 65, .tri 8 0 2 4, .tri 8 5 12 27, .tri 8 26 42 54, .tri 8 38 49 60, .tri 6 2 16 59, .tri 6 30 42 62, .tri 6 48 60 66, .tri 6 43 57 64, .c5 6 2 4 3 17 16, .c5 6 14 30 42 54 39, .c5 6 24 35 66 60 38, .edge 8 22 34, .edge 6 39 54, .edge 20 32 47, .edge 4 12 32, .edge 12 3 17, .edge 12 14 65, .edge 12 24 35, .edge 6 27 65, .edge 6 7 17, .edge 6 12 27, .edge 6 23 35, .edge 6 13 15, .edge 6 38 51, .singleton 6 4, .singleton 2 12, .singleton 2 15, .singleton 3 16, .singleton 3 30, .singleton 12 34, .singleton 6 39, .singleton 6 40, .singleton 3 66, .singleton 6 68])
      (.branch 14
        (.cover 1 [.tri 6 7 17 29, .tri 8 0 2 4, .tri 8 5 12 27, .tri 8 6 15 47, .tri 8 26 42 54, .tri 8 38 49 60, .tri 6 2 16 59, .tri 6 8 13 68, .c5 6 2 4 3 17 16, .edge 12 12 27, .edge 12 42 54, .edge 6 4 50, .edge 20 18 34, .edge 18 24 35, .edge 4 6 18, .edge 6 23 35, .edge 6 32 48, .edge 6 32 57, .edge 8 6 47, .edge 12 38 60, .edge 3 16 17, .edge 6 22 40, .edge 4 32 47, .edge 9 17 29, .singleton 12 3, .singleton 2 22, .singleton 9 29, .singleton 8 32, .singleton 6 43, .singleton 9 50, .singleton 6 51, .singleton 6 62])
        (.cover 1 [.tri 6 7 17 29, .tri 6 32 45 48, .tri 8 0 2 4, .tri 8 5 12 27, .tri 8 6 15 47, .tri 8 26 42 54, .tri 8 38 49 60, .tri 6 2 16 59, .tri 6 30 42 62, .tri 6 8 13 68, .tri 6 43 57 64, .c5 6 2 4 3 17 16, .c5 12 24 35 66 60 38, .edge 6 4 50, .edge 6 24 35, .edge 6 35 51, .edge 20 18 34, .edge 4 6 18, .edge 12 27 65, .edge 18 32 45, .edge 12 39 54, .edge 6 56 65, .edge 8 6 47, .edge 9 17 30, .edge 3 16 17, .edge 6 22 40, .edge 12 12 29, .edge 4 29 47, .edge 6 3 42, .singleton 6 3, .singleton 2 22, .singleton 6 23, .singleton 2 29, .singleton 6 39, .singleton 9 50, .singleton 6 65, .singleton 3 66])))

def g69DualSub_49 : IndepBoundTree :=
  .branch 61
    (.cover 1 [.tri 6 11 20 59, .tri 8 0 2 4, .tri 8 19 22 34, .tri 8 26 42 54, .tri 8 38 49 60, .tri 6 33 54 56, .tri 6 23 40 52, .edge 8 5 12, .edge 6 4 7, .edge 6 42 62, .edge 6 48 60, .edge 6 33 54, .edge 6 43 64, .edge 18 11 20, .edge 12 34 46, .edge 12 2 24, .edge 6 3 4, .edge 6 3 42, .edge 6 39 60, .edge 6 46 51, .edge 6 24 38, .singleton 6 3, .singleton 12 12, .singleton 8 15, .singleton 12 19, .singleton 3 33, .singleton 6 38, .singleton 12 39, .singleton 6 46, .singleton 6 68])
    (.cover 1 [.tri 6 11 20 59, .tri 8 0 2 4, .tri 8 19 22 34, .tri 8 26 42 54, .tri 8 38 49 60, .tri 6 4 7 50, .tri 6 33 54 56, .tri 6 38 44 51, .tri 6 23 40 52, .c5 6 2 4 50 20 24, .c5 6 3 10 33 54 42, .c5 6 38 44 45 39 60, .edge 8 5 12, .edge 6 2 24, .edge 20 6 46, .edge 4 34 46, .edge 12 3 10, .edge 12 11 19, .edge 6 11 20, .edge 12 39 45, .edge 6 10 62, .edge 6 20 24, .edge 6 45 48, .edge 6 8 15, .edge 6 43 64, .singleton 12 12, .singleton 2 15, .singleton 3 33, .singleton 8 34, .singleton 6 42, .singleton 3 44, .singleton 3 50, .singleton 6 60, .singleton 6 68])

def g69DualSub_50 : IndepBoundTree :=
  .branch 61
    (.branch 11
      (.cover 1 [.tri 6 14 56 65, .tri 8 0 2 4, .tri 8 26 42 54, .tri 8 38 49 60, .tri 6 5 43 57, .edge 18 14 65, .edge 12 2 16, .edge 12 33 54, .edge 2 5 12, .edge 6 4 7, .edge 6 42 62, .edge 6 23 52, .edge 18 12 32, .edge 20 34 46, .edge 6 3 4, .edge 6 3 42, .edge 12 24 38, .edge 6 32 48, .edge 4 46 51, .edge 12 39 60, .singleton 6 3, .singleton 8 15, .singleton 3 16, .singleton 8 22, .singleton 6 24, .singleton 3 33, .singleton 6 39, .singleton 2 51, .singleton 6 64, .singleton 6 68])
      (.cover 1 [.tri 6 14 56 65, .tri 8 0 2 4, .tri 8 5 12 27, .tri 8 19 22 34, .tri 8 26 42 54, .tri 8 38 49 60, .tri 6 2 16 59, .tri 6 23 40 52, .tri 6 43 57 64, .edge 18 20 24, .edge 12 33 54, .edge 6 4 7, .edge 6 42 62, .edge 6 2 16, .edge 12 12 32, .edge 18 14 39, .edge 12 34 46, .edge 6 3 4, .edge 6 3 42, .edge 12 19 65, .edge 6 27 65, .edge 6 32 48, .edge 6 46 51, .edge 12 38 60, .singleton 6 3, .singleton 8 15, .singleton 3 16, .singleton 6 20, .singleton 6 27, .singleton 6 32, .singleton 3 33, .singleton 6 46, .singleton 6 68]))
    (.branch 45
      (.cover 1 [.tri 6 11 20 59, .tri 8 0 2 4, .tri 8 5 12 27, .tri 8 19 22 34, .tri 8 26 42 54, .tri 8 38 49 60, .tri 6 4 7 50, .tri 6 23 40 52, .c5 6 2 4 50 20 24, .edge 12 12 27, .edge 12 38 60, .edge 6 2 16, .edge 20 6 46, .edge 18 3 10, .edge 4 34 46, .edge 6 10 62, .edge 6 43 65, .edge 6 56 65, .edge 8 19 34, .edge 12 42 54, .edge 3 20 50, .edge 6 8 15, .edge 4 19 65, .edge 9 11 20, .singleton 9 11, .singleton 2 15, .singleton 9 16, .singleton 12 24, .singleton 6 51, .singleton 6 57, .singleton 8 65, .singleton 6 68])
      (.branch 20
        (.cover 1 [.tri 6 14 56 65, .tri 8 0 2 4, .tri 8 5 12 27, .tri 8 19 22 34, .tri 8 26 42 54, .tri 8 38 49 60, .tri 6 43 57 64, .c5 12 3 10 33 54 42, .edge 12 2 16, .edge 6 4 7, .edge 6 10 62, .edge 3 10 33, .edge 6 40 52, .edge 20 6 46, .edge 12 12 32, .edge 18 14 39, .edge 4 34 46, .edge 12 19 65, .edge 6 27 65, .edge 6 32 48, .edge 6 3 4, .edge 3 10 68, .edge 6 38 51, .edge 6 8 15, .edge 6 38 60, .singleton 2 15, .singleton 3 16, .singleton 6 27, .singleton 6 32, .singleton 8 34, .singleton 6 60, .singleton 3 68])
        (.branch 10
          (.cover 1 [.tri 6 14 56 65, .tri 8 0 2 4, .tri 8 5 12 27, .tri 8 19 22 34, .tri 8 26 42 54, .tri 8 38 49 60, .tri 6 2 16 59, .tri 6 38 44 51, .tri 6 23 40 52, .tri 6 43 57 64, .edge 12 42 54, .edge 6 4 7, .edge 6 2 16, .edge 6 38 44, .edge 20 6 46, .edge 12 11 19, .edge 12 11 27, .edge 12 12 32, .edge 18 14 39, .edge 4 34 46, .edge 6 32 48, .edge 6 8 15, .singleton 6 4, .singleton 2 15, .singleton 3 16, .singleton 18 24, .singleton 6 32, .singleton 8 34, .singleton 3 44, .singleton 12 60, .singleton 18 65])
          (.branch 65
            (.branch 46
              (.cover 1 [.tri 8 0 2 4, .tri 8 26 42 54, .tri 8 38 49 60, .tri 6 2 16 59, .tri 6 4 7 50, .edge 6 11 40, .edge 12 33 54, .edge 12 38 44, .edge 6 42 62, .edge 6 2 16, .edge 6 4 50, .edge 6 8 15, .edge 6 57 64, .edge 20 12 32, .edge 6 3 42, .edge 4 32 48, .edge 12 39 60, .singleton 12 3, .singleton 8 5, .singleton 18 11, .singleton 2 15, .singleton 3 16, .singleton 8 22, .singleton 6 23, .singleton 18 24, .singleton 3 33, .singleton 6 39, .singleton 3 44, .singleton 2 48, .singleton 3 50, .singleton 6 68])
              (.cover 1 [.tri 8 0 2 4, .tri 8 26 42 54, .tri 8 38 49 60, .tri 6 2 16 59, .tri 6 4 7 50, .tri 6 38 44 51, .tri 6 22 40 52, .edge 8 6 15, .edge 12 33 54, .edge 2 22 34, .edge 6 42 62, .edge 6 2 16, .edge 6 4 50, .edge 6 38 44, .edge 6 8 68, .edge 6 57 64, .edge 20 12 32, .edge 6 3 42, .edge 4 32 48, .edge 12 39 60, .singleton 12 3, .singleton 8 5, .singleton 12 6, .singleton 24 11, .singleton 3 16, .singleton 6 23, .singleton 18 24, .singleton 3 33, .singleton 18 34, .singleton 6 39, .singleton 3 44, .singleton 2 48, .singleton 3 50]))
            (.cover 1 [.tri 8 0 2 4, .tri 8 5 12 27, .tri 8 19 22 34, .tri 8 26 42 54, .tri 8 38 49 60, .tri 6 2 16 59, .tri 6 4 7 50, .tri 6 33 54 56, .tri 6 38 44 51, .tri 6 23 40 52, .tri 6 43 57 64, .edge 18 14 39, .edge 6 42 62, .edge 6 2 16, .edge 6 4 50, .edge 6 33 54, .edge 6 38 44, .edge 6 8 68, .edge 20 6 46, .edge 12 11 19, .edge 12 11 27, .edge 12 12 32, .edge 4 34 46, .edge 6 3 42, .edge 6 32 48, .singleton 12 3, .singleton 6 14, .singleton 8 15, .singleton 3 16, .singleton 18 24, .singleton 6 32, .singleton 3 33, .singleton 8 34, .singleton 3 44, .singleton 3 50, .singleton 12 60])))))

def g69DualSub_51 : IndepBoundTree :=
  .branch 61
    (.cover 1 [.tri 18 20 24 35, .tri 6 11 20 59, .tri 6 35 46 51, .tri 8 0 2 4, .tri 8 19 22 34, .tri 8 26 42 54, .tri 8 38 49 60, .tri 6 30 42 62, .tri 6 33 54 56, .tri 6 23 40 52, .edge 12 11 19, .edge 12 34 46, .edge 8 5 12, .edge 8 15 47, .edge 12 2 4, .edge 12 38 60, .edge 6 30 42, .edge 6 33 54, .edge 6 13 68, .edge 6 43 64, .singleton 18 3, .singleton 6 7, .singleton 6 11, .singleton 12 12, .singleton 3 30, .singleton 3 33, .singleton 18 39, .singleton 6 46, .singleton 12 47, .singleton 6 48])
    (.branch 20
      (.cover 1 [.tri 6 10 18 62, .tri 8 0 2 4, .tri 8 6 15 47, .tri 8 19 22 34, .tri 8 26 42 54, .tri 8 38 49 60, .tri 6 33 54 56, .tri 6 8 13 68, .c5 6 3 10 33 54 42, .edge 12 2 4, .edge 12 19 34, .edge 6 30 42, .edge 20 12 29, .edge 18 39 45, .edge 4 29 47, .edge 6 45 48, .edge 6 46 51, .edge 6 46 52, .edge 8 6 47, .edge 12 38 60, .edge 3 10 33, .edge 6 5 43, .edge 4 6 46, .edge 9 10 18, .singleton 12 3, .singleton 2 5, .singleton 6 7, .singleton 9 18, .singleton 9 30, .singleton 6 40, .singleton 8 46, .singleton 6 64])
      (.branch 10
        (.cover 1 [.tri 6 35 46 51, .tri 8 0 2 4, .tri 8 6 15 47, .tri 8 19 22 34, .tri 8 26 42 54, .tri 8 38 49 60, .tri 6 23 40 52, .c5 12 38 44 45 39 60, .edge 12 30 42, .edge 6 45 48, .edge 6 54 56, .edge 3 44 45, .edge 6 8 13, .edge 20 12 29, .edge 12 11 19, .edge 18 24 35, .edge 4 29 47, .edge 12 6 46, .edge 6 11 59, .edge 6 34 46, .edge 6 4 7, .edge 3 39 45, .edge 3 39 54, .edge 6 5 43, .edge 6 2 4, .singleton 6 2, .singleton 2 5, .singleton 6 11, .singleton 3 30, .singleton 6 34, .singleton 8 47, .singleton 3 54, .singleton 6 64])
        (.branch 45
          (.cover 1 [.tri 6 35 46 51, .tri 8 0 2 4, .tri 8 6 15 47, .tri 8 19 22 34, .tri 8 26 42 54, .tri 8 38 49 60, .tri 6 4 7 50, .tri 6 30 42 62, .tri 6 8 13 68, .tri 6 23 40 52, .edge 12 38 60, .edge 6 54 56, .edge 6 4 50, .edge 6 30 42, .edge 20 12 29, .edge 12 6 18, .edge 12 11 19, .edge 12 18 34, .edge 18 24 35, .edge 4 29 47, .edge 6 11 59, .edge 6 5 43, .singleton 12 2, .singleton 18 3, .singleton 2 5, .singleton 6 11, .singleton 3 30, .singleton 18 46, .singleton 8 47, .singleton 3 50, .singleton 6 54])
          (.branch 46
            (.branch 29
              (.cover 1 [.tri 8 0 2 4, .tri 8 26 42 54, .tri 8 38 49 60, .tri 6 30 42 62, .tri 6 33 54 56, .edge 6 13 18, .edge 12 4 50, .edge 12 38 44, .edge 6 48 60, .edge 6 30 42, .edge 6 33 54, .edge 6 5 43, .edge 6 23 40, .edge 20 11 19, .edge 12 2 24, .edge 4 11 59, .edge 6 39 60, .singleton 18 3, .singleton 2 5, .singleton 8 15, .singleton 18 18, .singleton 8 22, .singleton 6 24, .singleton 3 30, .singleton 3 33, .singleton 12 39, .singleton 3 44, .singleton 3 50, .singleton 2 59, .singleton 6 64, .singleton 6 68])
              (.cover 1 [.tri 8 0 2 4, .tri 8 26 42 54, .tri 8 38 49 60, .tri 6 4 7 50, .tri 6 30 42 62, .tri 6 33 54 56, .tri 6 8 13 15, .edge 8 5 12, .edge 12 38 44, .edge 2 15 47, .edge 6 48 60, .edge 6 4 50, .edge 6 30 42, .edge 6 33 54, .edge 6 23 40, .edge 6 43 64, .edge 20 11 19, .edge 12 2 24, .edge 4 11 59, .edge 6 39 60, .singleton 18 3, .singleton 12 12, .singleton 24 18, .singleton 8 22, .singleton 6 24, .singleton 3 30, .singleton 3 33, .singleton 12 39, .singleton 3 44, .singleton 18 47, .singleton 3 50, .singleton 2 59, .singleton 6 68]))
            (.cover 1 [.tri 8 0 2 4, .tri 8 6 15 47, .tri 8 19 22 34, .tri 8 26 42 54, .tri 8 38 49 60, .tri 6 4 7 50, .tri 6 30 42 62, .tri 6 33 54 56, .tri 6 38 44 51, .tri 6 8 13 68, .tri 6 23 40 52, .edge 18 24 35, .edge 6 48 60, .edge 6 4 50, .edge 6 30 42, .edge 6 33 54, .edge 6 38 44, .edge 6 43 64, .edge 20 12 29, .edge 12 6 18, .edge 12 11 19, .edge 12 18 34, .edge 4 29 47, .edge 6 11 59, .edge 6 39 60, .singleton 12 2, .singleton 18 3, .singleton 8 5, .singleton 6 11, .singleton 3 30, .singleton 3 33, .singleton 6 35, .singleton 12 39, .singleton 3 44, .singleton 8 47, .singleton 3 50])))))

def g69DualSub_52 : IndepBoundTree :=
  .branch 35
    (.cover 1 [.tri 6 14 56 65, .tri 8 0 2 4, .tri 8 5 12 27, .tri 8 19 22 34, .tri 8 26 42 54, .tri 8 38 49 60, .tri 6 30 42 62, .tri 6 43 57 64, .c5 6 14 30 42 54 39, .edge 12 19 34, .edge 12 38 60, .edge 6 33 54, .edge 20 32 47, .edge 18 3 17, .edge 4 12 32, .edge 6 7 17, .edge 6 11 40, .edge 6 11 59, .edge 12 2 4, .edge 8 12 27, .edge 3 14 30, .edge 6 13 15, .edge 4 11 27, .edge 9 14 65, .singleton 8 11, .singleton 2 15, .singleton 9 33, .singleton 12 39, .singleton 6 48, .singleton 6 52, .singleton 9 65, .singleton 6 68])
    (.cover 1 [.tri 6 11 20 59, .tri 6 14 56 65, .tri 8 0 2 4, .tri 8 5 12 27, .tri 8 19 22 34, .tri 8 26 42 54, .tri 8 38 49 60, .tri 6 30 42 62, .tri 6 48 60 66, .tri 6 23 40 52, .tri 6 43 57 64, .c5 12 2 4 3 17 16, .c5 6 14 30 42 54 39, .edge 6 33 54, .edge 6 3 17, .edge 6 7 17, .edge 20 32 47, .edge 18 11 20, .edge 4 12 32, .edge 12 34 46, .edge 12 24 38, .edge 6 46 51, .edge 8 12 27, .edge 9 14 66, .edge 3 14 30, .edge 6 13 15, .edge 12 19 65, .edge 4 27 65, .edge 6 39 60, .singleton 2 15, .singleton 3 16, .singleton 6 24, .singleton 9 33, .singleton 6 39, .singleton 6 46, .singleton 2 65, .singleton 6 68])

def g69DualSub_53 : IndepBoundTree :=
  .branch 14
    (.cover 1 [.tri 18 20 24 35, .tri 6 11 20 59, .tri 6 35 46 51, .tri 8 0 2 4, .tri 8 5 12 27, .tri 8 6 15 47, .tri 8 19 22 34, .tri 8 26 42 54, .tri 8 38 49 60, .tri 6 23 40 52, .edge 12 2 16, .edge 12 38 44, .edge 12 42 54, .edge 12 6 46, .edge 6 7 29, .edge 12 11 19, .edge 6 11 27, .edge 6 32 48, .edge 6 34 46, .edge 6 12 27, .edge 6 4 43, .edge 6 13 60, .edge 6 12 29, .edge 12 29 47, .edge 6 32 57, .singleton 6 4, .singleton 6 8, .singleton 3 16, .singleton 12 32, .singleton 6 34, .singleton 3 44, .singleton 6 60])
    (.cover 1 [.tri 18 20 24 35, .tri 6 11 20 59, .tri 6 32 45 48, .tri 6 35 46 51, .tri 8 0 2 4, .tri 8 5 12 27, .tri 8 6 15 47, .tri 8 19 22 34, .tri 8 26 42 54, .tri 8 38 49 60, .tri 6 43 57 64, .tri 6 23 40 52, .c5 12 38 44 45 39 60, .edge 12 2 16, .edge 12 30 42, .edge 6 8 13, .edge 3 44 45, .edge 12 6 46, .edge 6 7 29, .edge 12 11 19, .edge 6 11 27, .edge 6 34 46, .edge 6 56 65, .edge 6 39 54, .edge 12 12 29, .edge 6 27 65, .edge 6 29 47, .edge 6 32 47, .edge 3 32 45, .singleton 12 4, .singleton 3 16, .singleton 3 30, .singleton 9 32, .singleton 6 34, .singleton 6 54, .singleton 12 65, .singleton 15 66])

def g69DualSub_54 : IndepBoundTree :=
  .cover 1 [.tri 18 20 24 35, .tri 6 7 17 29, .tri 6 11 20 59, .tri 6 35 46 51, .tri 8 0 2 4, .tri 8 5 12 27, .tri 8 6 15 47, .tri 8 19 22 34, .tri 8 26 42 54, .tri 8 38 49 60, .tri 6 8 13 68, .tri 6 23 40 52, .c5 12 2 4 3 17 16, .edge 12 33 54, .edge 12 38 44, .edge 6 43 57, .edge 3 16 17, .edge 12 6 46, .edge 12 11 19, .edge 6 11 27, .edge 6 18 62, .edge 6 32 48, .edge 6 34 46, .edge 6 12 27, .edge 6 3 42, .edge 6 12 32, .edge 6 18 34, .edge 12 32 47, .edge 3 17 29, .singleton 12 18, .singleton 15 29, .singleton 3 33, .singleton 6 42, .singleton 3 44, .singleton 15 50, .singleton 12 60]

def g69DualSub_55 : IndepBoundTree :=
  .cover 1 [.tri 6 7 17 29, .tri 6 32 45 48, .tri 8 0 2 4, .tri 8 5 12 27, .tri 8 6 15 47, .tri 8 19 22 34, .tri 8 26 42 54, .tri 8 38 49 60, .tri 6 30 42 62, .tri 6 33 54 56, .tri 6 8 13 68, .tri 6 43 57 64, .c5 12 2 4 3 17 16, .edge 12 60 66, .edge 3 16 17, .edge 12 6 18, .edge 12 18 34, .edge 12 19 65, .edge 12 27 65, .edge 6 46 51, .edge 9 33 45, .edge 3 17 30, .edge 6 30 42, .edge 6 40 52, .edge 9 32 45, .edge 12 12 29, .edge 6 29 47, .edge 6 32 47, .edge 6 39 54, .singleton 6 3, .singleton 3 32, .singleton 12 38, .singleton 12 39, .singleton 18 46, .singleton 3 66]

def g69DualSub_56 : IndepBoundTree :=
  .cover 1 [.tri 6 32 45 48, .tri 6 35 46 51, .tri 8 0 2 4, .tri 8 5 12 27, .tri 8 6 15 47, .tri 8 19 22 34, .tri 8 26 42 54, .tri 8 38 49 60, .tri 6 33 54 56, .tri 6 23 40 52, .tri 6 43 57 64, .c5 12 24 35 66 60 38, .edge 15 44 45, .edge 12 4 50, .edge 6 8 13, .edge 3 35 66, .edge 12 19 65, .edge 12 27 65, .edge 3 39 45, .edge 6 11 59, .edge 12 12 32, .edge 6 18 62, .edge 6 32 47, .edge 6 6 47, .edge 6 39 54, .edge 6 2 24, .edge 6 6 18, .edge 12 18 34, .edge 3 35 46, .singleton 6 2, .singleton 18 11, .singleton 9 33, .singleton 9 39, .singleton 12 42, .singleton 15 46, .singleton 3 50]

def g69DualSub_57 : IndepBoundTree :=
  .cover 1 [.tri 6 32 45 48, .tri 8 0 2 4, .tri 8 5 12 27, .tri 8 6 15 47, .tri 8 19 22 34, .tri 8 26 42 54, .tri 8 38 49 60, .tri 6 4 7 50, .tri 6 30 42 62, .tri 6 33 54 56, .tri 6 8 13 68, .tri 6 43 57 64, .c5 12 38 44 45 39 60, .edge 6 4 50, .edge 6 30 42, .edge 3 44 45, .edge 12 6 18, .edge 12 12 29, .edge 12 18 34, .edge 12 19 65, .edge 12 27 65, .edge 12 29 47, .edge 6 11 59, .edge 3 33 45, .edge 6 33 54, .edge 6 40 52, .singleton 12 2, .singleton 18 3, .singleton 18 11, .singleton 3 30, .singleton 18 32, .singleton 6 39, .singleton 3 50]

def g69DualSub_58 : IndepBoundTree :=
  .cover 1 [.tri 8 0 2 4, .tri 8 5 12 27, .tri 8 6 15 47, .tri 8 19 22 34, .tri 8 26 42 54, .tri 8 38 49 60, .tri 6 2 16 59, .tri 6 4 7 50, .tri 6 30 42 62, .tri 6 8 13 68, .tri 6 23 40 52, .edge 12 60 66, .edge 6 2 16, .edge 6 4 50, .edge 6 30 42, .edge 12 6 18, .edge 12 11 19, .edge 12 11 27, .edge 12 12 29, .edge 12 18 34, .edge 12 29 47, .edge 12 24 38, .edge 6 46 51, .edge 6 56 65, .edge 6 43 57, .singleton 18 3, .singleton 3 16, .singleton 6 24, .singleton 3 30, .singleton 18 46, .singleton 3 50, .singleton 12 54, .singleton 18 65, .singleton 3 66]

def g69DualSub_59 : IndepBoundTree :=
  .branch 32
    (.branch 46
      (.branch 65
        (.branch 2
          (.branch 42
            (.cover 1 [.tri 8 38 49 60, .edge 12 39 60, .edge 12 38 44, .singleton 8 5, .singleton 8 15, .singleton 8 22, .singleton 6 23, .singleton 15 33, .singleton 6 39, .singleton 3 44, .singleton 15 50, .singleton 6 64, .singleton 15 66, .singleton 6 68])
            (.cover 1 [.tri 8 38 49 60, .edge 15 33 54, .edge 12 38 44, .edge 12 60 66, .edge 8 22 26, .edge 5 39 54, .singleton 18 3, .singleton 8 5, .singleton 8 15, .singleton 6 23, .singleton 15 30, .singleton 13 39, .singleton 3 44, .singleton 15 50, .singleton 6 64, .singleton 3 66, .singleton 6 68]))
          (.branch 38
            (.cover 1 [.tri 8 26 42 54, .edge 15 4 50, .edge 12 39 54, .edge 12 30 42, .edge 8 0 5, .edge 5 3 4, .singleton 13 3, .singleton 8 15, .singleton 15 16, .singleton 8 22, .singleton 6 23, .singleton 3 30, .singleton 15 33, .singleton 6 39, .singleton 6 64, .singleton 15 66, .singleton 6 68])
            (.branch 42
              (.cover 1 [.edge 18 39 60, .edge 15 4 50, .edge 2 60 66, .edge 8 0 5, .edge 8 15 49, .singleton 5 4, .singleton 15 16, .singleton 8 22, .singleton 6 23, .singleton 18 24, .singleton 15 33, .singleton 15 44, .singleton 6 64, .singleton 13 66, .singleton 6 68])
              (.cover 1 [.edge 18 3 4, .edge 2 4 50, .edge 15 33 54, .edge 15 60 66, .edge 8 0 5, .edge 8 15 49, .edge 8 22 26, .edge 5 39 54, .edge 5 39 60, .singleton 15 16, .singleton 6 23, .singleton 18 24, .singleton 15 30, .singleton 8 39, .singleton 15 44, .singleton 13 50, .singleton 6 64, .singleton 6 68]))))
        (.cover 1 [.tri 8 0 2 4, .tri 8 26 42 54, .tri 8 38 49 60, .tri 6 33 54 56, .edge 12 2 16, .edge 12 4 50, .edge 12 30 42, .edge 12 38 44, .edge 12 60 66, .edge 6 33 54, .edge 6 5 43, .singleton 18 3, .singleton 2 5, .singleton 8 15, .singleton 3 16, .singleton 8 22, .singleton 6 23, .singleton 18 24, .singleton 3 30, .singleton 3 33, .singleton 18 39, .singleton 3 44, .singleton 3 50, .singleton 6 64, .singleton 3 66, .singleton 6 68]))
      (.cover 1 [.tri 8 0 2 4, .tri 8 26 42 54, .tri 8 38 49 60, .tri 6 33 54 56, .tri 6 38 44 51, .edge 6 43 65, .edge 12 2 16, .edge 12 4 50, .edge 12 30 42, .edge 12 60 66, .edge 6 33 54, .edge 6 38 44, .edge 6 22 52, .singleton 18 3, .singleton 8 5, .singleton 8 15, .singleton 3 16, .singleton 2 22, .singleton 6 23, .singleton 18 24, .singleton 3 30, .singleton 3 33, .singleton 18 39, .singleton 3 44, .singleton 3 50, .singleton 6 64, .singleton 18 65, .singleton 3 66, .singleton 6 68]))
    (.cover 1 [.tri 8 0 2 4, .tri 8 26 42 54, .tri 8 38 49 60, .tri 6 33 54 56, .tri 6 38 44 51, .tri 6 48 60 66, .tri 6 5 43 57, .edge 6 46 52, .edge 12 2 16, .edge 12 4 50, .edge 12 30 42, .edge 6 33 54, .edge 6 38 44, .edge 6 60 66, .singleton 18 3, .singleton 2 5, .singleton 8 15, .singleton 3 16, .singleton 8 22, .singleton 6 23, .singleton 18 24, .singleton 3 30, .singleton 3 33, .singleton 18 39, .singleton 3 44, .singleton 18 46, .singleton 3 50, .singleton 6 64, .singleton 24 65, .singleton 3 66, .singleton 6 68])

def g69DualSub_60 : IndepBoundTree :=
  .branch 32
    (.cover 1 [.tri 8 0 2 4, .tri 8 26 42 54, .tri 8 38 49 60, .tri 6 4 7 50, .tri 6 33 54 56, .tri 6 38 44 51, .edge 6 43 65, .edge 6 46 52, .edge 12 2 16, .edge 12 30 42, .edge 12 60 66, .edge 6 4 50, .edge 6 33 54, .edge 6 38 44, .edge 6 8 15, .singleton 18 3, .singleton 8 5, .singleton 2 15, .singleton 3 16, .singleton 8 22, .singleton 6 23, .singleton 18 24, .singleton 3 30, .singleton 3 33, .singleton 18 39, .singleton 3 44, .singleton 18 46, .singleton 3 50, .singleton 6 64, .singleton 18 65, .singleton 3 66, .singleton 6 68])
    (.branch 46
      (.branch 65
        (.cover 1 [.tri 8 0 2 4, .tri 8 26 42 54, .tri 8 38 49 60, .tri 6 4 7 50, .tri 6 48 60 66, .edge 8 5 12, .edge 8 15 47, .edge 12 2 16, .edge 12 30 42, .edge 12 33 54, .edge 12 38 44, .edge 6 4 50, .edge 6 60 66, .edge 6 8 68, .edge 6 57 64, .singleton 18 3, .singleton 12 12, .singleton 3 16, .singleton 8 22, .singleton 6 23, .singleton 18 24, .singleton 3 30, .singleton 3 33, .singleton 18 39, .singleton 3 44, .singleton 12 47, .singleton 3 50, .singleton 3 66])
        (.cover 1 [.tri 8 0 2 4, .tri 8 26 42 54, .tri 8 38 49 60, .tri 6 4 7 50, .tri 6 33 54 56, .tri 6 48 60 66, .tri 6 5 43 57, .edge 8 15 47, .edge 12 2 16, .edge 12 30 42, .edge 12 38 44, .edge 2 5 12, .edge 6 4 50, .edge 6 33 54, .edge 6 60 66, .edge 6 8 68, .singleton 18 3, .singleton 18 12, .singleton 3 16, .singleton 8 22, .singleton 6 23, .singleton 18 24, .singleton 3 30, .singleton 3 33, .singleton 18 39, .singleton 3 44, .singleton 12 47, .singleton 3 50, .singleton 6 64, .singleton 3 66]))
      (.cover 1 [.tri 8 0 2 4, .tri 8 26 42 54, .tri 8 38 49 60, .tri 6 4 7 50, .tri 6 33 54 56, .tri 6 38 44 51, .tri 6 48 60 66, .tri 6 5 43 57, .edge 8 15 47, .edge 12 2 16, .edge 12 30 42, .edge 2 5 12, .edge 6 4 50, .edge 6 33 54, .edge 6 38 44, .edge 6 60 66, .edge 6 22 52, .edge 6 8 68, .singleton 18 3, .singleton 18 12, .singleton 3 16, .singleton 2 22, .singleton 6 23, .singleton 18 24, .singleton 3 30, .singleton 3 33, .singleton 18 39, .singleton 3 44, .singleton 12 47, .singleton 3 50, .singleton 6 64, .singleton 24 65, .singleton 3 66]))

def g69DualSub_61 : IndepBoundTree :=
  .branch 29
    (.branch 46
      (.cover 1 [.tri 8 0 2 4, .tri 8 26 42 54, .tri 8 38 49 60, .tri 6 30 42 62, .tri 6 33 54 56, .tri 6 48 60 66, .tri 6 5 43 57, .edge 12 2 16, .edge 12 4 50, .edge 12 38 44, .edge 6 30 42, .edge 6 33 54, .edge 6 60 66, .edge 6 13 15, .singleton 18 3, .singleton 2 5, .singleton 2 15, .singleton 3 16, .singleton 8 22, .singleton 6 23, .singleton 18 24, .singleton 3 30, .singleton 24 32, .singleton 3 33, .singleton 18 39, .singleton 3 44, .singleton 3 50, .singleton 6 64, .singleton 24 65, .singleton 3 66, .singleton 6 68])
      (.cover 1 [.tri 8 0 2 4, .tri 8 26 42 54, .tri 8 38 49 60, .tri 6 30 42 62, .tri 6 33 54 56, .tri 6 38 44 51, .tri 6 48 60 66, .tri 6 5 43 57, .edge 8 6 15, .edge 8 22 34, .edge 12 2 16, .edge 12 4 50, .edge 6 30 42, .edge 6 33 54, .edge 6 38 44, .edge 6 60 66, .edge 6 13 68, .edge 6 23 52, .singleton 18 3, .singleton 2 5, .singleton 12 6, .singleton 3 16, .singleton 18 24, .singleton 3 30, .singleton 24 32, .singleton 3 33, .singleton 12 34, .singleton 18 39, .singleton 3 44, .singleton 3 50, .singleton 6 64, .singleton 24 65, .singleton 3 66]))
    (.cover 1 [.tri 8 0 2 4, .tri 8 6 15 47, .tri 8 26 42 54, .tri 8 38 49 60, .tri 6 4 7 50, .tri 6 30 42 62, .tri 6 33 54 56, .tri 6 38 44 51, .tri 6 48 60 66, .tri 6 5 43 57, .tri 6 8 13 68, .edge 12 2 16, .edge 2 5 12, .edge 6 4 50, .edge 6 30 42, .edge 6 33 54, .edge 6 38 44, .edge 6 60 66, .edge 6 23 52, .edge 18 12 32, .edge 20 34 46, .edge 4 6 46, .edge 6 32 47, .edge 6 6 47, .singleton 18 3, .singleton 2 6, .singleton 3 16, .singleton 8 22, .singleton 18 24, .singleton 3 30, .singleton 3 33, .singleton 18 39, .singleton 3 44, .singleton 3 50, .singleton 6 64, .singleton 24 65, .singleton 3 66])

def g69DualSub_62 : IndepBoundTree :=
  .cover 1 [.tri 8 0 2 4, .tri 8 5 12 27, .tri 8 6 15 47, .tri 8 19 22 34, .tri 8 26 42 54, .tri 8 38 49 60, .tri 6 2 16 59, .tri 6 4 7 50, .tri 6 30 42 62, .tri 6 33 54 56, .tri 6 38 44 51, .tri 6 48 60 66, .tri 6 8 13 68, .tri 6 23 40 52, .tri 6 43 57 64, .edge 6 2 16, .edge 6 4 50, .edge 6 30 42, .edge 6 33 54, .edge 6 38 44, .edge 6 60 66, .edge 12 6 18, .edge 12 12 29, .edge 12 18 34, .edge 12 19 65, .edge 12 27 65, .edge 12 29 47, .singleton 18 3, .singleton 3 16, .singleton 18 24, .singleton 3 30, .singleton 24 32, .singleton 3 33, .singleton 18 39, .singleton 3 44, .singleton 24 46, .singleton 3 50, .singleton 3 66]

def g69DualTree : IndepBoundTree :=
  .branch 25
    (.branch 28
      (g69DualSub_0)
      (.branch 31
        (g69DualSub_1)
        (.branch 55
          (.branch 61
            (g69DualSub_2)
            (.branch 20
              (g69DualSub_3)
              (.branch 10
                (g69DualSub_4)
                (g69DualSub_5))))
          (.branch 61
            (g69DualSub_6)
            (.branch 17
              (g69DualSub_7)
              (.branch 20
                (g69DualSub_8)
                (.branch 45
                  (g69DualSub_9)
                  (.branch 35
                    (g69DualSub_10)
                    (.branch 10
                      (g69DualSub_11)
                      (g69DualSub_12))))))))))
    (.branch 41
      (.branch 21
        (g69DualSub_13)
        (.branch 31
          (.branch 36
            (g69DualSub_14)
            (.branch 14
              (g69DualSub_15)
              (g69DualSub_16)))
          (.branch 36
            (.branch 55
              (g69DualSub_17)
              (.branch 45
                (g69DualSub_18)
                (.branch 10
                  (g69DualSub_19)
                  (g69DualSub_20))))
            (.branch 55
              (g69DualSub_21)
              (.branch 10
                (g69DualSub_22)
                (.branch 14
                  (g69DualSub_23)
                  (.branch 35
                    (g69DualSub_24)
                    (.branch 45
                      (g69DualSub_25)
                      (g69DualSub_26)))))))))
      (.branch 53
        (.branch 21
          (.branch 28
            (g69DualSub_27)
            (.branch 61
              (g69DualSub_28)
              (.branch 17
                (g69DualSub_29)
                (g69DualSub_30))))
          (.branch 28
            (.branch 36
              (g69DualSub_31)
              (.branch 10
                (g69DualSub_32)
                (.branch 20
                  (g69DualSub_33)
                  (g69DualSub_34))))
            (.branch 36
              (g69DualSub_35)
              (.branch 61
                (g69DualSub_36)
                (.branch 10
                  (g69DualSub_37)
                  (.branch 14
                    (g69DualSub_38)
                    (.branch 20
                      (g69DualSub_39)
                      (.branch 17
                        (g69DualSub_40)
                        (g69DualSub_41)))))))))
        (.branch 21
          (.branch 28
            (g69DualSub_42)
            (.branch 31
              (g69DualSub_43)
              (.branch 55
                (g69DualSub_44)
                (g69DualSub_45))))
          (.branch 28
            (.branch 31
              (g69DualSub_46)
              (g69DualSub_47))
            (.branch 31
              (g69DualSub_48)
              (.branch 36
                (.branch 55
                  (g69DualSub_49)
                  (g69DualSub_50))
                (.branch 55
                  (g69DualSub_51)
                  (.branch 61
                    (g69DualSub_52)
                    (.branch 10
                      (g69DualSub_53)
                      (.branch 14
                        (g69DualSub_54)
                        (.branch 20
                          (g69DualSub_55)
                          (.branch 17
                            (g69DualSub_56)
                            (.branch 35
                              (g69DualSub_57)
                              (.branch 45
                                (g69DualSub_58)
                                (.branch 11
                                  (.branch 18
                                    (.branch 29
                                      (g69DualSub_59)
                                      (g69DualSub_60))
                                    (g69DualSub_61))
                                  (g69DualSub_62))))))))))))))))

theorem check_g69DualSub_0 :
    checkIndepBound (adjListBool g69Nbrs) g69Weights [0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 12, 13, 15, 17, 20, 22, 24, 26, 27, 29, 31, 32, 33, 37, 38, 43, 44, 45, 47, 48, 49, 50, 51, 52, 55, 56, 57, 58, 59, 60, 62, 63, 64, 66, 67, 68] 229 g69DualSub_0 = true := by
  decide

theorem check_g69DualSub_1 :
    checkIndepBound (adjListBool g69Nbrs) g69Weights [0, 1, 2, 4, 5, 6, 7, 8, 9, 12, 13, 14, 15, 16, 17, 22, 24, 26, 27, 29, 30, 32, 35, 37, 38, 40, 43, 45, 47, 48, 49, 50, 51, 56, 57, 58, 59, 60, 61, 62, 63, 64, 66, 67, 68] 229 g69DualSub_1 = true := by
  decide

theorem check_g69DualSub_2 :
    checkIndepBound (adjListBool g69Nbrs) g69Weights [0, 1, 2, 4, 5, 7, 9, 11, 12, 13, 15, 20, 22, 24, 26, 30, 33, 35, 37, 38, 40, 43, 46, 47, 48, 49, 51, 52, 56, 58, 59, 60, 62, 63, 64, 67, 68] 196 g69DualSub_2 = true := by
  decide

theorem check_g69DualSub_3 :
    checkIndepBound (adjListBool g69Nbrs) g69Weights [0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 12, 13, 15, 22, 26, 29, 30, 33, 37, 38, 40, 43, 45, 46, 47, 48, 49, 51, 52, 56, 58, 60, 62, 63, 64, 67, 68] 205 g69DualSub_3 = true := by
  decide

theorem check_g69DualSub_4 :
    checkIndepBound (adjListBool g69Nbrs) g69Weights [0, 1, 2, 4, 5, 6, 7, 8, 9, 11, 12, 13, 15, 22, 24, 26, 29, 30, 35, 37, 38, 40, 43, 44, 45, 46, 47, 48, 49, 51, 52, 56, 58, 59, 60, 63, 64, 67] 205 g69DualSub_4 = true := by
  decide

theorem check_g69DualSub_5 :
    checkIndepBound (adjListBool g69Nbrs) g69Weights [0, 1, 2, 4, 5, 6, 7, 8, 9, 11, 12, 13, 15, 22, 24, 26, 29, 30, 33, 35, 37, 38, 40, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 56, 58, 59, 60, 62, 63, 64, 67, 68] 229 g69DualSub_5 = true := by
  decide

theorem check_g69DualSub_6 :
    checkIndepBound (adjListBool g69Nbrs) g69Weights [0, 1, 2, 4, 5, 7, 9, 11, 12, 13, 14, 15, 16, 17, 20, 22, 24, 26, 27, 30, 32, 33, 35, 37, 38, 40, 43, 46, 47, 48, 49, 51, 52, 56, 57, 58, 59, 60, 62, 63, 64, 66, 67, 68] 229 g69DualSub_6 = true := by
  decide

theorem check_g69DualSub_7 :
    checkIndepBound (adjListBool g69Nbrs) g69Weights [0, 1, 2, 4, 5, 6, 8, 9, 11, 12, 13, 14, 15, 20, 22, 24, 26, 27, 32, 33, 35, 37, 38, 40, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 56, 57, 58, 59, 60, 62, 63, 64, 66, 67] 238 g69DualSub_7 = true := by
  decide

theorem check_g69DualSub_8 :
    checkIndepBound (adjListBool g69Nbrs) g69Weights [0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 22, 26, 27, 29, 30, 32, 33, 37, 38, 40, 43, 45, 46, 47, 48, 49, 51, 52, 56, 57, 58, 60, 62, 63, 64, 66, 67, 68] 238 g69DualSub_8 = true := by
  decide

theorem check_g69DualSub_9 :
    checkIndepBound (adjListBool g69Nbrs) g69Weights [0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 22, 24, 26, 27, 29, 30, 35, 37, 38, 40, 43, 46, 47, 49, 50, 51, 52, 56, 57, 58, 59, 60, 62, 63, 66, 67, 68] 238 g69DualSub_9 = true := by
  decide

theorem check_g69DualSub_10 :
    checkIndepBound (adjListBool g69Nbrs) g69Weights [0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 22, 26, 27, 29, 30, 32, 33, 37, 38, 40, 43, 44, 47, 48, 49, 50, 52, 56, 57, 58, 59, 60, 62, 63, 64, 67, 68] 238 g69DualSub_10 = true := by
  decide

theorem check_g69DualSub_11 :
    checkIndepBound (adjListBool g69Nbrs) g69Weights [0, 1, 2, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 22, 24, 26, 27, 29, 30, 32, 37, 38, 40, 43, 44, 46, 47, 48, 49, 51, 52, 56, 57, 58, 59, 60, 63, 64, 66, 67] 238 g69DualSub_11 = true := by
  decide

theorem check_g69DualSub_12 :
    checkIndepBound (adjListBool g69Nbrs) g69Weights [0, 1, 2, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 22, 24, 26, 27, 29, 30, 32, 33, 37, 38, 40, 43, 44, 46, 47, 48, 49, 50, 51, 52, 56, 57, 58, 59, 60, 62, 63, 64, 66, 67, 68] 262 g69DualSub_12 = true := by
  decide

theorem check_g69DualSub_13 :
    checkIndepBound (adjListBool g69Nbrs) g69Weights [0, 1, 5, 6, 7, 8, 9, 10, 13, 14, 15, 16, 17, 18, 19, 22, 23, 26, 30, 31, 34, 35, 37, 38, 39, 40, 42, 44, 46, 47, 48, 49, 51, 52, 54, 55, 56, 57, 58, 59, 60, 62, 63, 66, 67, 68] 229 g69DualSub_13 = true := by
  decide

theorem check_g69DualSub_14 :
    checkIndepBound (adjListBool g69Nbrs) g69Weights [0, 1, 5, 6, 7, 8, 9, 14, 15, 16, 22, 23, 26, 32, 34, 37, 38, 39, 40, 42, 43, 45, 48, 49, 50, 51, 54, 56, 57, 58, 59, 60, 62, 63, 65, 67, 68] 196 g69DualSub_14 = true := by
  decide

theorem check_g69DualSub_15 :
    checkIndepBound (adjListBool g69Nbrs) g69Weights [0, 1, 5, 6, 7, 8, 9, 13, 15, 16, 17, 18, 22, 23, 26, 32, 34, 35, 37, 38, 40, 42, 43, 47, 48, 49, 50, 51, 54, 57, 58, 59, 60, 62, 63, 67, 68] 205 g69DualSub_15 = true := by
  decide

theorem check_g69DualSub_16 :
    checkIndepBound (adjListBool g69Nbrs) g69Weights [0, 1, 5, 6, 7, 8, 9, 13, 15, 16, 17, 18, 22, 23, 26, 30, 32, 34, 35, 37, 38, 39, 40, 42, 43, 45, 47, 48, 49, 50, 51, 54, 56, 57, 58, 59, 60, 62, 63, 65, 66, 67, 68] 229 g69DualSub_16 = true := by
  decide

theorem check_g69DualSub_17 :
    checkIndepBound (adjListBool g69Nbrs) g69Weights [0, 1, 5, 6, 7, 8, 9, 10, 15, 19, 20, 22, 23, 26, 33, 34, 37, 38, 39, 40, 42, 43, 44, 45, 46, 48, 49, 50, 51, 52, 54, 56, 58, 59, 60, 62, 63, 67, 68] 196 g69DualSub_17 = true := by
  decide

theorem check_g69DualSub_18 :
    checkIndepBound (adjListBool g69Nbrs) g69Weights [0, 1, 5, 6, 7, 8, 9, 10, 15, 16, 19, 20, 22, 23, 26, 34, 37, 38, 40, 42, 43, 46, 49, 50, 51, 52, 54, 56, 57, 58, 59, 60, 62, 63, 65, 67, 68] 205 g69DualSub_18 = true := by
  decide

theorem check_g69DualSub_19 :
    checkIndepBound (adjListBool g69Nbrs) g69Weights [0, 1, 5, 6, 7, 8, 9, 14, 15, 16, 19, 20, 22, 23, 26, 32, 34, 37, 38, 39, 40, 42, 43, 44, 46, 48, 49, 51, 52, 54, 56, 57, 58, 59, 60, 63, 65, 67] 205 g69DualSub_19 = true := by
  decide

theorem check_g69DualSub_20 :
    checkIndepBound (adjListBool g69Nbrs) g69Weights [0, 1, 5, 6, 7, 8, 9, 14, 15, 16, 19, 20, 22, 23, 26, 32, 33, 34, 37, 38, 39, 40, 42, 43, 44, 46, 48, 49, 50, 51, 52, 54, 56, 57, 58, 59, 60, 62, 63, 65, 67, 68] 229 g69DualSub_20 = true := by
  decide

theorem check_g69DualSub_21 :
    checkIndepBound (adjListBool g69Nbrs) g69Weights [0, 1, 5, 6, 7, 8, 9, 10, 13, 15, 18, 19, 20, 22, 23, 26, 30, 33, 34, 35, 37, 38, 39, 40, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 54, 56, 58, 59, 60, 62, 63, 67, 68] 229 g69DualSub_21 = true := by
  decide

theorem check_g69DualSub_22 :
    checkIndepBound (adjListBool g69Nbrs) g69Weights [0, 1, 5, 6, 7, 8, 9, 13, 14, 15, 16, 19, 20, 22, 23, 26, 30, 32, 34, 35, 37, 38, 39, 40, 42, 43, 44, 45, 46, 47, 48, 49, 51, 52, 54, 56, 57, 58, 59, 60, 63, 65, 66, 67] 238 g69DualSub_22 = true := by
  decide

theorem check_g69DualSub_23 :
    checkIndepBound (adjListBool g69Nbrs) g69Weights [0, 1, 5, 6, 7, 8, 9, 13, 15, 16, 17, 18, 19, 20, 22, 23, 26, 32, 33, 34, 35, 37, 38, 40, 42, 43, 44, 46, 47, 48, 49, 50, 51, 52, 54, 57, 58, 59, 60, 62, 63, 67, 68] 238 g69DualSub_23 = true := by
  decide

theorem check_g69DualSub_24 :
    checkIndepBound (adjListBool g69Nbrs) g69Weights [0, 1, 5, 6, 7, 8, 9, 13, 15, 17, 18, 19, 22, 26, 30, 32, 33, 34, 37, 38, 39, 40, 42, 43, 44, 45, 47, 48, 49, 50, 52, 54, 56, 57, 58, 59, 60, 62, 63, 65, 67, 68] 238 g69DualSub_24 = true := by
  decide

theorem check_g69DualSub_25 :
    checkIndepBound (adjListBool g69Nbrs) g69Weights [0, 1, 5, 6, 7, 8, 9, 13, 15, 16, 17, 18, 19, 20, 22, 23, 26, 30, 34, 37, 38, 40, 42, 43, 46, 47, 49, 50, 51, 52, 54, 56, 57, 58, 59, 60, 62, 63, 65, 66, 67, 68] 238 g69DualSub_25 = true := by
  decide

theorem check_g69DualSub_26 :
    checkIndepBound (adjListBool g69Nbrs) g69Weights [0, 1, 5, 6, 7, 8, 9, 13, 15, 16, 17, 18, 19, 20, 22, 23, 26, 30, 32, 33, 34, 37, 38, 39, 40, 42, 43, 44, 46, 47, 48, 49, 50, 51, 52, 54, 56, 57, 58, 59, 60, 62, 63, 65, 66, 67, 68] 262 g69DualSub_26 = true := by
  decide

theorem check_g69DualSub_27 :
    checkIndepBound (adjListBool g69Nbrs) g69Weights [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 13, 15, 17, 18, 19, 22, 23, 26, 27, 29, 37, 42, 44, 48, 49, 51, 52, 54, 56, 57, 58, 59, 62, 63, 64, 66, 67] 196 g69DualSub_27 = true := by
  decide

theorem check_g69DualSub_28 :
    checkIndepBound (adjListBool g69Nbrs) g69Weights [0, 1, 2, 3, 4, 5, 7, 9, 11, 13, 14, 15, 16, 17, 19, 22, 23, 26, 27, 30, 34, 35, 37, 40, 42, 48, 49, 51, 52, 54, 56, 57, 58, 59, 62, 63, 64, 66, 67] 196 g69DualSub_28 = true := by
  decide

theorem check_g69DualSub_29 :
    checkIndepBound (adjListBool g69Nbrs) g69Weights [0, 1, 2, 4, 5, 8, 9, 11, 13, 14, 15, 18, 19, 22, 23, 26, 27, 34, 35, 37, 40, 42, 44, 48, 49, 51, 52, 54, 56, 57, 58, 59, 62, 63, 64, 66, 67] 205 g69DualSub_29 = true := by
  decide

theorem check_g69DualSub_30 :
    checkIndepBound (adjListBool g69Nbrs) g69Weights [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 13, 14, 15, 16, 18, 19, 22, 23, 26, 27, 29, 30, 34, 35, 37, 40, 42, 44, 48, 49, 51, 52, 54, 56, 57, 58, 59, 62, 63, 64, 66, 67] 229 g69DualSub_30 = true := by
  decide

theorem check_g69DualSub_31 :
    checkIndepBound (adjListBool g69Nbrs) g69Weights [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 12, 15, 19, 20, 22, 23, 26, 27, 33, 37, 42, 43, 44, 45, 48, 49, 50, 51, 52, 54, 56, 57, 58, 59, 62, 63, 64, 65, 67] 196 g69DualSub_31 = true := by
  decide

theorem check_g69DualSub_32 :
    checkIndepBound (adjListBool g69Nbrs) g69Weights [0, 1, 2, 4, 5, 7, 8, 9, 12, 13, 15, 19, 20, 22, 23, 26, 27, 29, 37, 42, 43, 44, 45, 48, 49, 51, 52, 54, 56, 57, 58, 59, 63, 64, 65, 66, 67] 205 g69DualSub_32 = true := by
  decide

theorem check_g69DualSub_33 :
    checkIndepBound (adjListBool g69Nbrs) g69Weights [0, 1, 2, 3, 4, 5, 7, 8, 9, 12, 13, 15, 17, 18, 19, 22, 26, 27, 29, 33, 37, 42, 43, 45, 48, 49, 51, 52, 54, 56, 57, 58, 62, 63, 64, 65, 66, 67] 205 g69DualSub_33 = true := by
  decide

theorem check_g69DualSub_34 :
    checkIndepBound (adjListBool g69Nbrs) g69Weights [0, 1, 2, 3, 4, 5, 7, 8, 9, 12, 13, 15, 17, 18, 19, 22, 23, 26, 27, 29, 33, 37, 42, 43, 44, 45, 48, 49, 50, 51, 52, 54, 56, 57, 58, 59, 62, 63, 64, 65, 66, 67] 229 g69DualSub_34 = true := by
  decide

theorem check_g69DualSub_35 :
    checkIndepBound (adjListBool g69Nbrs) g69Weights [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 14, 15, 16, 19, 20, 22, 23, 26, 27, 33, 34, 37, 40, 42, 43, 44, 45, 48, 49, 50, 51, 52, 54, 56, 57, 58, 59, 61, 62, 63, 64, 65, 67] 229 g69DualSub_35 = true := by
  decide

theorem check_g69DualSub_36 :
    checkIndepBound (adjListBool g69Nbrs) g69Weights [0, 1, 2, 3, 4, 5, 7, 9, 11, 12, 13, 14, 15, 16, 17, 19, 20, 22, 23, 26, 27, 30, 33, 34, 35, 37, 40, 42, 43, 48, 49, 51, 52, 54, 56, 57, 58, 59, 62, 63, 64, 65, 66, 67] 229 g69DualSub_36 = true := by
  decide

theorem check_g69DualSub_37 :
    checkIndepBound (adjListBool g69Nbrs) g69Weights [0, 1, 2, 4, 5, 7, 8, 9, 11, 12, 13, 14, 15, 16, 19, 20, 22, 23, 26, 27, 29, 30, 34, 35, 37, 40, 42, 43, 44, 45, 48, 49, 51, 52, 54, 56, 57, 58, 59, 63, 64, 65, 66, 67] 238 g69DualSub_37 = true := by
  decide

theorem check_g69DualSub_38 :
    checkIndepBound (adjListBool g69Nbrs) g69Weights [0, 1, 2, 3, 4, 5, 7, 8, 9, 11, 12, 13, 15, 16, 17, 18, 19, 20, 22, 23, 26, 27, 29, 33, 34, 35, 37, 40, 42, 43, 44, 48, 49, 50, 51, 52, 54, 57, 58, 59, 62, 63, 67] 238 g69DualSub_38 = true := by
  decide

theorem check_g69DualSub_39 :
    checkIndepBound (adjListBool g69Nbrs) g69Weights [0, 1, 2, 3, 4, 5, 7, 8, 9, 12, 13, 15, 16, 17, 18, 19, 22, 26, 27, 29, 30, 33, 34, 37, 40, 42, 43, 45, 48, 49, 51, 52, 54, 56, 57, 58, 62, 63, 64, 65, 66, 67] 238 g69DualSub_39 = true := by
  decide

theorem check_g69DualSub_40 :
    checkIndepBound (adjListBool g69Nbrs) g69Weights [0, 1, 2, 4, 5, 8, 9, 11, 12, 13, 15, 18, 19, 22, 23, 26, 27, 33, 34, 35, 37, 40, 42, 43, 44, 45, 48, 49, 50, 51, 52, 54, 56, 57, 58, 59, 62, 63, 64, 65, 66, 67] 238 g69DualSub_40 = true := by
  decide

theorem check_g69DualSub_41 :
    checkIndepBound (adjListBool g69Nbrs) g69Weights [0, 1, 2, 3, 4, 5, 7, 8, 9, 11, 12, 13, 15, 16, 18, 19, 22, 23, 26, 27, 29, 30, 33, 34, 35, 37, 40, 42, 43, 44, 45, 48, 49, 50, 51, 52, 54, 56, 57, 58, 59, 62, 63, 64, 65, 66, 67] 262 g69DualSub_41 = true := by
  decide

theorem check_g69DualSub_42 :
    checkIndepBound (adjListBool g69Nbrs) g69Weights [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13, 15, 17, 18, 19, 22, 23, 24, 26, 27, 29, 31, 37, 38, 39, 42, 44, 47, 48, 49, 51, 52, 54, 55, 56, 57, 58, 59, 60, 62, 63, 64, 66, 67, 68] 264 g69DualSub_42 = true := by
  decide

theorem check_g69DualSub_43 :
    checkIndepBound (adjListBool g69Nbrs) g69Weights [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 13, 14, 15, 16, 17, 18, 22, 23, 24, 26, 27, 29, 30, 34, 35, 37, 38, 39, 40, 42, 47, 48, 49, 51, 54, 56, 57, 58, 59, 60, 61, 62, 63, 64, 66, 67, 68] 264 g69DualSub_43 = true := by
  decide

theorem check_g69DualSub_44 :
    checkIndepBound (adjListBool g69Nbrs) g69Weights [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 15, 18, 19, 22, 23, 24, 26, 29, 30, 34, 35, 37, 38, 39, 40, 42, 44, 46, 47, 48, 49, 51, 52, 54, 56, 58, 59, 60, 61, 62, 63, 64, 67, 68] 264 g69DualSub_44 = true := by
  decide

theorem check_g69DualSub_45 :
    checkIndepBound (adjListBool g69Nbrs) g69Weights [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 17, 18, 19, 22, 23, 24, 26, 27, 29, 30, 34, 35, 37, 38, 39, 40, 42, 44, 46, 47, 48, 49, 51, 52, 54, 56, 57, 58, 59, 60, 61, 62, 63, 64, 66, 67, 68] 297 g69DualSub_45 = true := by
  decide

theorem check_g69DualSub_46 :
    checkIndepBound (adjListBool g69Nbrs) g69Weights [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 12, 13, 15, 17, 18, 22, 23, 24, 26, 27, 29, 32, 36, 37, 38, 39, 42, 43, 45, 47, 48, 49, 50, 51, 54, 56, 57, 58, 59, 60, 62, 63, 64, 65, 66, 67, 68] 264 g69DualSub_46 = true := by
  decide

theorem check_g69DualSub_47 :
    checkIndepBound (adjListBool g69Nbrs) g69Weights [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 15, 17, 18, 19, 20, 22, 23, 24, 26, 27, 29, 32, 33, 36, 37, 38, 39, 42, 43, 44, 45, 47, 48, 49, 50, 51, 52, 54, 55, 56, 57, 58, 59, 60, 62, 63, 64, 65, 66, 67, 68] 297 g69DualSub_47 = true := by
  decide

theorem check_g69DualSub_48 :
    checkIndepBound (adjListBool g69Nbrs) g69Weights [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 12, 13, 14, 15, 16, 17, 18, 22, 23, 24, 26, 27, 29, 30, 32, 34, 35, 36, 37, 38, 39, 40, 42, 43, 45, 47, 48, 49, 50, 51, 54, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68] 297 g69DualSub_48 = true := by
  decide

theorem check_g69DualSub_49 :
    checkIndepBound (adjListBool g69Nbrs) g69Weights [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 15, 19, 20, 22, 23, 24, 26, 33, 34, 37, 38, 39, 40, 42, 43, 44, 45, 46, 48, 49, 50, 51, 52, 54, 56, 58, 59, 60, 61, 62, 63, 64, 67, 68] 264 g69DualSub_49 = true := by
  decide

theorem check_g69DualSub_50 :
    checkIndepBound (adjListBool g69Nbrs) g69Weights [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 19, 20, 22, 23, 24, 26, 27, 32, 33, 34, 37, 38, 39, 40, 42, 43, 44, 45, 46, 48, 49, 50, 51, 52, 54, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 67, 68] 297 g69DualSub_50 = true := by
  decide

theorem check_g69DualSub_51 :
    checkIndepBound (adjListBool g69Nbrs) g69Weights [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 18, 19, 20, 22, 23, 24, 26, 29, 30, 33, 34, 35, 37, 38, 39, 40, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 54, 56, 58, 59, 60, 61, 62, 63, 64, 67, 68] 297 g69DualSub_51 = true := by
  decide

theorem check_g69DualSub_52 :
    checkIndepBound (adjListBool g69Nbrs) g69Weights [0, 1, 2, 3, 4, 5, 7, 9, 11, 12, 13, 14, 15, 16, 17, 19, 20, 22, 23, 24, 26, 27, 30, 32, 33, 34, 35, 37, 38, 39, 40, 42, 43, 46, 47, 48, 49, 51, 52, 54, 56, 57, 58, 59, 60, 62, 63, 64, 65, 66, 67, 68] 297 g69DualSub_52 = true := by
  decide

theorem check_g69DualSub_53 :
    checkIndepBound (adjListBool g69Nbrs) g69Weights [0, 1, 2, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 19, 20, 22, 23, 24, 26, 27, 29, 30, 32, 34, 35, 37, 38, 39, 40, 42, 43, 44, 45, 46, 47, 48, 49, 51, 52, 54, 56, 57, 58, 59, 60, 63, 64, 65, 66, 67] 306 g69DualSub_53 = true := by
  decide

theorem check_g69DualSub_54 :
    checkIndepBound (adjListBool g69Nbrs) g69Weights [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 15, 16, 17, 18, 19, 20, 22, 23, 24, 26, 27, 29, 32, 33, 34, 35, 37, 38, 40, 42, 43, 44, 46, 47, 48, 49, 50, 51, 52, 54, 57, 58, 59, 60, 62, 63, 67, 68] 306 g69DualSub_54 = true := by
  decide

theorem check_g69DualSub_55 :
    checkIndepBound (adjListBool g69Nbrs) g69Weights [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 12, 13, 15, 16, 17, 18, 19, 22, 26, 27, 29, 30, 32, 33, 34, 37, 38, 39, 40, 42, 43, 45, 46, 47, 48, 49, 51, 52, 54, 56, 57, 58, 60, 62, 63, 64, 65, 66, 67, 68] 306 g69DualSub_55 = true := by
  decide

theorem check_g69DualSub_56 :
    checkIndepBound (adjListBool g69Nbrs) g69Weights [0, 1, 2, 4, 5, 6, 8, 9, 11, 12, 13, 15, 18, 19, 22, 23, 24, 26, 27, 32, 33, 34, 35, 37, 38, 39, 40, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 54, 56, 57, 58, 59, 60, 62, 63, 64, 65, 66, 67] 306 g69DualSub_56 = true := by
  decide

theorem check_g69DualSub_57 :
    checkIndepBound (adjListBool g69Nbrs) g69Weights [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 15, 18, 19, 22, 26, 27, 29, 30, 32, 33, 34, 37, 38, 39, 40, 42, 43, 44, 45, 47, 48, 49, 50, 52, 54, 56, 57, 58, 59, 60, 62, 63, 64, 65, 67, 68] 306 g69DualSub_57 = true := by
  decide

theorem check_g69DualSub_58 :
    checkIndepBound (adjListBool g69Nbrs) g69Weights [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 15, 16, 18, 19, 22, 23, 24, 26, 27, 29, 30, 34, 37, 38, 40, 42, 43, 46, 47, 49, 50, 51, 52, 54, 56, 57, 58, 59, 60, 62, 63, 65, 66, 67, 68] 306 g69DualSub_58 = true := by
  decide

theorem check_g69DualSub_59 :
    checkIndepBound (adjListBool g69Nbrs) g69Weights [0, 1, 2, 3, 4, 5, 9, 15, 16, 22, 23, 24, 26, 30, 32, 33, 37, 38, 39, 42, 43, 44, 46, 48, 49, 50, 51, 52, 54, 56, 57, 58, 60, 63, 64, 65, 66, 67, 68] 258 g69DualSub_59 = true := by
  decide

theorem check_g69DualSub_60 :
    checkIndepBound (adjListBool g69Nbrs) g69Weights [0, 1, 2, 3, 4, 5, 7, 8, 9, 12, 15, 16, 22, 23, 24, 26, 30, 32, 33, 37, 38, 39, 42, 43, 44, 46, 47, 48, 49, 50, 51, 52, 54, 56, 57, 58, 60, 63, 64, 65, 66, 67, 68] 282 g69DualSub_60 = true := by
  decide

theorem check_g69DualSub_61 :
    checkIndepBound (adjListBool g69Nbrs) g69Weights [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 12, 13, 15, 16, 22, 23, 24, 26, 29, 30, 32, 33, 34, 37, 38, 39, 42, 43, 44, 46, 47, 48, 49, 50, 51, 52, 54, 56, 57, 58, 60, 62, 63, 64, 65, 66, 67, 68] 306 g69DualSub_61 = true := by
  decide

theorem check_g69DualSub_62 :
    checkIndepBound (adjListBool g69Nbrs) g69Weights [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 12, 13, 15, 16, 18, 19, 22, 23, 24, 26, 27, 29, 30, 32, 33, 34, 37, 38, 39, 40, 42, 43, 44, 46, 47, 48, 49, 50, 51, 52, 54, 56, 57, 58, 59, 60, 62, 63, 64, 65, 66, 67, 68] 330 g69DualSub_62 = true := by
  decide

theorem check_g69Dual :
    checkIndepBound (adjListBool g69Nbrs) g69Weights (List.range 69) 330 g69DualTree = true :=
  checkIndepBound_branch_eq [0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 20, 22, 24, 26, 27, 28, 29, 30, 31, 32, 33, 35, 37, 38, 40, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 66, 67, 68] [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68] 262
    (by decide) (by decide) (by decide) (by decide)
    (checkIndepBound_branch_eq [0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 12, 13, 15, 17, 20, 22, 24, 26, 27, 29, 31, 32, 33, 37, 38, 43, 44, 45, 47, 48, 49, 50, 51, 52, 55, 56, 57, 58, 59, 60, 62, 63, 64, 66, 67, 68] [0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 20, 22, 24, 26, 27, 29, 30, 31, 32, 33, 35, 37, 38, 40, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 66, 67, 68] 229
      (by decide) (by decide) (by decide) (by decide)
      (check_g69DualSub_0)
      (checkIndepBound_branch_eq [0, 1, 2, 4, 5, 6, 7, 8, 9, 12, 13, 14, 15, 16, 17, 22, 24, 26, 27, 29, 30, 32, 35, 37, 38, 40, 43, 45, 47, 48, 49, 50, 51, 56, 57, 58, 59, 60, 61, 62, 63, 64, 66, 67, 68] [0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 20, 22, 24, 26, 27, 29, 30, 32, 33, 35, 37, 38, 40, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 66, 67, 68] 229
        (by decide) (by decide) (by decide) (by decide)
        (check_g69DualSub_1)
        (checkIndepBound_branch_eq [0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 20, 22, 24, 26, 29, 30, 33, 35, 37, 38, 40, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 56, 58, 59, 60, 61, 62, 63, 64, 67, 68] [0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 20, 22, 24, 26, 27, 29, 30, 32, 33, 35, 37, 38, 40, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 56, 57, 58, 59, 60, 61, 62, 63, 64, 66, 67, 68] 229
          (by decide) (by decide) (by decide) (by decide)
          (checkIndepBound_branch_eq [0, 1, 2, 4, 5, 7, 9, 11, 12, 13, 15, 20, 22, 24, 26, 30, 33, 35, 37, 38, 40, 43, 46, 47, 48, 49, 51, 52, 56, 58, 59, 60, 62, 63, 64, 67, 68] [0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 20, 22, 24, 26, 29, 30, 33, 35, 37, 38, 40, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 56, 58, 59, 60, 62, 63, 64, 67, 68] 196
            (by decide) (by decide) (by decide) (by decide)
            (check_g69DualSub_2)
            (checkIndepBound_branch_eq [0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 12, 13, 15, 22, 26, 29, 30, 33, 37, 38, 40, 43, 45, 46, 47, 48, 49, 51, 52, 56, 58, 60, 62, 63, 64, 67, 68] [0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 22, 24, 26, 29, 30, 33, 35, 37, 38, 40, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 56, 58, 59, 60, 62, 63, 64, 67, 68] 205
              (by decide) (by decide) (by decide) (by decide)
              (check_g69DualSub_3)
              (checkIndepBound_branch_eq [0, 1, 2, 4, 5, 6, 7, 8, 9, 11, 12, 13, 15, 22, 24, 26, 29, 30, 35, 37, 38, 40, 43, 44, 45, 46, 47, 48, 49, 51, 52, 56, 58, 59, 60, 63, 64, 67] [0, 1, 2, 4, 5, 6, 7, 8, 9, 11, 12, 13, 15, 22, 24, 26, 29, 30, 33, 35, 37, 38, 40, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 56, 58, 59, 60, 62, 63, 64, 67, 68] 205
                (by decide) (by decide) (by decide) (by decide)
                (check_g69DualSub_4)
                (check_g69DualSub_5))))
          (checkIndepBound_branch_eq [0, 1, 2, 4, 5, 7, 9, 11, 12, 13, 14, 15, 16, 17, 20, 22, 24, 26, 27, 30, 32, 33, 35, 37, 38, 40, 43, 46, 47, 48, 49, 51, 52, 56, 57, 58, 59, 60, 62, 63, 64, 66, 67, 68] [0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 20, 22, 24, 26, 27, 29, 30, 32, 33, 35, 37, 38, 40, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 56, 57, 58, 59, 60, 62, 63, 64, 66, 67, 68] 229
            (by decide) (by decide) (by decide) (by decide)
            (check_g69DualSub_6)
            (checkIndepBound_branch_eq [0, 1, 2, 4, 5, 6, 8, 9, 11, 12, 13, 14, 15, 20, 22, 24, 26, 27, 32, 33, 35, 37, 38, 40, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 56, 57, 58, 59, 60, 62, 63, 64, 66, 67] [0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 20, 22, 24, 26, 27, 29, 30, 32, 33, 35, 37, 38, 40, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 56, 57, 58, 59, 60, 62, 63, 64, 66, 67, 68] 238
              (by decide) (by decide) (by decide) (by decide)
              (check_g69DualSub_7)
              (checkIndepBound_branch_eq [0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 22, 26, 27, 29, 30, 32, 33, 37, 38, 40, 43, 45, 46, 47, 48, 49, 51, 52, 56, 57, 58, 60, 62, 63, 64, 66, 67, 68] [0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 22, 24, 26, 27, 29, 30, 32, 33, 35, 37, 38, 40, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 56, 57, 58, 59, 60, 62, 63, 64, 66, 67, 68] 238
                (by decide) (by decide) (by decide) (by decide)
                (check_g69DualSub_8)
                (checkIndepBound_branch_eq [0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 22, 24, 26, 27, 29, 30, 35, 37, 38, 40, 43, 46, 47, 49, 50, 51, 52, 56, 57, 58, 59, 60, 62, 63, 66, 67, 68] [0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 22, 24, 26, 27, 29, 30, 32, 33, 35, 37, 38, 40, 43, 44, 46, 47, 48, 49, 50, 51, 52, 56, 57, 58, 59, 60, 62, 63, 64, 66, 67, 68] 238
                  (by decide) (by decide) (by decide) (by decide)
                  (check_g69DualSub_9)
                  (checkIndepBound_branch_eq [0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 22, 26, 27, 29, 30, 32, 33, 37, 38, 40, 43, 44, 47, 48, 49, 50, 52, 56, 57, 58, 59, 60, 62, 63, 64, 67, 68] [0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 22, 24, 26, 27, 29, 30, 32, 33, 37, 38, 40, 43, 44, 46, 47, 48, 49, 50, 51, 52, 56, 57, 58, 59, 60, 62, 63, 64, 66, 67, 68] 238
                    (by decide) (by decide) (by decide) (by decide)
                    (check_g69DualSub_10)
                    (checkIndepBound_branch_eq [0, 1, 2, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 22, 24, 26, 27, 29, 30, 32, 37, 38, 40, 43, 44, 46, 47, 48, 49, 51, 52, 56, 57, 58, 59, 60, 63, 64, 66, 67] [0, 1, 2, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 22, 24, 26, 27, 29, 30, 32, 33, 37, 38, 40, 43, 44, 46, 47, 48, 49, 50, 51, 52, 56, 57, 58, 59, 60, 62, 63, 64, 66, 67, 68] 238
                      (by decide) (by decide) (by decide) (by decide)
                      (check_g69DualSub_11)
                      (check_g69DualSub_12))))))))))
    (checkIndepBound_branch_eq [0, 1, 5, 6, 7, 8, 9, 10, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 26, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 54, 55, 56, 57, 58, 59, 60, 62, 63, 65, 66, 67, 68] [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68] 262
      (by decide) (by decide) (by decide) (by decide)
      (checkIndepBound_branch_eq [0, 1, 5, 6, 7, 8, 9, 10, 13, 14, 15, 16, 17, 18, 19, 22, 23, 26, 30, 31, 34, 35, 37, 38, 39, 40, 42, 44, 46, 47, 48, 49, 51, 52, 54, 55, 56, 57, 58, 59, 60, 62, 63, 66, 67, 68] [0, 1, 5, 6, 7, 8, 9, 10, 13, 14, 15, 16, 17, 18, 19, 20, 22, 23, 26, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 54, 55, 56, 57, 58, 59, 60, 62, 63, 65, 66, 67, 68] 229
        (by decide) (by decide) (by decide) (by decide)
        (check_g69DualSub_13)
        (checkIndepBound_branch_eq [0, 1, 5, 6, 7, 8, 9, 13, 14, 15, 16, 17, 18, 22, 23, 26, 30, 32, 34, 35, 36, 37, 38, 39, 40, 42, 43, 45, 47, 48, 49, 50, 51, 54, 56, 57, 58, 59, 60, 62, 63, 65, 66, 67, 68] [0, 1, 5, 6, 7, 8, 9, 10, 13, 14, 15, 16, 17, 18, 19, 20, 22, 23, 26, 30, 32, 33, 34, 35, 36, 37, 38, 39, 40, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 54, 55, 56, 57, 58, 59, 60, 62, 63, 65, 66, 67, 68] 229
          (by decide) (by decide) (by decide) (by decide)
          (checkIndepBound_branch_eq [0, 1, 5, 6, 7, 8, 9, 14, 15, 16, 22, 23, 26, 32, 34, 37, 38, 39, 40, 42, 43, 45, 48, 49, 50, 51, 54, 56, 57, 58, 59, 60, 62, 63, 65, 67, 68] [0, 1, 5, 6, 7, 8, 9, 13, 14, 15, 16, 17, 18, 22, 23, 26, 30, 32, 34, 35, 37, 38, 39, 40, 42, 43, 45, 47, 48, 49, 50, 51, 54, 56, 57, 58, 59, 60, 62, 63, 65, 66, 67, 68] 196
            (by decide) (by decide) (by decide) (by decide)
            (check_g69DualSub_14)
            (checkIndepBound_branch_eq [0, 1, 5, 6, 7, 8, 9, 13, 15, 16, 17, 18, 22, 23, 26, 32, 34, 35, 37, 38, 40, 42, 43, 47, 48, 49, 50, 51, 54, 57, 58, 59, 60, 62, 63, 67, 68] [0, 1, 5, 6, 7, 8, 9, 13, 15, 16, 17, 18, 22, 23, 26, 30, 32, 34, 35, 37, 38, 39, 40, 42, 43, 45, 47, 48, 49, 50, 51, 54, 56, 57, 58, 59, 60, 62, 63, 65, 66, 67, 68] 205
              (by decide) (by decide) (by decide) (by decide)
              (check_g69DualSub_15)
              (check_g69DualSub_16)))
          (checkIndepBound_branch_eq [0, 1, 5, 6, 7, 8, 9, 10, 14, 15, 16, 19, 20, 22, 23, 26, 32, 33, 34, 37, 38, 39, 40, 42, 43, 44, 45, 46, 48, 49, 50, 51, 52, 54, 55, 56, 57, 58, 59, 60, 62, 63, 65, 67, 68] [0, 1, 5, 6, 7, 8, 9, 10, 13, 14, 15, 16, 17, 18, 19, 20, 22, 23, 26, 30, 32, 33, 34, 35, 37, 38, 39, 40, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 54, 55, 56, 57, 58, 59, 60, 62, 63, 65, 66, 67, 68] 229
            (by decide) (by decide) (by decide) (by decide)
            (checkIndepBound_branch_eq [0, 1, 5, 6, 7, 8, 9, 10, 15, 19, 20, 22, 23, 26, 33, 34, 37, 38, 39, 40, 42, 43, 44, 45, 46, 48, 49, 50, 51, 52, 54, 56, 58, 59, 60, 62, 63, 67, 68] [0, 1, 5, 6, 7, 8, 9, 10, 14, 15, 16, 19, 20, 22, 23, 26, 32, 33, 34, 37, 38, 39, 40, 42, 43, 44, 45, 46, 48, 49, 50, 51, 52, 54, 56, 57, 58, 59, 60, 62, 63, 65, 67, 68] 196
              (by decide) (by decide) (by decide) (by decide)
              (check_g69DualSub_17)
              (checkIndepBound_branch_eq [0, 1, 5, 6, 7, 8, 9, 10, 15, 16, 19, 20, 22, 23, 26, 34, 37, 38, 40, 42, 43, 46, 49, 50, 51, 52, 54, 56, 57, 58, 59, 60, 62, 63, 65, 67, 68] [0, 1, 5, 6, 7, 8, 9, 10, 14, 15, 16, 19, 20, 22, 23, 26, 32, 33, 34, 37, 38, 39, 40, 42, 43, 44, 46, 48, 49, 50, 51, 52, 54, 56, 57, 58, 59, 60, 62, 63, 65, 67, 68] 205
                (by decide) (by decide) (by decide) (by decide)
                (check_g69DualSub_18)
                (checkIndepBound_branch_eq [0, 1, 5, 6, 7, 8, 9, 14, 15, 16, 19, 20, 22, 23, 26, 32, 34, 37, 38, 39, 40, 42, 43, 44, 46, 48, 49, 51, 52, 54, 56, 57, 58, 59, 60, 63, 65, 67] [0, 1, 5, 6, 7, 8, 9, 14, 15, 16, 19, 20, 22, 23, 26, 32, 33, 34, 37, 38, 39, 40, 42, 43, 44, 46, 48, 49, 50, 51, 52, 54, 56, 57, 58, 59, 60, 62, 63, 65, 67, 68] 205
                  (by decide) (by decide) (by decide) (by decide)
                  (check_g69DualSub_19)
                  (check_g69DualSub_20))))
            (checkIndepBound_branch_eq [0, 1, 5, 6, 7, 8, 9, 10, 13, 15, 18, 19, 20, 22, 23, 26, 30, 33, 34, 35, 37, 38, 39, 40, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 54, 56, 58, 59, 60, 62, 63, 67, 68] [0, 1, 5, 6, 7, 8, 9, 10, 13, 14, 15, 16, 17, 18, 19, 20, 22, 23, 26, 30, 32, 33, 34, 35, 37, 38, 39, 40, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 54, 56, 57, 58, 59, 60, 62, 63, 65, 66, 67, 68] 229
              (by decide) (by decide) (by decide) (by decide)
              (check_g69DualSub_21)
              (checkIndepBound_branch_eq [0, 1, 5, 6, 7, 8, 9, 13, 14, 15, 16, 19, 20, 22, 23, 26, 30, 32, 34, 35, 37, 38, 39, 40, 42, 43, 44, 45, 46, 47, 48, 49, 51, 52, 54, 56, 57, 58, 59, 60, 63, 65, 66, 67] [0, 1, 5, 6, 7, 8, 9, 13, 14, 15, 16, 17, 18, 19, 20, 22, 23, 26, 30, 32, 33, 34, 35, 37, 38, 39, 40, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 54, 56, 57, 58, 59, 60, 62, 63, 65, 66, 67, 68] 238
                (by decide) (by decide) (by decide) (by decide)
                (check_g69DualSub_22)
                (checkIndepBound_branch_eq [0, 1, 5, 6, 7, 8, 9, 13, 15, 16, 17, 18, 19, 20, 22, 23, 26, 32, 33, 34, 35, 37, 38, 40, 42, 43, 44, 46, 47, 48, 49, 50, 51, 52, 54, 57, 58, 59, 60, 62, 63, 67, 68] [0, 1, 5, 6, 7, 8, 9, 13, 15, 16, 17, 18, 19, 20, 22, 23, 26, 30, 32, 33, 34, 35, 37, 38, 39, 40, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 54, 56, 57, 58, 59, 60, 62, 63, 65, 66, 67, 68] 238
                  (by decide) (by decide) (by decide) (by decide)
                  (check_g69DualSub_23)
                  (checkIndepBound_branch_eq [0, 1, 5, 6, 7, 8, 9, 13, 15, 17, 18, 19, 22, 26, 30, 32, 33, 34, 37, 38, 39, 40, 42, 43, 44, 45, 47, 48, 49, 50, 52, 54, 56, 57, 58, 59, 60, 62, 63, 65, 67, 68] [0, 1, 5, 6, 7, 8, 9, 13, 15, 16, 17, 18, 19, 20, 22, 23, 26, 30, 32, 33, 34, 37, 38, 39, 40, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 54, 56, 57, 58, 59, 60, 62, 63, 65, 66, 67, 68] 238
                    (by decide) (by decide) (by decide) (by decide)
                    (check_g69DualSub_24)
                    (checkIndepBound_branch_eq [0, 1, 5, 6, 7, 8, 9, 13, 15, 16, 17, 18, 19, 20, 22, 23, 26, 30, 34, 37, 38, 40, 42, 43, 46, 47, 49, 50, 51, 52, 54, 56, 57, 58, 59, 60, 62, 63, 65, 66, 67, 68] [0, 1, 5, 6, 7, 8, 9, 13, 15, 16, 17, 18, 19, 20, 22, 23, 26, 30, 32, 33, 34, 37, 38, 39, 40, 42, 43, 44, 46, 47, 48, 49, 50, 51, 52, 54, 56, 57, 58, 59, 60, 62, 63, 65, 66, 67, 68] 238
                      (by decide) (by decide) (by decide) (by decide)
                      (check_g69DualSub_25)
                      (check_g69DualSub_26)))))))))
      (checkIndepBound_branch_eq [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 26, 27, 28, 29, 30, 33, 34, 35, 36, 37, 40, 42, 43, 44, 45, 48, 49, 50, 51, 52, 54, 56, 57, 58, 59, 61, 62, 63, 64, 65, 66, 67] [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68] 262
        (by decide) (by decide) (by decide) (by decide)
        (checkIndepBound_branch_eq [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 13, 14, 15, 16, 17, 18, 19, 22, 23, 26, 27, 28, 29, 30, 34, 35, 37, 40, 42, 44, 48, 49, 51, 52, 54, 56, 57, 58, 59, 61, 62, 63, 64, 66, 67] [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 23, 26, 27, 28, 29, 30, 33, 34, 35, 36, 37, 40, 42, 43, 44, 45, 48, 49, 50, 51, 52, 54, 56, 57, 58, 59, 61, 62, 63, 64, 65, 66, 67] 229
          (by decide) (by decide) (by decide) (by decide)
          (checkIndepBound_branch_eq [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 13, 15, 17, 18, 19, 22, 23, 26, 27, 29, 37, 42, 44, 48, 49, 51, 52, 54, 56, 57, 58, 59, 62, 63, 64, 66, 67] [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 13, 14, 15, 16, 17, 18, 19, 22, 23, 26, 27, 29, 30, 34, 35, 37, 40, 42, 44, 48, 49, 51, 52, 54, 56, 57, 58, 59, 61, 62, 63, 64, 66, 67] 196
            (by decide) (by decide) (by decide) (by decide)
            (check_g69DualSub_27)
            (checkIndepBound_branch_eq [0, 1, 2, 3, 4, 5, 7, 9, 11, 13, 14, 15, 16, 17, 19, 22, 23, 26, 27, 30, 34, 35, 37, 40, 42, 48, 49, 51, 52, 54, 56, 57, 58, 59, 62, 63, 64, 66, 67] [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 13, 14, 15, 16, 17, 18, 19, 22, 23, 26, 27, 29, 30, 34, 35, 37, 40, 42, 44, 48, 49, 51, 52, 54, 56, 57, 58, 59, 62, 63, 64, 66, 67] 196
              (by decide) (by decide) (by decide) (by decide)
              (check_g69DualSub_28)
              (checkIndepBound_branch_eq [0, 1, 2, 4, 5, 8, 9, 11, 13, 14, 15, 18, 19, 22, 23, 26, 27, 34, 35, 37, 40, 42, 44, 48, 49, 51, 52, 54, 56, 57, 58, 59, 62, 63, 64, 66, 67] [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 13, 14, 15, 16, 18, 19, 22, 23, 26, 27, 29, 30, 34, 35, 37, 40, 42, 44, 48, 49, 51, 52, 54, 56, 57, 58, 59, 62, 63, 64, 66, 67] 205
                (by decide) (by decide) (by decide) (by decide)
                (check_g69DualSub_29)
                (check_g69DualSub_30))))
          (checkIndepBound_branch_eq [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 12, 13, 15, 17, 18, 19, 20, 22, 23, 26, 27, 29, 33, 36, 37, 42, 43, 44, 45, 48, 49, 50, 51, 52, 54, 56, 57, 58, 59, 62, 63, 64, 65, 66, 67] [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 23, 26, 27, 29, 30, 33, 34, 35, 36, 37, 40, 42, 43, 44, 45, 48, 49, 50, 51, 52, 54, 56, 57, 58, 59, 61, 62, 63, 64, 65, 66, 67] 229
            (by decide) (by decide) (by decide) (by decide)
            (checkIndepBound_branch_eq [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 12, 15, 19, 20, 22, 23, 26, 27, 33, 37, 42, 43, 44, 45, 48, 49, 50, 51, 52, 54, 56, 57, 58, 59, 62, 63, 64, 65, 67] [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 12, 13, 15, 17, 18, 19, 20, 22, 23, 26, 27, 29, 33, 37, 42, 43, 44, 45, 48, 49, 50, 51, 52, 54, 56, 57, 58, 59, 62, 63, 64, 65, 66, 67] 196
              (by decide) (by decide) (by decide) (by decide)
              (check_g69DualSub_31)
              (checkIndepBound_branch_eq [0, 1, 2, 4, 5, 7, 8, 9, 12, 13, 15, 19, 20, 22, 23, 26, 27, 29, 37, 42, 43, 44, 45, 48, 49, 51, 52, 54, 56, 57, 58, 59, 63, 64, 65, 66, 67] [0, 1, 2, 3, 4, 5, 7, 8, 9, 12, 13, 15, 17, 18, 19, 20, 22, 23, 26, 27, 29, 33, 37, 42, 43, 44, 45, 48, 49, 50, 51, 52, 54, 56, 57, 58, 59, 62, 63, 64, 65, 66, 67] 205
                (by decide) (by decide) (by decide) (by decide)
                (check_g69DualSub_32)
                (checkIndepBound_branch_eq [0, 1, 2, 3, 4, 5, 7, 8, 9, 12, 13, 15, 17, 18, 19, 22, 26, 27, 29, 33, 37, 42, 43, 45, 48, 49, 51, 52, 54, 56, 57, 58, 62, 63, 64, 65, 66, 67] [0, 1, 2, 3, 4, 5, 7, 8, 9, 12, 13, 15, 17, 18, 19, 22, 23, 26, 27, 29, 33, 37, 42, 43, 44, 45, 48, 49, 50, 51, 52, 54, 56, 57, 58, 59, 62, 63, 64, 65, 66, 67] 205
                  (by decide) (by decide) (by decide) (by decide)
                  (check_g69DualSub_33)
                  (check_g69DualSub_34))))
            (checkIndepBound_branch_eq [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 14, 15, 16, 19, 20, 22, 23, 26, 27, 33, 34, 37, 40, 42, 43, 44, 45, 48, 49, 50, 51, 52, 54, 56, 57, 58, 59, 61, 62, 63, 64, 65, 67] [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 23, 26, 27, 29, 30, 33, 34, 35, 37, 40, 42, 43, 44, 45, 48, 49, 50, 51, 52, 54, 56, 57, 58, 59, 61, 62, 63, 64, 65, 66, 67] 229
              (by decide) (by decide) (by decide) (by decide)
              (check_g69DualSub_35)
              (checkIndepBound_branch_eq [0, 1, 2, 3, 4, 5, 7, 9, 11, 12, 13, 14, 15, 16, 17, 19, 20, 22, 23, 26, 27, 30, 33, 34, 35, 37, 40, 42, 43, 48, 49, 51, 52, 54, 56, 57, 58, 59, 62, 63, 64, 65, 66, 67] [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 23, 26, 27, 29, 30, 33, 34, 35, 37, 40, 42, 43, 44, 45, 48, 49, 50, 51, 52, 54, 56, 57, 58, 59, 62, 63, 64, 65, 66, 67] 229
                (by decide) (by decide) (by decide) (by decide)
                (check_g69DualSub_36)
                (checkIndepBound_branch_eq [0, 1, 2, 4, 5, 7, 8, 9, 11, 12, 13, 14, 15, 16, 19, 20, 22, 23, 26, 27, 29, 30, 34, 35, 37, 40, 42, 43, 44, 45, 48, 49, 51, 52, 54, 56, 57, 58, 59, 63, 64, 65, 66, 67] [0, 1, 2, 3, 4, 5, 7, 8, 9, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 23, 26, 27, 29, 30, 33, 34, 35, 37, 40, 42, 43, 44, 45, 48, 49, 50, 51, 52, 54, 56, 57, 58, 59, 62, 63, 64, 65, 66, 67] 238
                  (by decide) (by decide) (by decide) (by decide)
                  (check_g69DualSub_37)
                  (checkIndepBound_branch_eq [0, 1, 2, 3, 4, 5, 7, 8, 9, 11, 12, 13, 15, 16, 17, 18, 19, 20, 22, 23, 26, 27, 29, 33, 34, 35, 37, 40, 42, 43, 44, 48, 49, 50, 51, 52, 54, 57, 58, 59, 62, 63, 67] [0, 1, 2, 3, 4, 5, 7, 8, 9, 11, 12, 13, 15, 16, 17, 18, 19, 20, 22, 23, 26, 27, 29, 30, 33, 34, 35, 37, 40, 42, 43, 44, 45, 48, 49, 50, 51, 52, 54, 56, 57, 58, 59, 62, 63, 64, 65, 66, 67] 238
                    (by decide) (by decide) (by decide) (by decide)
                    (check_g69DualSub_38)
                    (checkIndepBound_branch_eq [0, 1, 2, 3, 4, 5, 7, 8, 9, 12, 13, 15, 16, 17, 18, 19, 22, 26, 27, 29, 30, 33, 34, 37, 40, 42, 43, 45, 48, 49, 51, 52, 54, 56, 57, 58, 62, 63, 64, 65, 66, 67] [0, 1, 2, 3, 4, 5, 7, 8, 9, 11, 12, 13, 15, 16, 17, 18, 19, 22, 23, 26, 27, 29, 30, 33, 34, 35, 37, 40, 42, 43, 44, 45, 48, 49, 50, 51, 52, 54, 56, 57, 58, 59, 62, 63, 64, 65, 66, 67] 238
                      (by decide) (by decide) (by decide) (by decide)
                      (check_g69DualSub_39)
                      (checkIndepBound_branch_eq [0, 1, 2, 4, 5, 8, 9, 11, 12, 13, 15, 18, 19, 22, 23, 26, 27, 33, 34, 35, 37, 40, 42, 43, 44, 45, 48, 49, 50, 51, 52, 54, 56, 57, 58, 59, 62, 63, 64, 65, 66, 67] [0, 1, 2, 3, 4, 5, 7, 8, 9, 11, 12, 13, 15, 16, 18, 19, 22, 23, 26, 27, 29, 30, 33, 34, 35, 37, 40, 42, 43, 44, 45, 48, 49, 50, 51, 52, 54, 56, 57, 58, 59, 62, 63, 64, 65, 66, 67] 238
                        (by decide) (by decide) (by decide) (by decide)
                        (check_g69DualSub_40)
                        (check_g69DualSub_41)))))))))
        (checkIndepBound_branch_eq [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 17, 18, 19, 22, 23, 24, 26, 27, 28, 29, 30, 31, 34, 35, 37, 38, 39, 40, 42, 44, 46, 47, 48, 49, 51, 52, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 66, 67, 68] [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 23, 24, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68] 297
          (by decide) (by decide) (by decide) (by decide)
          (checkIndepBound_branch_eq [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13, 15, 17, 18, 19, 22, 23, 24, 26, 27, 29, 31, 37, 38, 39, 42, 44, 47, 48, 49, 51, 52, 54, 55, 56, 57, 58, 59, 60, 62, 63, 64, 66, 67, 68] [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 17, 18, 19, 22, 23, 24, 26, 27, 29, 30, 31, 34, 35, 37, 38, 39, 40, 42, 44, 46, 47, 48, 49, 51, 52, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 66, 67, 68] 264
            (by decide) (by decide) (by decide) (by decide)
            (check_g69DualSub_42)
            (checkIndepBound_branch_eq [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 13, 14, 15, 16, 17, 18, 22, 23, 24, 26, 27, 29, 30, 34, 35, 37, 38, 39, 40, 42, 47, 48, 49, 51, 54, 56, 57, 58, 59, 60, 61, 62, 63, 64, 66, 67, 68] [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 17, 18, 19, 22, 23, 24, 26, 27, 29, 30, 34, 35, 37, 38, 39, 40, 42, 44, 46, 47, 48, 49, 51, 52, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 66, 67, 68] 264
              (by decide) (by decide) (by decide) (by decide)
              (check_g69DualSub_43)
              (checkIndepBound_branch_eq [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 15, 18, 19, 22, 23, 24, 26, 29, 30, 34, 35, 37, 38, 39, 40, 42, 44, 46, 47, 48, 49, 51, 52, 54, 56, 58, 59, 60, 61, 62, 63, 64, 67, 68] [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 17, 18, 19, 22, 23, 24, 26, 27, 29, 30, 34, 35, 37, 38, 39, 40, 42, 44, 46, 47, 48, 49, 51, 52, 54, 56, 57, 58, 59, 60, 61, 62, 63, 64, 66, 67, 68] 264
                (by decide) (by decide) (by decide) (by decide)
                (check_g69DualSub_44)
                (check_g69DualSub_45))))
          (checkIndepBound_branch_eq [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 15, 17, 18, 19, 20, 22, 23, 24, 26, 27, 29, 31, 32, 33, 36, 37, 38, 39, 42, 43, 44, 45, 47, 48, 49, 50, 51, 52, 54, 55, 56, 57, 58, 59, 60, 62, 63, 64, 65, 66, 67, 68] [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 23, 24, 26, 27, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68] 297
            (by decide) (by decide) (by decide) (by decide)
            (checkIndepBound_branch_eq [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 12, 13, 15, 17, 18, 22, 23, 24, 26, 27, 29, 32, 36, 37, 38, 39, 42, 43, 45, 47, 48, 49, 50, 51, 54, 56, 57, 58, 59, 60, 62, 63, 64, 65, 66, 67, 68] [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 15, 17, 18, 19, 20, 22, 23, 24, 26, 27, 29, 32, 33, 36, 37, 38, 39, 42, 43, 44, 45, 47, 48, 49, 50, 51, 52, 54, 55, 56, 57, 58, 59, 60, 62, 63, 64, 65, 66, 67, 68] 264
              (by decide) (by decide) (by decide) (by decide)
              (check_g69DualSub_46)
              (check_g69DualSub_47))
            (checkIndepBound_branch_eq [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 12, 13, 14, 15, 16, 17, 18, 22, 23, 24, 26, 27, 29, 30, 32, 34, 35, 36, 37, 38, 39, 40, 42, 43, 45, 47, 48, 49, 50, 51, 54, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68] [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 23, 24, 26, 27, 29, 30, 32, 33, 34, 35, 36, 37, 38, 39, 40, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68] 297
              (by decide) (by decide) (by decide) (by decide)
              (check_g69DualSub_48)
              (checkIndepBound_branch_eq [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 19, 20, 22, 23, 24, 26, 27, 32, 33, 34, 37, 38, 39, 40, 42, 43, 44, 45, 46, 48, 49, 50, 51, 52, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 67, 68] [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 23, 24, 26, 27, 29, 30, 32, 33, 34, 35, 37, 38, 39, 40, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68] 297
                (by decide) (by decide) (by decide) (by decide)
                (checkIndepBound_branch_eq [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 15, 19, 20, 22, 23, 24, 26, 33, 34, 37, 38, 39, 40, 42, 43, 44, 45, 46, 48, 49, 50, 51, 52, 54, 56, 58, 59, 60, 61, 62, 63, 64, 67, 68] [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 19, 20, 22, 23, 24, 26, 27, 32, 33, 34, 37, 38, 39, 40, 42, 43, 44, 45, 46, 48, 49, 50, 51, 52, 54, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 67, 68] 264
                  (by decide) (by decide) (by decide) (by decide)
                  (check_g69DualSub_49)
                  (check_g69DualSub_50))
                (checkIndepBound_branch_eq [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 18, 19, 20, 22, 23, 24, 26, 29, 30, 33, 34, 35, 37, 38, 39, 40, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 54, 56, 58, 59, 60, 61, 62, 63, 64, 67, 68] [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 23, 24, 26, 27, 29, 30, 32, 33, 34, 35, 37, 38, 39, 40, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 54, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68] 297
                  (by decide) (by decide) (by decide) (by decide)
                  (check_g69DualSub_51)
                  (checkIndepBound_branch_eq [0, 1, 2, 3, 4, 5, 7, 9, 11, 12, 13, 14, 15, 16, 17, 19, 20, 22, 23, 24, 26, 27, 30, 32, 33, 34, 35, 37, 38, 39, 40, 42, 43, 46, 47, 48, 49, 51, 52, 54, 56, 57, 58, 59, 60, 62, 63, 64, 65, 66, 67, 68] [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 23, 24, 26, 27, 29, 30, 32, 33, 34, 35, 37, 38, 39, 40, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 54, 56, 57, 58, 59, 60, 62, 63, 64, 65, 66, 67, 68] 297
                    (by decide) (by decide) (by decide) (by decide)
                    (check_g69DualSub_52)
                    (checkIndepBound_branch_eq [0, 1, 2, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 19, 20, 22, 23, 24, 26, 27, 29, 30, 32, 34, 35, 37, 38, 39, 40, 42, 43, 44, 45, 46, 47, 48, 49, 51, 52, 54, 56, 57, 58, 59, 60, 63, 64, 65, 66, 67] [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 23, 24, 26, 27, 29, 30, 32, 33, 34, 35, 37, 38, 39, 40, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 54, 56, 57, 58, 59, 60, 62, 63, 64, 65, 66, 67, 68] 306
                      (by decide) (by decide) (by decide) (by decide)
                      (check_g69DualSub_53)
                      (checkIndepBound_branch_eq [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 15, 16, 17, 18, 19, 20, 22, 23, 24, 26, 27, 29, 32, 33, 34, 35, 37, 38, 40, 42, 43, 44, 46, 47, 48, 49, 50, 51, 52, 54, 57, 58, 59, 60, 62, 63, 67, 68] [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 15, 16, 17, 18, 19, 20, 22, 23, 24, 26, 27, 29, 30, 32, 33, 34, 35, 37, 38, 39, 40, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 54, 56, 57, 58, 59, 60, 62, 63, 64, 65, 66, 67, 68] 306
                        (by decide) (by decide) (by decide) (by decide)
                        (check_g69DualSub_54)
                        (checkIndepBound_branch_eq [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 12, 13, 15, 16, 17, 18, 19, 22, 26, 27, 29, 30, 32, 33, 34, 37, 38, 39, 40, 42, 43, 45, 46, 47, 48, 49, 51, 52, 54, 56, 57, 58, 60, 62, 63, 64, 65, 66, 67, 68] [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 15, 16, 17, 18, 19, 22, 23, 24, 26, 27, 29, 30, 32, 33, 34, 35, 37, 38, 39, 40, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 54, 56, 57, 58, 59, 60, 62, 63, 64, 65, 66, 67, 68] 306
                          (by decide) (by decide) (by decide) (by decide)
                          (check_g69DualSub_55)
                          (checkIndepBound_branch_eq [0, 1, 2, 4, 5, 6, 8, 9, 11, 12, 13, 15, 18, 19, 22, 23, 24, 26, 27, 32, 33, 34, 35, 37, 38, 39, 40, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 54, 56, 57, 58, 59, 60, 62, 63, 64, 65, 66, 67] [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 15, 16, 18, 19, 22, 23, 24, 26, 27, 29, 30, 32, 33, 34, 35, 37, 38, 39, 40, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 54, 56, 57, 58, 59, 60, 62, 63, 64, 65, 66, 67, 68] 306
                            (by decide) (by decide) (by decide) (by decide)
                            (check_g69DualSub_56)
                            (checkIndepBound_branch_eq [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 15, 18, 19, 22, 26, 27, 29, 30, 32, 33, 34, 37, 38, 39, 40, 42, 43, 44, 45, 47, 48, 49, 50, 52, 54, 56, 57, 58, 59, 60, 62, 63, 64, 65, 67, 68] [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 15, 16, 18, 19, 22, 23, 24, 26, 27, 29, 30, 32, 33, 34, 37, 38, 39, 40, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 54, 56, 57, 58, 59, 60, 62, 63, 64, 65, 66, 67, 68] 306
                              (by decide) (by decide) (by decide) (by decide)
                              (check_g69DualSub_57)
                              (checkIndepBound_branch_eq [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 15, 16, 18, 19, 22, 23, 24, 26, 27, 29, 30, 34, 37, 38, 40, 42, 43, 46, 47, 49, 50, 51, 52, 54, 56, 57, 58, 59, 60, 62, 63, 65, 66, 67, 68] [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 15, 16, 18, 19, 22, 23, 24, 26, 27, 29, 30, 32, 33, 34, 37, 38, 39, 40, 42, 43, 44, 46, 47, 48, 49, 50, 51, 52, 54, 56, 57, 58, 59, 60, 62, 63, 64, 65, 66, 67, 68] 306
                                (by decide) (by decide) (by decide) (by decide)
                                (check_g69DualSub_58)
                                (checkIndepBound_branch_eq [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 12, 13, 15, 16, 18, 22, 23, 24, 26, 29, 30, 32, 33, 34, 37, 38, 39, 42, 43, 44, 46, 47, 48, 49, 50, 51, 52, 54, 56, 57, 58, 60, 62, 63, 64, 65, 66, 67, 68] [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 12, 13, 15, 16, 18, 19, 22, 23, 24, 26, 27, 29, 30, 32, 33, 34, 37, 38, 39, 40, 42, 43, 44, 46, 47, 48, 49, 50, 51, 52, 54, 56, 57, 58, 59, 60, 62, 63, 64, 65, 66, 67, 68] 306
                                  (by decide) (by decide) (by decide) (by decide)
                                  (checkIndepBound_branch_eq [0, 1, 2, 3, 4, 5, 7, 8, 9, 12, 15, 16, 22, 23, 24, 26, 29, 30, 32, 33, 37, 38, 39, 42, 43, 44, 46, 47, 48, 49, 50, 51, 52, 54, 56, 57, 58, 60, 63, 64, 65, 66, 67, 68] [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 12, 13, 15, 16, 22, 23, 24, 26, 29, 30, 32, 33, 34, 37, 38, 39, 42, 43, 44, 46, 47, 48, 49, 50, 51, 52, 54, 56, 57, 58, 60, 62, 63, 64, 65, 66, 67, 68] 282
                                    (by decide) (by decide) (by decide) (by decide)
                                    (checkIndepBound_branch_eq [0, 1, 2, 3, 4, 5, 9, 15, 16, 22, 23, 24, 26, 30, 32, 33, 37, 38, 39, 42, 43, 44, 46, 48, 49, 50, 51, 52, 54, 56, 57, 58, 60, 63, 64, 65, 66, 67, 68] [0, 1, 2, 3, 4, 5, 7, 8, 9, 12, 15, 16, 22, 23, 24, 26, 30, 32, 33, 37, 38, 39, 42, 43, 44, 46, 47, 48, 49, 50, 51, 52, 54, 56, 57, 58, 60, 63, 64, 65, 66, 67, 68] 258
                                      (by decide) (by decide) (by decide) (by decide)
                                      (check_g69DualSub_59)
                                      (check_g69DualSub_60))
                                    (check_g69DualSub_61))
                                  (check_g69DualSub_62))))))))))))))))

/-- Exact fractional chromatic number **`χ_f(G_{AS29,69}) = 202 / 55 > 311 / 86`**. -/
theorem g69_chi_f_exact : HasFractionalChromaticNumber G_AS29_69 (202 / 55) := by
  refine hasFractionalChromaticNumber_of_primal_dual
    (fractionalColoringOfCert (G := G_AS29_69) (adjListBool g69Nbrs) graphOfAdjList_adj
      220 g69PrimalSets check_g69Primal) ?_
    (fractionalCliqueOfTree (G := G_AS29_69) (adjListBool g69Nbrs) graphOfAdjList_adj
      g69Weights 330 (by decide) g69DualTree check_g69Dual) ?_
  · rw [fractionalColoringOfCert_totalWeight]
    have hnum : (g69PrimalSets.map Prod.snd).sum = 808 := by decide
    rw [hnum]; norm_num
  · rw [fractionalCliqueOfTree_totalWeight]
    have hsum : (∑ v : Fin 69, g69Weights v.val) = 1212 := by rw [sum_fin_nat_eq_range]; decide
    rw [hsum]; norm_num

/-- Extended strict rational ladder for eight selected bounds from `7/2` to `15/4`, including the lower bound `361/99` for `UD(𝔽₁₉²)`. -/
theorem extended_fractional_hierarchy :
    (7 : ℚ) / 2 < 39 / 11 ∧
    (39 : ℚ) / 11 < 32 / 9 ∧
    (32 : ℚ) / 9 < 25 / 7 ∧
    (25 : ℚ) / 7 < 311 / 86 ∧
    (311 : ℚ) / 86 < 361 / 99 ∧
    (361 : ℚ) / 99 < 202 / 55 ∧
    (202 : ℚ) / 55 < 15 / 4 := by
  norm_num

end CompactG69

end HadwigerNelson
