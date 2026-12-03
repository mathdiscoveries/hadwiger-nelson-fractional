/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Group.Subgroup.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Rat.Defs
public import Mathlib.Data.Rat.Lemmas
public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.NumberTheory.Padics.Hensel
public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.NumberTheory.Padics.PadicNumbers
public import Mathlib.NumberTheory.Padics.RingHoms
set_option autoImplicit false
/-! # Palomar Challenge: Hadwiger–Nelson Fractional Chromatic Number Standalone specification (`0 by` in term-mode definition bodies; the 73 theorem specifications intentionally use `by sorry`) of all 73 compared theorems for `HadwigerNelson`: * **Foundations:** Weak LP duality (`fractional_weak_duality`), primal-dual exactness and uniqueness, Lemma 2.2 (`degree_two_deletion_invariance`), and subgroup-coset lifting. * **Theorem 1 (Subfield tower, `ℚ(√11)²` bracket, prime residue planes, & mod-49 quotients):** Global valuation-coset colorings of `ℚ²`, `ℚ(√33)²`, `ℚ(√3)²`, `K² = ℚ(√3, √11)²`, ordinary `χ = χ_f = 3` on MRVZ `G₂₇`; when `7 ∣ t² - d` and `7 ∤ t`, `C15` maps coefficient pairs to `UD(𝔽₇²)` preserving unit edges and `C16`–`C17` give each finite graph with the stated injective edge placement a fractional coloring of weight `7/2` (via `χ_f(UD(𝔽₇²)) = 7/2`); triangle-freeness and induced unit `C₅ ⊂ ℚ(√11)²` (`χ_f(C₅) = 5/2`); finite-field planes `UD(𝔽₃²)` (`3`), `UD(𝔽₁₁²)` (exact `α = 28`, `χ_f = 121/28 > 4`, alongside the `SO₂(𝔽₁₁)` shell bound `α ≤ 34`), `UD(𝔽₁₉²)` (`361/99 ≤ χ_f ≤ 19/4`, 76-vertex witness), `UD(𝔽₂₃²)` (`≥ 529/131 > 4`), `UD(𝔽₃₁²)` (`≥ 961/240 > 4`), arithmetic Weil–Hoffman threshold (`p ≥ 34`), and the `4 + 4` classification and exact `α = 98`, `χ_f = 7/2` evaluation across all eight mod-49 order-7 quotients indexed by `ℙ¹(𝔽₇)`. * **Theorem 2 (Small-order spectrum & Two-Circle barrier):** Planar `{K₄, K₂,₃, W₅}`-freeness, fractional coloring upper bounds `≤ 3` (`n ≤ 6`), `≤ 7/2` (`n = 7`), and complete `≤ 7/2` for all planar UDGs on `n ≤ 9` vertices (`planar_udg_chi_f_le_seven_halves_of_le_nine`, establishing `Φ(8) = Φ(9) = 7/2` and `n* ≥ 10`), exact `χ_f` and non-embeddability of `G₈*` (`4`) and `G₉*` (`11/3`), and the Two-Circle obstruction (for a properly 4-colored induced placement, dual weight 4 requires at least 3 positive-weight vertices of each color; at order `≤ 11`, a 4-coloring of the induced completion implies every dual weight is strictly below 4). * **Theorem 3 (Compact induced witness ladder & chirality split):** `K₃` (in `ℚ(√3)²`), `M₇`, `G₁₀` (including exact `α(G₁₀) = 4`), `G₂₆` (`39/11`), `G₂₃` (`25/7`), 3-layer ablation `7/2 < 32/9 < 311/86` on inward `G_{FU,57}` vs outward `G_{FU,57}^{out}` (`32/9`), and `G_{AS29,69}` (`202/55`). * **Theorem 4 (Spindle collapse barriers & torus quotients):** Multi-spindles `χ_f(M^(m)) = 7/2` for `m ≥ 1`, geometric `M^(2)₁₀`; every finite lattice core with all caps on diamond steps admits a fractional coloring of weight `7/2`, with equality when one capped pair and two core vertices realize the five unit edges of `C54`; `C56`–`C57` extend the `(7 : 2)`-coloring invariant through each finite iteration; mod-3 torus `15/4`; exact mod-4 (`4`, universal even 4-coloring for arbitrary caps) and mod-5 (`25/7`, all-diamond caps) torus theorems; all-diamond caps give weight `≤ 7/2` when `6 ∣ m` (with matching lower bound `≥ 7/2` from `C64` whenever `m ≥ 3` and at least one diamond cap is present); odd-multiple-of-3 all-diamond fractional cover `(7m² + 18m - 9) / (2m² + 4m - 2)`; and general clique-cutset `(k : b)`-fold gluing. Generated and checked by AI systems. -/
@[expose] public section
namespace HadwigerNelson
open Finset
/-! ## Core Specification Definitions (Verbatim from `HadwigerNelson.Basic`) -/
section IndependentSets
variable {V W : Type*}
def IsIndepSet (G : SimpleGraph V) (I : Finset V) : Prop :=
  ∀ ⦃u⦄, u ∈ I → ∀ ⦃v⦄, v ∈ I → ¬ G.Adj u v
end IndependentSets
section FractionalColoring
variable {V W : Type*}
structure FractionalColoring [DecidableEq V] (G : SimpleGraph V) where
  numSets : ℕ
  sets : Fin numSets → Finset V
  weight : Fin numSets → ℚ
  nonneg : ∀ i, 0 ≤ weight i
  indep : ∀ i, IsIndepSet G (sets i)
  covers : ∀ v : V, 1 ≤ ∑ i : Fin numSets, if v ∈ sets i then weight i else 0
def FractionalColoring.totalWeight [DecidableEq V] {G : SimpleGraph V}
    (fc : FractionalColoring G) : ℚ :=
  ∑ i : Fin fc.numSets, fc.weight i
structure FractionalClique (G : SimpleGraph V) where
  y : V → ℚ
  nonneg : ∀ v, 0 ≤ y v
  indep_le : ∀ I : Finset V, IsIndepSet G I → ∑ v ∈ I, y v ≤ 1
def FractionalClique.totalWeight [Fintype V] {G : SimpleGraph V} (dq : FractionalClique G) : ℚ :=
  ∑ v : V, dq.y v
def HasFractionalChromaticNumber [DecidableEq V] (G : SimpleGraph V) (q : ℚ) : Prop :=
  (∃ fc : FractionalColoring G, fc.totalWeight = q) ∧
  (∀ fc : FractionalColoring G, q ≤ fc.totalWeight)
end FractionalColoring
section UnitDistance
def sqDist {K : Type*} [CommRing K] (p q : K × K) : K :=
  (p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2
def IsUnitDistanceEmbedding {V K : Type*} [CommRing K]
    (G : SimpleGraph V) (pts : V → K × K) : Prop :=
  Function.Injective pts ∧ ∀ ⦃u v : V⦄, G.Adj u v → sqDist (pts u) (pts v) = 1
def IsInducedUnitDistanceEmbedding {V K : Type*} [CommRing K]
    (G : SimpleGraph V) (pts : V → K × K) : Prop :=
  Function.Injective pts ∧ ∀ ⦃u v : V⦄, u ≠ v → (G.Adj u v ↔ sqDist (pts u) (pts v) = 1)
def edgeListAdjBool (edges : List (Nat × Nat)) (u v : Nat) : Bool :=
  if u == v then false
  else edges.any fun e => (e.1 == u && e.2 == v) || (e.1 == v && e.2 == u)
end UnitDistance
/-! ## Forbidden Subgraphs, Lattice Steps, and Adjacency Helpers -/
def adjListBool (nbrs : Nat → List Nat) (u v : Nat) : Bool :=
  (nbrs u).contains v
def K4Free {V : Type*} (G : SimpleGraph V) : Prop :=
  ∀ a b c d : V, ¬ (G.Adj a b ∧ G.Adj a c ∧ G.Adj a d ∧ G.Adj b c ∧ G.Adj b d ∧ G.Adj c d)
def K23Free {V : Type*} (G : SimpleGraph V) : Prop :=
  ∀ p q r₁ r₂ r₃ : V, p ≠ q → r₁ ≠ r₂ → r₁ ≠ r₃ → r₂ ≠ r₃ →
    ¬ (G.Adj p r₁ ∧ G.Adj p r₂ ∧ G.Adj p r₃ ∧ G.Adj q r₁ ∧ G.Adj q r₂ ∧ G.Adj q r₃)
def W5Free {V : Type*} (G : SimpleGraph V) : Prop :=
  ∀ hub : V, ∀ rim : Fin 5 → V,
    Function.Injective rim →
    ¬ ((∀ i : Fin 5, G.Adj hub (rim i)) ∧ (∀ i : Fin 5, G.Adj (rim i) (rim (i + 1))))
abbrev MultiSpindleVert (m : ℕ) := Fin 4 ⊕ (Fin m × Fin 3)
def multiSpindleAdj (m : ℕ) : MultiSpindleVert m → MultiSpindleVert m → Prop
  | .inl i, .inl j => i ≠ j ∧ ¬ ((i = 0 ∧ j = 3) ∨ (i = 3 ∧ j = 0))
  | .inl i, .inr (_, t) => (i = 0 ∧ (t = 0 ∨ t = 1)) ∨ (i = 3 ∧ t = 2)
  | .inr (_, t), .inl i => (i = 0 ∧ (t = 0 ∨ t = 1)) ∨ (i = 3 ∧ t = 2)
  | .inr (j₁, t₁), .inr (j₂, t₂) => j₁ = j₂ ∧ t₁ ≠ t₂
def isTriUnitStep (d : ℤ × ℤ) : Prop :=
  d.1 ^ 2 + d.1 * d.2 + d.2 ^ 2 = 1
def isTriDiamondStep (d : ℤ × ℤ) : Prop :=
  d.1 ^ 2 + d.1 * d.2 + d.2 ^ 2 = 3
abbrev SCombVert (n k : ℕ) := Fin n ⊕ (Fin k × Fin 3)
def scombAdj {n k : ℕ} (core : Fin n → ℤ × ℤ) (caps : Fin k → Fin n × Fin n) :
    SCombVert n k → SCombVert n k → Prop
  | .inl u, .inl v => isTriUnitStep (core u - core v)
  | .inl u, .inr (j, t) =>
      (u = (caps j).1 ∧ (t = 0 ∨ t = 1)) ∨ (u = (caps j).2 ∧ t = 2)
  | .inr (j, t), .inl u =>
      (u = (caps j).1 ∧ (t = 0 ∨ t = 1)) ∨ (u = (caps j).2 ∧ t = 2)
  | .inr (j₁, t₁), .inr (j₂, t₂) => j₁ = j₂ ∧ t₁ ≠ t₂
def spindleExtendAdj {V : Type*} (G : SimpleGraph V) {k : ℕ} (caps : Fin k → V × V) :
    (V ⊕ (Fin k × Fin 3)) → (V ⊕ (Fin k × Fin 3)) → Prop
  | .inl u, .inl v => G.Adj u v
  | .inl u, .inr (j, t) =>
      (u = (caps j).1 ∧ (t = 0 ∨ t = 1)) ∨ (u = (caps j).2 ∧ t = 2)
  | .inr (j, t), .inl u =>
      (u = (caps j).1 ∧ (t = 0 ∨ t = 1)) ∨ (u = (caps j).2 ∧ t = 2)
  | .inr (j₁, t₁), .inr (j₂, t₂) => j₁ = j₂ ∧ t₁ ≠ t₂
def SpindleExtend {V : Type*} (G : SimpleGraph V) {k : ℕ} (caps : Fin k → V × V) :
    SimpleGraph (V ⊕ (Fin k × Fin 3)) :=
  SimpleGraph.fromRel (spindleExtendAdj G caps)
def HasSevenTwoColoring {V : Type*} (G : SimpleGraph V) (col : V → Finset (Fin 7)) : Prop :=
  (∀ v : V, (col v).card = 2) ∧ (∀ ⦃u v : V⦄, G.Adj u v → Disjoint (col u) (col v))
def TriLatticeCoreGraph {n : ℕ} (core : Fin n → ℤ × ℤ) : SimpleGraph (Fin n) :=
  SimpleGraph.fromRel (fun u v => isTriUnitStep (core u - core v))
def isTorusUnitStep (m : ℕ) (p q : Fin m × Fin m) : Prop :=
  ((p.1.val + 1) % m = q.1.val ∧ p.2.val = q.2.val) ∨
  ((q.1.val + 1) % m = p.1.val ∧ p.2.val = q.2.val) ∨
  (p.1.val = q.1.val ∧ (p.2.val + 1) % m = q.2.val) ∨
  (p.1.val = q.1.val ∧ (q.2.val + 1) % m = p.2.val) ∨
  ((p.1.val + 1) % m = q.1.val ∧ (q.2.val + 1) % m = p.2.val) ∨
  ((q.1.val + 1) % m = p.1.val ∧ (p.2.val + 1) % m = q.2.val)
def isTorusDiamondStep (m : ℕ) (p q : Fin m × Fin m) : Prop :=
  ((p.1.val + 1) % m = q.1.val ∧ (p.2.val + 1) % m = q.2.val) ∨
  ((q.1.val + 1) % m = p.1.val ∧ (q.2.val + 1) % m = p.2.val) ∨
  ((q.1.val + 1) % m = p.1.val ∧ (p.2.val + 2) % m = q.2.val) ∨
  ((p.1.val + 1) % m = q.1.val ∧ (q.2.val + 2) % m = p.2.val) ∨
  ((p.1.val + 2) % m = q.1.val ∧ (q.2.val + 1) % m = p.2.val) ∨
  ((q.1.val + 2) % m = p.1.val ∧ (p.2.val + 1) % m = q.2.val)
def SCombTorusGraph (m k : ℕ) (caps : Fin k → (Fin m × Fin m) × (Fin m × Fin m)) :
    SimpleGraph ((Fin m × Fin m) ⊕ (Fin k × Fin 3)) :=
  SpindleExtend (SimpleGraph.fromRel (isTorusUnitStep m)) caps
/-! ## Concrete Edge-List and Adjacency-List Graph Data -/
def k3Edges : List (Nat × Nat) := [(0, 1), (0, 2), (1, 2)]
def cycle5Edges : List (Nat × Nat) :=
  [(0, 1), (1, 2), (2, 3), (3, 4), (0, 4)]
def moserEdges : List (Nat × Nat) :=
  [(0, 1), (0, 2), (0, 4), (0, 5), (1, 2), (1, 3), (2, 3), (3, 6), (4, 5), (4, 6), (5, 6)]
def golombEdges : List (Nat × Nat) :=
  [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (1, 2), (1, 6), (1, 7),
   (2, 3), (3, 4), (3, 8), (4, 5), (5, 6), (5, 9), (7, 8), (7, 9), (8, 9)]
def geomM2Edges : List (Nat × Nat) :=
  [(0, 1), (0, 2), (0, 4), (0, 5), (0, 7), (0, 8), (1, 2), (1, 3), (2, 3),
   (3, 6), (3, 9), (4, 5), (4, 6), (5, 6), (7, 8), (7, 9), (8, 9)]
def mrvzG27Edges : List (Nat × Nat) :=
  [(0, 6), (1, 3), (1, 9), (2, 3), (3, 5), (3, 13), (4, 5), (4, 6), (4, 8), (4, 12),
   (4, 15), (4, 16), (4, 20), (5, 6), (5, 13), (5, 21), (6, 10), (6, 17), (7, 8), (8, 9),
   (8, 11), (8, 15), (8, 18), (8, 23), (9, 13), (9, 24), (11, 13), (11, 23), (12, 13),
   (12, 15), (13, 24), (13, 26), (14, 15), (14, 25), (16, 17), (16, 18), (16, 20), (18, 23),
   (19, 20), (19, 21), (20, 21), (20, 23), (21, 26), (22, 23), (22, 24), (23, 24), (23, 25),
   (24, 25), (24, 26)]
def g8StarEdges : List (Nat × Nat) :=
  [(0, 2), (0, 3), (0, 5), (0, 6), (1, 3), (1, 4), (1, 6), (1, 7),
   (2, 4), (2, 5), (2, 7), (3, 5), (3, 6), (4, 6), (4, 7), (5, 7)]
def g9StarEdges : List (Nat × Nat) :=
  [(0, 3), (0, 4), (0, 6), (0, 7), (1, 4), (1, 5), (1, 6), (1, 8), (2, 5),
   (2, 7), (2, 8), (3, 7), (3, 8), (4, 6), (4, 7), (5, 6), (5, 8), (7, 8)]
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
def torusMod3Nbrs : Nat → List Nat
  | 0 => [1, 2, 3, 5, 6, 7, 9, 10, 12, 13, 15, 16, 50, 53, 83]
  | 1 => [0, 2, 3, 4, 7, 8, 18, 19, 21, 22, 24, 25, 59, 62, 65]
  | 2 => [0, 1, 4, 5, 6, 8, 27, 28, 30, 31, 33, 34, 41, 44, 74]
  | 3 => [0, 1, 4, 5, 6, 8, 29, 36, 37, 39, 40, 42, 43, 77, 80]
  | 4 => [1, 2, 3, 5, 6, 7, 11, 45, 46, 48, 49, 51, 52, 86, 89]
  | 5 => [0, 2, 3, 4, 7, 8, 20, 54, 55, 57, 58, 60, 61, 68, 71]
  | 6 => [0, 2, 3, 4, 7, 8, 23, 26, 56, 63, 64, 66, 67, 69, 70]
  | 7 => [0, 1, 4, 5, 6, 8, 32, 35, 38, 72, 73, 75, 76, 78, 79]
  | 8 => [1, 2, 3, 5, 6, 7, 14, 17, 47, 81, 82, 84, 85, 87, 88]
  | 9 => [0, 10, 11] | 10 => [0, 9, 11] | 11 => [4, 9, 10]
  | 12 => [0, 13, 14] | 13 => [0, 12, 14] | 14 => [8, 12, 13]
  | 15 => [0, 16, 17] | 16 => [0, 15, 17] | 17 => [8, 15, 16]
  | 18 => [1, 19, 20] | 19 => [1, 18, 20] | 20 => [5, 18, 19]
  | 21 => [1, 22, 23] | 22 => [1, 21, 23] | 23 => [6, 21, 22]
  | 24 => [1, 25, 26] | 25 => [1, 24, 26] | 26 => [6, 24, 25]
  | 27 => [2, 28, 29] | 28 => [2, 27, 29] | 29 => [3, 27, 28]
  | 30 => [2, 31, 32] | 31 => [2, 30, 32] | 32 => [7, 30, 31]
  | 33 => [2, 34, 35] | 34 => [2, 33, 35] | 35 => [7, 33, 34]
  | 36 => [3, 37, 38] | 37 => [3, 36, 38] | 38 => [7, 36, 37]
  | 39 => [3, 40, 41] | 40 => [3, 39, 41] | 41 => [2, 39, 40]
  | 42 => [3, 43, 44] | 43 => [3, 42, 44] | 44 => [2, 42, 43]
  | 45 => [4, 46, 47] | 46 => [4, 45, 47] | 47 => [8, 45, 46]
  | 48 => [4, 49, 50] | 49 => [4, 48, 50] | 50 => [0, 48, 49]
  | 51 => [4, 52, 53] | 52 => [4, 51, 53] | 53 => [0, 51, 52]
  | 54 => [5, 55, 56] | 55 => [5, 54, 56] | 56 => [6, 54, 55]
  | 57 => [5, 58, 59] | 58 => [5, 57, 59] | 59 => [1, 57, 58]
  | 60 => [5, 61, 62] | 61 => [5, 60, 62] | 62 => [1, 60, 61]
  | 63 => [6, 64, 65] | 64 => [6, 63, 65] | 65 => [1, 63, 64]
  | 66 => [6, 67, 68] | 67 => [6, 66, 68] | 68 => [5, 66, 67]
  | 69 => [6, 70, 71] | 70 => [6, 69, 71] | 71 => [5, 69, 70]
  | 72 => [7, 73, 74] | 73 => [7, 72, 74] | 74 => [2, 72, 73]
  | 75 => [7, 76, 77] | 76 => [7, 75, 77] | 77 => [3, 75, 76]
  | 78 => [7, 79, 80] | 79 => [7, 78, 80] | 80 => [3, 78, 79]
  | 81 => [8, 82, 83] | 82 => [8, 81, 83] | 83 => [0, 81, 82]
  | 84 => [8, 85, 86] | 85 => [8, 84, 86] | 86 => [4, 84, 85]
  | 87 => [8, 88, 89] | 88 => [8, 87, 89] | 89 => [4, 87, 88]
  | _ => []
/-! ## Tactic-Free Specification Wrappers (Verbatim from `HadwigerNelson.PalomarDefs`) -/
def zmodSqNorm (p : ℕ) (u : ZMod p × ZMod p) : ZMod p :=
  u.1 ^ 2 + u.2 ^ 2
def UDPrimeGraph (p : ℕ) : SimpleGraph (ZMod p × ZMod p) :=
  SimpleGraph.fromRel fun u v => zmodSqNorm p (u - v) = 1
def mod49QuotProj (d : Option (ZMod 7)) (p : ZMod 49 × ZMod 49) : ZMod 49 × ZMod 7 :=
  match d with
  | none => (p.2, ZMod.castHom (⟨7, rfl⟩ : 7 ∣ 49) (ZMod 7) p.1)
  | some a => (p.1 - (a.val : ZMod 49) * p.2, ZMod.castHom (⟨7, rfl⟩ : 7 ∣ 49) (ZMod 7) p.2)
def mod49QuotToMod7 (d : Option (ZMod 7)) (u : ZMod 49 × ZMod 7) : ZMod 7 × ZMod 7 :=
  match d with
  | none => (u.2, ZMod.castHom (⟨7, rfl⟩ : 7 ∣ 49) (ZMod 7) u.1)
  | some a => (ZMod.castHom (⟨7, rfl⟩ : 7 ∣ 49) (ZMod 7) u.1 + a * u.2, u.2)
def Mod49QuotGraph (d : Option (ZMod 7)) : SimpleGraph (ZMod 49 × ZMod 7) :=
  SimpleGraph.fromRel fun u v =>
    ∃ w : ZMod 49 × ZMod 49, zmodSqNorm 49 w = 1 ∧ mod49QuotProj d w = u - v
def quadSqDist (D : ℤ) (p q : (ℚ × ℚ) × (ℚ × ℚ)) : ℚ × ℚ :=
  let dx0 := p.1.1 - q.1.1
  let dx1 := p.1.2 - q.1.2
  let dy0 := p.2.1 - q.2.1
  let dy1 := p.2.2 - q.2.2
  (dx0 ^ 2 + (D : ℚ) * dx1 ^ 2 + dy0 ^ 2 + (D : ℚ) * dy1 ^ 2,
   2 * (dx0 * dx1 + dy0 * dy1))
def biquadSq (x : ℚ × ℚ × ℚ × ℚ) : ℚ × ℚ × ℚ × ℚ :=
  let (a, b, c, d) := x
  (a * a + 3 * b * b + 11 * c * c + 33 * d * d,
   2 * (a * b + 11 * c * d),
   2 * (a * c + 3 * b * d),
   2 * (a * d + b * c))
def biquadSub (x y : ℚ × ℚ × ℚ × ℚ) : ℚ × ℚ × ℚ × ℚ :=
  (x.1 - y.1, x.2.1 - y.2.1, x.2.2.1 - y.2.2.1, x.2.2.2 - y.2.2.2)
def biquadAdd (x y : ℚ × ℚ × ℚ × ℚ) : ℚ × ℚ × ℚ × ℚ :=
  (x.1 + y.1, x.2.1 + y.2.1, x.2.2.1 + y.2.2.1, x.2.2.2 + y.2.2.2)
def biquadSqDist (p q : (ℚ × ℚ × ℚ × ℚ) × (ℚ × ℚ × ℚ × ℚ)) : ℚ × ℚ × ℚ × ℚ :=
  biquadAdd (biquadSq (biquadSub p.1 q.1)) (biquadSq (biquadSub p.2 q.2))
def InQuadField (D : ℤ) (x : ℝ) : Prop :=
  ∃ a b : ℚ, x = (a : ℝ) + (b : ℝ) * Real.sqrt (D : ℝ)
def InBiquadField (x : ℝ) : Prop :=
  ∃ a b c d : ℚ,
    x = (a : ℝ) + (b : ℝ) * Real.sqrt 3 + (c : ℝ) * Real.sqrt 11 +
      (d : ℝ) * (Real.sqrt 3 * Real.sqrt 11)
def EdgeListGraph (n : ℕ) (edges : List (Nat × Nat)) : SimpleGraph (Fin n) :=
  SimpleGraph.fromRel fun u v => edgeListAdjBool edges u.val v.val = true
def AdjListGraph (n : ℕ) (nbrs : Nat → List Nat) : SimpleGraph (Fin n) :=
  SimpleGraph.fromRel fun u v => adjListBool nbrs u.val v.val = true
def MultiSpindleSpec (m : ℕ) : SimpleGraph (MultiSpindleVert m) :=
  SimpleGraph.fromRel (multiSpindleAdj m)
def SCombSpec {n k : ℕ} (core : Fin n → ℤ × ℤ) (caps : Fin k → Fin n × Fin n) :
    SimpleGraph (SCombVert n k) :=
  SimpleGraph.fromRel (scombAdj core caps)
abbrev K3GraphSpec : SimpleGraph (Fin 3) := EdgeListGraph 3 k3Edges
abbrev Cycle5GraphSpec : SimpleGraph (Fin 5) := EdgeListGraph 5 cycle5Edges
abbrev MoserSpindleSpec : SimpleGraph (Fin 7) := EdgeListGraph 7 moserEdges
abbrev GolombG10Spec : SimpleGraph (Fin 10) := EdgeListGraph 10 golombEdges
abbrev GeomM2Spec : SimpleGraph (Fin 10) := EdgeListGraph 10 geomM2Edges
abbrev MRVZG27Spec : SimpleGraph (Fin 27) := EdgeListGraph 27 mrvzG27Edges
abbrev G8StarSpec : SimpleGraph (Fin 8) := EdgeListGraph 8 g8StarEdges
abbrev G9StarSpec : SimpleGraph (Fin 9) := EdgeListGraph 9 g9StarEdges
abbrev G26Spec : SimpleGraph (Fin 26) := AdjListGraph 26 g26Nbrs
abbrev G23Spec : SimpleGraph (Fin 23) := AdjListGraph 23 g23Nbrs
abbrev G_FU57_combSpec : SimpleGraph (Fin 57) := AdjListGraph 57 fu57CombNbrs
abbrev G_FU57_parSpec : SimpleGraph (Fin 57) := AdjListGraph 57 fu57ParNbrs
abbrev G_FU57Spec : SimpleGraph (Fin 57) := AdjListGraph 57 fu57FullNbrs
abbrev G_FU57_outSpec : SimpleGraph (Fin 57) := AdjListGraph 57 fu57OutNbrs
abbrev G_AS29_69Spec : SimpleGraph (Fin 69) := AdjListGraph 69 g69Nbrs
abbrev SCombTorusMod3Spec : SimpleGraph (Fin 90) := AdjListGraph 90 torusMod3Nbrs
/-! ## Compared Theorems (73 Compared Results) -/
section FoundationsColoring
variable {V W : Type*}
/-- **Unconditional Weak LP Duality** for the fractional chromatic number over `ℚ`: for every finite simple graph `G`, every dual fractional clique weight is at most every primal fractional coloring weight. -/
theorem fractional_weak_duality [Fintype V] [DecidableEq V] {G : SimpleGraph V} (fc : FractionalColoring G) (dq : FractionalClique G) : dq.totalWeight ≤ fc.totalWeight := by sorry
theorem hasFractionalChromaticNumber_of_primal_dual [Fintype V] [DecidableEq V] {G : SimpleGraph V} {q : ℚ} (fc : FractionalColoring G) (hfc : fc.totalWeight = q) (dq : FractionalClique G) (hdq : dq.totalWeight = q) : HasFractionalChromaticNumber G q := by sorry
theorem hasFractionalChromaticNumber_unique [DecidableEq V] {G : SimpleGraph V} {q₁ q₂ : ℚ} (h₁ : HasFractionalChromaticNumber G q₁) (h₂ : HasFractionalChromaticNumber G q₂) : q₁ = q₂ := by sorry
end FoundationsColoring
section FoundationsDeg2
variable {V : Type*} [DecidableEq V]
/-- **Lemma 2.2 (Degree-2 Deletion Invariance Above 3):** Let `G` be a finite simple graph containing a vertex `v₀` with `deg_G(v₀) ≤ 2`. If `G - v₀` (`G.induce {v | v ≠ v₀}`) admits a fractional coloring of weight `W`, then `G` admits a fractional coloring of weight `max 3 W`. -/
theorem degree_two_deletion_invariance [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (v₀ : V) (hdeg : G.degree v₀ ≤ 2) (fc : FractionalColoring (G.induce {v : V | v ≠ v₀})) : ∃ fc' : FractionalColoring G, fc'.totalWeight = max 3 fc.totalWeight := by sorry
end FoundationsDeg2
/-- Given an additive subgroup `S ≤ A` and an additive homomorphism `φ : S →+ H`, there exists a global map `Φ : A → H` whose difference on any `S`-related pair `x - y ∈ S` equals `φ(x - y)`. If every unit-edge displacement belongs to `S` and `φ` sends each such displacement to a nonzero color difference, the resulting `Φ` is a proper coloring of the full unit-distance graph. -/
theorem exists_coset_shift_map {A H : Type*} [AddCommGroup A] [AddCommGroup H] (S : AddSubgroup A) (φ : S →+ H) : ∃ Φ : A → H, ∀ (x y : A) (h : x - y ∈ S), Φ x - Φ y = φ ⟨x - y, h⟩ := by sorry
/-- Global 2-coloring of the infinite rational plane `UD(ℚ²)`. -/
theorem q_plane_two_colorable : ∃ c : (ℚ × ℚ) → Fin 2, ∀ p q : ℚ × ℚ, sqDist p q = 1 → c p ≠ c q := by sorry
/-- Global 2-coloring of the quadratic plane `ℚ(√33)²`. -/
theorem q_sqrt33_plane_two_colorable_spec : ∃ c : ((ℚ × ℚ) × (ℚ × ℚ)) → Fin 2, ∀ p q : (ℚ × ℚ) × (ℚ × ℚ), quadSqDist 33 p q = (1, 0) → c p ≠ c q := by sorry
/-- Global 3-coloring of the quadratic plane `ℚ(√3)²`. -/
theorem q_sqrt3_plane_three_colorable_spec : ∃ c : ((ℚ × ℚ) × (ℚ × ℚ)) → Fin 3, ∀ p q : (ℚ × ℚ) × (ℚ × ℚ), quadSqDist 3 p q = (1, 0) → c p ≠ c q := by sorry
/-- Global 4-coloring of the biquadratic plane `K² = ℚ(√3, √11)²`. -/
theorem k_plane_four_colorable_spec : ∃ c : ((ℚ × ℚ × ℚ × ℚ) × (ℚ × ℚ × ℚ × ℚ)) → Fin 4, ∀ p q : (ℚ × ℚ × ℚ × ℚ) × (ℚ × ℚ × ℚ × ℚ), biquadSqDist p q = (1, 0, 0, 0) → c p ≠ c q := by sorry
/-- Induced planar unit-distance embedding of the 27-vertex, 49-edge Moser-lattice graph `G₂₇` in `K² ⊂ ℝ²`. -/
theorem mrvzG27_induced_in_biquad_real : ∃ pts : Fin 27 → ℝ × ℝ, (∀ v : Fin 27, InBiquadField (pts v).1 ∧ InBiquadField (pts v).2) ∧ IsInducedUnitDistanceEmbedding MRVZG27Spec pts := by sorry
/-- Ordinary chromatic and fractional chromatic numbers of the 27-vertex graph `G₂₇`: `χ = χ_f = 3`. -/
theorem mrvzG27_three_colorable_and_chi_f_three : (∃ c : Fin 27 → Fin 3, ∀ u v : Fin 27, MRVZG27Spec.Adj u v → c u ≠ c v) ∧ HasFractionalChromaticNumber MRVZG27Spec 3 := by sorry
/-- `UD(𝔽₇²)` (`49` vertices) is 8-regular, vertex-transitive, and triangle-free. -/
theorem ud7_regular_and_vertex_transitive : (∀ u : ZMod 7 × ZMod 7, ∃ S : Finset (ZMod 7 × ZMod 7), S.card = 8 ∧ ∀ v, v ∈ S ↔ (UDPrimeGraph 7).Adj u v) ∧ (∀ u v : ZMod 7 × ZMod 7, ∃ φ : UDPrimeGraph 7 ≃g UDPrimeGraph 7, φ u = v) ∧ (∀ u v w : ZMod 7 × ZMod 7, (UDPrimeGraph 7).Adj u v → (UDPrimeGraph 7).Adj v w → ¬ (UDPrimeGraph 7).Adj u w) := by sorry
/-- Every independent set of `UD(𝔽₇²)` has cardinality at most `14`. -/
theorem ud7_alpha_le_14_spec (I : Finset (ZMod 7 × ZMod 7)) (hI : IsIndepSet (UDPrimeGraph 7) I) : I.card ≤ 14 := by sorry
/-- Exact fractional chromatic number `χ_f(UD(𝔽₇²)) = 7 / 2`. -/
theorem ud7_chi_f_exact_spec : HasFractionalChromaticNumber (UDPrimeGraph 7) (7 / 2) := by sorry
/-- When `7 ∣ t² - d` and `7 ∤ t`, there exists a map from the coefficient plane `((ℚ × ℚ) × (ℚ × ℚ))` to `UD(𝔽₇²)` preserving unit edges (`quadSqDist d p q = (1, 0)`). -/
theorem q_sqrt_d_plane_hom_ud7_spec (d t : ℤ) (hdiv : (7 : ℤ) ∣ t ^ 2 - d) (hndiv : ¬ (7 : ℤ) ∣ t) : ∃ Φ : ((ℚ × ℚ) × (ℚ × ℚ)) → (ZMod 7 × ZMod 7), ∀ p q : (ℚ × ℚ) × (ℚ × ℚ), quadSqDist d p q = (1, 0) → (UDPrimeGraph 7).Adj (Φ p) (Φ q) := by sorry
/-- When `7 ∣ t² - d` and `7 ∤ t`, every finite graph with an injective `quadSqDist d` edge-preserving placement in `((ℚ × ℚ) × (ℚ × ℚ))` admits a fractional coloring of weight `7 / 2`. -/
theorem q_sqrt_d_udg_chi_f_le_seven_halves_spec {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} (d t : ℤ) (hdiv : (7 : ℤ) ∣ t ^ 2 - d) (hndiv : ¬ (7 : ℤ) ∣ t) (pts : V → (ℚ × ℚ) × (ℚ × ℚ)) (hinj : Function.Injective pts) (hedge : ∀ ⦃u v : V⦄, G.Adj u v → quadSqDist d (pts u) (pts v) = (1, 0)) : ∃ fc : FractionalColoring G, fc.totalWeight = 7 / 2 := by sorry
/-- Every finite graph with an injective `quadSqDist 11` edge-preserving placement in `((ℚ × ℚ) × (ℚ × ℚ))` admits a fractional coloring of weight `7 / 2`. -/
theorem q_sqrt11_udg_chi_f_le_seven_halves_spec {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} (pts : V → (ℚ × ℚ) × (ℚ × ℚ)) (hinj : Function.Injective pts) (hedge : ∀ ⦃u v : V⦄, G.Adj u v → quadSqDist 11 (pts u) (pts v) = (1, 0)) : ∃ fc : FractionalColoring G, fc.totalWeight = 7 / 2 := by sorry
/-- `UD(ℚ(√11)²)` is unconditionally triangle-free (odd girth at least `5`). -/
theorem no_unit_triangle_in_Q_sqrt11_spec (p q r : (ℚ × ℚ) × (ℚ × ℚ)) (hpq : quadSqDist 11 p q = (1, 0)) (hpr : quadSqDist 11 p r = (1, 0)) : quadSqDist 11 q r ≠ (1, 0) := by sorry
/-- Existence of induced unit 5-cycle `C₅` placements in the `ℚ(√11)²` coefficient plane and in `ℝ²` with `InQuadField 11` coordinates (constructed in the proof with denominator `10`). -/
theorem unit_C5_in_Q_sqrt11_and_real : (∃ pts : Fin 5 → (ℚ × ℚ) × (ℚ × ℚ), Function.Injective pts ∧ ∀ ⦃u v : Fin 5⦄, u ≠ v → (Cycle5GraphSpec.Adj u v ↔ quadSqDist 11 (pts u) (pts v) = (1, 0))) ∧ (∃ pts : Fin 5 → ℝ × ℝ, (∀ v : Fin 5, InQuadField 11 (pts v).1 ∧ InQuadField 11 (pts v).2) ∧ IsInducedUnitDistanceEmbedding Cycle5GraphSpec pts) := by sorry
/-- Exact fractional chromatic number `χ_f(C₅) = 5 / 2`. -/
theorem cycle5_chi_f_exact_spec : HasFractionalChromaticNumber Cycle5GraphSpec (5 / 2) := by sorry
/-- `UD(𝔽₃²)` (`9` vertices) is 4-regular, vertex-transitive, and has exact `χ_f(UD(𝔽₃²)) = 3`. -/
theorem ud3_chi_f_exact_spec : (∀ u : ZMod 3 × ZMod 3, ∃ S : Finset (ZMod 3 × ZMod 3), S.card = 4 ∧ ∀ v, v ∈ S ↔ (UDPrimeGraph 3).Adj u v) ∧ (∀ u v : ZMod 3 × ZMod 3, ∃ φ : UDPrimeGraph 3 ≃g UDPrimeGraph 3, φ u = v) ∧ HasFractionalChromaticNumber (UDPrimeGraph 3) 3 := by sorry
/-- `UD(𝔽₁₁²)` (`121` vertices): 12-regular, vertex-transitive, independence bound `α ≤ 34` (`χ_f ≥ 121 / 34 > 7 / 2`), and existence of a 28-vertex independent set (proved via an `SO₂(𝔽₁₁)` Cauchy–Schwarz argument). -/
theorem ud11_alpha_le_34_and_witness_28 : (∀ u : ZMod 11 × ZMod 11, ∃ S : Finset (ZMod 11 × ZMod 11), S.card = 12 ∧ ∀ v, v ∈ S ↔ (UDPrimeGraph 11).Adj u v) ∧ (∀ u v : ZMod 11 × ZMod 11, ∃ φ : UDPrimeGraph 11 ≃g UDPrimeGraph 11, φ u = v) ∧ (∀ I : Finset (ZMod 11 × ZMod 11), IsIndepSet (UDPrimeGraph 11) I → I.card ≤ 34) ∧ (∀ fc : FractionalColoring (UDPrimeGraph 11), (121 : ℚ) / 34 ≤ fc.totalWeight) ∧ ((7 : ℚ) / 2 < 121 / 34) ∧ (∃ I : Finset (ZMod 11 × ZMod 11), IsIndepSet (UDPrimeGraph 11) I ∧ I.card = 28) := by sorry
/-- `UD(𝔽₁₉²)` (`361` vertices) is 20-regular and vertex-transitive. -/
theorem ud19_regular_and_vertex_transitive : (∀ u : ZMod 19 × ZMod 19, ∃ S : Finset (ZMod 19 × ZMod 19), S.card = 20 ∧ ∀ v, v ∈ S ↔ (UDPrimeGraph 19).Adj u v) ∧ (∀ u v : ZMod 19 × ZMod 19, ∃ φ : UDPrimeGraph 19 ≃g UDPrimeGraph 19, φ u = v) := by sorry
/-- Independence bound `α(UD(𝔽₁₉²)) ≤ 99` (proved via an `SO₂(𝔽₁₉)` Cauchy–Schwarz argument). -/
theorem ud19_alpha_le_99_spec (I : Finset (ZMod 19 × ZMod 19)) (hI : IsIndepSet (UDPrimeGraph 19) I) : I.card ≤ 99 := by sorry
/-- Every fractional coloring of `UD(𝔽₁₉²)` has total weight at least `361 / 99 > 7 / 2`. -/
theorem ud19_chi_f_ge_361_99_spec (fc : FractionalColoring (UDPrimeGraph 19)) : (361 : ℚ) / 99 ≤ fc.totalWeight ∧ (7 : ℚ) / 2 < 361 / 99 := by sorry
/-- `UD(𝔽₂₃²)` (`529` vertices): 24-regular, vertex-transitive, `α ≤ 131`, and `χ_f ≥ 529 / 131 > 4` (proved via an `SO₂(𝔽₂₃)` Cauchy–Schwarz argument). -/
theorem ud23_alpha_le_131_and_gt_four : (∀ u : ZMod 23 × ZMod 23, ∃ S : Finset (ZMod 23 × ZMod 23), S.card = 24 ∧ ∀ v, v ∈ S ↔ (UDPrimeGraph 23).Adj u v) ∧ (∀ u v : ZMod 23 × ZMod 23, ∃ φ : UDPrimeGraph 23 ≃g UDPrimeGraph 23, φ u = v) ∧ (∀ I : Finset (ZMod 23 × ZMod 23), IsIndepSet (UDPrimeGraph 23) I → I.card ≤ 131) ∧ (∀ fc : FractionalColoring (UDPrimeGraph 23), (529 : ℚ) / 131 ≤ fc.totalWeight) ∧ ((4 : ℚ) < 529 / 131) := by sorry
/-- `UD(𝔽₃₁²)` (`961` vertices): 32-regular, vertex-transitive, `α ≤ 240`, and `χ_f ≥ 961 / 240 > 4` (proved via an `SO₂(𝔽₃₁)` Cauchy–Schwarz argument). -/
theorem ud31_alpha_le_240_and_gt_four : (∀ u : ZMod 31 × ZMod 31, ∃ S : Finset (ZMod 31 × ZMod 31), S.card = 32 ∧ ∀ v, v ∈ S ↔ (UDPrimeGraph 31).Adj u v) ∧ (∀ u v : ZMod 31 × ZMod 31, ∃ φ : UDPrimeGraph 31 ≃g UDPrimeGraph 31, φ u = v) ∧ (∀ I : Finset (ZMod 31 × ZMod 31), IsIndepSet (UDPrimeGraph 31) I → I.card ≤ 240) ∧ (∀ fc : FractionalColoring (UDPrimeGraph 31), (961 : ℚ) / 240 ≤ fc.totalWeight) ∧ ((4 : ℚ) < 961 / 240) := by sorry
/-- Integer equivalence for the Weil–Hoffman threshold: `(p + 1)^2 > 36 p` for every `p ≥ 34`. -/
theorem weil_hoffman_int_threshold (p : ℕ) (hp : 34 ≤ p) : 36 * p < (p + 1) ^ 2 := by sorry
/-- Real Weil–Hoffman ratio bound threshold: for every `p ≥ 34`, `1 + (p + 1) / (2 √p) > 4`. -/
theorem weil_hoffman_exceeds_four (p : ℕ) (hp : 34 ≤ p) : (4 : ℝ) < 1 + ((p : ℝ) + 1) / (2 * Real.sqrt (p : ℝ)) := by sorry
/-- **Geometric forbidden subgraph 1 (`K₄`-free):** Every planar unit-distance graph in `ℝ × ℝ` is `K₄`-free (4-line 3×3 Gram determinant identity). -/
theorem udg_k4_free {V : Type*} {G : SimpleGraph V} {pts : V → ℝ × ℝ} (hUDG : IsUnitDistanceEmbedding G pts) : K4Free G := by sorry
/-- **Geometric forbidden subgraph 2 (`K_{2,3}`-free):** Every planar UDG in `ℝ × ℝ` is `K_{2,3}`-free. -/
theorem udg_k23_free {V : Type*} {G : SimpleGraph V} {pts : V → ℝ × ℝ} (hUDG : IsUnitDistanceEmbedding G pts) : K23Free G := by sorry
/-- **Geometric forbidden subgraph 3 (`W₅`-free):** Every planar UDG in `ℝ × ℝ` is `W₅`-free (zero-trig 6th-root-of-unity parity proof). -/
theorem udg_w5_free {V : Type*} {G : SimpleGraph V} {pts : V → ℝ × ℝ} (hUDG : IsUnitDistanceEmbedding G pts) : W5Free G := by sorry
/-- Every unit circle `S(v, 1) ⊂ ℝ × ℝ` is globally 2-colorable (bipartite). -/
theorem unit_circle_bipartite (v : ℝ × ℝ) : ∃ f : ℝ × ℝ → Fin 2, ∀ x y : ℝ × ℝ, sqDist x v = 1 → sqDist y v = 1 → sqDist x y = 1 → f x ≠ f y := by sorry
/-- Proper 3-coloring of any isometric copy of the triangular lattice `T = {o + a•e₁ + b•e₂ : a, b ∈ ℤ}` in `ℝ × ℝ` generated by an equilateral triangle `(o, o + e₁, o + e₂)`. -/
theorem triLattice_three_colorable {o e₁ e₂ : ℝ × ℝ}
    (he1 : e₁.1 ^ 2 + e₁.2 ^ 2 = 1) (he2 : e₂.1 ^ 2 + e₂.2 ^ 2 = 1)
    (he12 : (e₁.1 - e₂.1) ^ 2 + (e₁.2 - e₂.2) ^ 2 = 1) :
    ∃ c : ℝ × ℝ → Fin 3,
      ∀ (a₁ b₁ a₂ b₂ : ℤ),
        let p₁ : ℝ × ℝ := (o.1 + a₁ * e₁.1 + b₁ * e₂.1, o.2 + a₁ * e₁.2 + b₁ * e₂.2)
        let p₂ : ℝ × ℝ := (o.1 + a₂ * e₁.1 + b₂ * e₂.1, o.2 + a₂ * e₁.2 + b₂ * e₂.2)
        sqDist p₁ p₂ = 1 → c p₁ ≠ c p₂ := by
  sorry
/-- **Small-Order Planar UDG Fractional Upper Bound (`n ≤ 6`):** Every finite planar unit-distance graph on `n ≤ 6` vertices admits a fractional coloring of weight `3` (constructed in the proof via a proper 3-coloring; matched by `K₃` in `C41`). -/
theorem planar_udg_chi_f_le_three_of_le_six {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {pts : V → ℝ × ℝ} (hUDG : IsUnitDistanceEmbedding G pts) (hcard : Fintype.card V ≤ 6) : ∃ fc : FractionalColoring G, fc.totalWeight = 3 := by sorry
theorem planar_udg_chi_f_le_seven_halves_of_seven {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {pts : V → ℝ × ℝ} (hUDG : IsUnitDistanceEmbedding G pts) (hcard : Fintype.card V = 7) : ∃ fc : FractionalColoring G, fc.totalWeight = 7 / 2 := by sorry
/-- The 8-vertex, 16-edge obstruction `G₈*` has exact `χ_f(G₈*) = 4` and admits no planar UDG embedding in `ℝ²`. -/
theorem g8Star_chi_f_exact_and_non_udg : HasFractionalChromaticNumber G8StarSpec 4 ∧ ¬ ∃ pts : Fin 8 → ℝ × ℝ, IsUnitDistanceEmbedding G8StarSpec pts := by sorry
/-- The 9-vertex, 18-edge obstruction `G₉*` has exact `χ_f(G₉*) = 11 / 3` and admits no planar UDG embedding in `ℝ²`. -/
theorem g9Star_chi_f_exact_and_non_udg : HasFractionalChromaticNumber G9StarSpec (11 / 3) ∧ ¬ ∃ pts : Fin 9 → ℝ × ℝ, IsUnitDistanceEmbedding G9StarSpec pts := by sorry
/-- **Theorem 2.3 (Two-Circle Color-Class Size Obstruction):** For any finite 4-colorable **induced** planar unit-distance graph `G ⊂ ℝ × ℝ`, any proper 4-coloring `c : G.Coloring (Fin 4)`, and any dual `FractionalClique G` `dq`, either `dq.totalWeight < 4`, or `dq.totalWeight = 4` and every color class `C_i = {v ∈ V | 0 < dq.y v ∧ c v = i}` of its positive-weight support satisfies `3 ≤ C_i.card` (hence at least `12` vertices have positive weight). -/
theorem two_circle_color_class_obstruction_spec {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {pts : V → ℝ × ℝ} (hUDG : IsInducedUnitDistanceEmbedding G pts) (c : G.Coloring (Fin 4)) (dq : FractionalClique G) : dq.totalWeight < 4 ∨ (dq.totalWeight = 4 ∧ ∀ i : Fin 4, 3 ≤ (Finset.univ.filter fun v : V => 0 < dq.y v ∧ c v = i).card) := by sorry
/-- Every planar UDG on `n ≤ 11` vertices whose induced completion is 4-colorable satisfies `dq.totalWeight < 4` for every `FractionalClique G`. -/
theorem two_circle_n_le_11_strict_lt_four {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {pts : V → ℝ × ℝ} (hUDG : IsUnitDistanceEmbedding G pts) (hcard : Fintype.card V ≤ 11) (cInd : (SimpleGraph.fromRel (fun u v => u ≠ v ∧ sqDist (pts u) (pts v) = 1)).Coloring (Fin 4)) : ∀ dq : FractionalClique G, dq.totalWeight < 4 := by sorry
/-- Classical planar UDG benchmarks: `K₃` (`3`, induced in `ℚ(√3)² ⊂ ℝ²`), Moser spindle `M₇` (`7/2`, induced in `ℚ(√3, √11)² ⊂ ℝ²`), and Golomb `G₁₀` (`10/3`, `α ≥ 4`, induced in `ℚ(√3, √11)² ⊂ ℝ²`). -/
theorem benchmarks_k3_moser_golomb : ((∃ pts : Fin 3 → ℝ × ℝ, (∀ v : Fin 3, InQuadField 3 (pts v).1 ∧ InQuadField 3 (pts v).2) ∧ IsInducedUnitDistanceEmbedding K3GraphSpec pts) ∧ HasFractionalChromaticNumber K3GraphSpec 3) ∧ ((∃ pts : Fin 7 → ℝ × ℝ, (∀ v : Fin 7, InBiquadField (pts v).1 ∧ InBiquadField (pts v).2) ∧ IsInducedUnitDistanceEmbedding MoserSpindleSpec pts) ∧ HasFractionalChromaticNumber MoserSpindleSpec (7 / 2)) ∧ ((∃ pts : Fin 10 → ℝ × ℝ, (∀ v : Fin 10, InBiquadField (pts v).1 ∧ InBiquadField (pts v).2) ∧ IsInducedUnitDistanceEmbedding GolombG10Spec pts) ∧ (∃ I : Finset (Fin 10), IsIndepSet GolombG10Spec I ∧ I.card = 4) ∧ HasFractionalChromaticNumber GolombG10Spec (10 / 3)) := by sorry
/-- Compact 26-vertex, 68-edge induced planar UDG `G₂₆` in `K² ⊂ ℝ²` with exact `χ_f(G₂₆) = 39 / 11`. -/
theorem g26_induced_and_chi_f_exact : (∃ pts : Fin 26 → ℝ × ℝ, (∀ v : Fin 26, InBiquadField (pts v).1 ∧ InBiquadField (pts v).2) ∧ IsInducedUnitDistanceEmbedding G26Spec pts) ∧ HasFractionalChromaticNumber G26Spec (39 / 11) := by sorry
/-- Compact 23-vertex, 60-edge induced planar UDG `G₂₃` in `K² ⊂ ℝ²` with exact `χ_f(G₂₃) = 25 / 7` (narrowing the minimum planar UDG order `n*` with `χ_f > 7 / 2` to `n* ≤ 23`). -/
theorem g23_induced_and_chi_f_exact : (∃ pts : Fin 23 → ℝ × ℝ, (∀ v : Fin 23, InBiquadField (pts v).1 ∧ InBiquadField (pts v).2) ∧ IsInducedUnitDistanceEmbedding G23Spec pts) ∧ HasFractionalChromaticNumber G23Spec (25 / 7) := by sorry
/-- Fisher–Ullman Layer 1 (`G_{comb, 114}`, 57 vertices, 114 edges): exact `χ_f = 7 / 2`. -/
theorem fu57_comb_chi_f_exact_spec : HasFractionalChromaticNumber G_FU57_combSpec (7 / 2) := by sorry
/-- Fisher–Ullman Layer 2 (`G_{par, 177}`, 57 vertices, 177 edges): exact `χ_f = 32 / 9`. -/
theorem fu57_par_chi_f_exact_spec : HasFractionalChromaticNumber G_FU57_parSpec (32 / 9) := by sorry
/-- Exact 3-layer subgraph hierarchy `G_{comb, 114} ≤ G_{par, 177} ≤ G_{FU, 57}`. -/
theorem fu57_layer_subgraphs_spec : G_FU57_combSpec ≤ G_FU57_parSpec ∧ G_FU57_parSpec ≤ G_FU57Spec := by sorry
/-- Inward-hinge 57-vertex, 198-edge induced planar UDG `G_{FU, 57}` in `K² ⊂ ℝ²` with exact `χ_f = 311 / 86`. -/
theorem fu57_full_induced_and_chi_f_exact : (∃ pts : Fin 57 → ℝ × ℝ, (∀ v : Fin 57, InBiquadField (pts v).1 ∧ InBiquadField (pts v).2) ∧ IsInducedUnitDistanceEmbedding G_FU57Spec pts) ∧ HasFractionalChromaticNumber G_FU57Spec (311 / 86) := by sorry
/-- Outward-hinge 57-vertex, 198-edge induced planar UDG sibling `G_{FU, 57}^{out}` in `K² ⊂ ℝ²` with exact `χ_f = 32 / 9` (chirality dichotomy vs inward `311 / 86`). -/
theorem fu57_out_induced_and_chi_f_exact : (∃ pts : Fin 57 → ℝ × ℝ, (∀ v : Fin 57, InBiquadField (pts v).1 ∧ InBiquadField (pts v).2) ∧ IsInducedUnitDistanceEmbedding G_FU57_outSpec pts) ∧ HasFractionalChromaticNumber G_FU57_outSpec (32 / 9) := by sorry
/-- Compact 69-vertex, 246-edge inward complex `G_{AS29,69}` induced in `K² ⊂ ℝ²` with exact `χ_f = 202 / 55`. -/
theorem g69_induced_and_chi_f_exact : (∃ pts : Fin 69 → ℝ × ℝ, (∀ v : Fin 69, InBiquadField (pts v).1 ∧ InBiquadField (pts v).2) ∧ IsInducedUnitDistanceEmbedding G_AS29_69Spec pts) ∧ HasFractionalChromaticNumber G_AS29_69Spec (202 / 55) := by sorry
/-- Exact strict rational ordering and 3-layer ablation gains across all verified witnesses. -/
theorem fractional_hierarchy_and_gains_extended : (7 : ℚ) / 2 < 39 / 11 ∧ (39 : ℚ) / 11 < 32 / 9 ∧ (32 : ℚ) / 9 < 25 / 7 ∧ (25 : ℚ) / 7 < 311 / 86 ∧ (311 : ℚ) / 86 < 361 / 99 ∧ (361 : ℚ) / 99 < 202 / 55 ∧ (202 : ℚ) / 55 < 15 / 4 ∧ (311 : ℚ) / 86 - 32 / 9 = 47 / 774 ∧ (311 : ℚ) / 86 - 7 / 2 = 5 / 43 := by sorry
/-- Multi-spindle single-diamond collapse: `χ_f(M^(m)) = 7 / 2` for every `m ≥ 1`. -/
theorem multiSpindle_chi_f_exact_spec (m : ℕ) (hm : 1 ≤ m) : HasFractionalChromaticNumber (MultiSpindleSpec m) (7 / 2) := by sorry
/-- Induced geometric realization `M^(2)₁₀` (10 vertices, 17 edges) in `K² ⊂ ℝ²` with exact `χ_f = 7 / 2` and existence of a graph isomorphism to `M^(2)`. -/
theorem geomM2_induced_and_chi_f_exact : (∃ pts : Fin 10 → ℝ × ℝ, (∀ v : Fin 10, InBiquadField (pts v).1 ∧ InBiquadField (pts v).2) ∧ IsInducedUnitDistanceEmbedding GeomM2Spec pts) ∧ Nonempty (GeomM2Spec ≃g MultiSpindleSpec 2) ∧ HasFractionalChromaticNumber GeomM2Spec (7 / 2) := by sorry
/-- Planar lattice combinatorial spindle upper bound: for every finite `H ⊆ T = ℤ[1, ω₁]` and all-diamond cap attachments, `𝒮_comb(H)` admits a fractional coloring of total weight `7 / 2` (constructed in the proof via a `(7 : 2)`-coloring). -/
theorem scomb_triangular_lattice_le_seven_halves_spec {n k : ℕ} (core : Fin n → ℤ × ℤ) (caps : Fin k → Fin n × Fin n) (hcaps : ∀ j : Fin k, isTriDiamondStep (core (caps j).2 - core (caps j).1)) : ∃ fc : FractionalColoring (SCombSpec core caps), fc.totalWeight = 7 / 2 := by sorry
/-- Exact `χ_f(𝒮_comb(H)) = 7 / 2` whenever all caps are diamond steps and `H ⊆ T = ℤ[1, ω₁]` contains a capped pair and two core vertices realizing the five unit steps of a unit diamond. -/
theorem scomb_triangular_lattice_exact_of_diamond_spec {n k : ℕ} (core : Fin n → ℤ × ℤ) (caps : Fin k → Fin n × Fin n) (hcaps : ∀ j : Fin k, isTriDiamondStep (core (caps j).2 - core (caps j).1)) (j₀ : Fin k) (b c : Fin n) (hab : isTriUnitStep (core (caps j₀).1 - core b)) (hac : isTriUnitStep (core (caps j₀).1 - core c)) (hbc : isTriUnitStep (core b - core c)) (hbd : isTriUnitStep (core b - core (caps j₀).2)) (hcd : isTriUnitStep (core c - core (caps j₀).2)) : HasFractionalChromaticNumber (SCombSpec core caps) (7 / 2) := by sorry
/-- Mod-3 periodic quotient torus `𝒮_comb(T / 3T)` (`90` vertices, `189` edges): exact `χ_f = 15 / 4`. -/
theorem scomb_torus_mod3_chi_f_exact_spec : HasFractionalChromaticNumber SCombTorusMod3Spec (15 / 4) := by sorry
/-- **Inductive Spindle-Tree Extension Invariant (`|Γ(a) ∩ Γ(d)| = 1`):** Given any finite graph `G` with a proper `(7 : 2)`-coloring `col` and any finite family of diamond tip pairs `caps : Fin k → V × V` satisfying `(col (caps j).1 ∩ col (caps j).2).card = 1`, attaching disjoint 3-vertex spindle caps extends `col` to a proper `(7 : 2)`-coloring `col'` of `SpindleExtend G caps` that preserves `(col' (.inl (caps j).1) ∩ col' (.inr (j, 2))).card = 1` on every newly created diamond `{a_j, e_j, f_j, g_j}` and gives a fractional coloring of weight `7 / 2`. Iterating this step from `C57` extends the invariant through each finite depth. -/
theorem spindle_cap_extension_invariant {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (col : V → Finset (Fin 7)) (hcol : HasSevenTwoColoring G col) {k : ℕ} (caps : Fin k → V × V) (hinter : ∀ j : Fin k, (col (caps j).1 ∩ col (caps j).2).card = 1) : ∃ col' : (V ⊕ (Fin k × Fin 3)) → Finset (Fin 7), HasSevenTwoColoring (SpindleExtend G caps) col' ∧ (∀ v : V, col' (.inl v) = col v) ∧ (∀ j : Fin k, (col' (.inl (caps j).1) ∩ col' (.inr (j, 2))).card = 1) ∧ (∃ fc : FractionalColoring (SpindleExtend G caps), fc.totalWeight = 7 / 2) := by sorry
/-- Base generation (`k = 0`) of the finite-depth spindle-tree invariant on any finite subset `core : Fin n → ℤ × ℤ` of the triangular lattice `T = ℤ[1, ω₁]`: existence of a proper `(7 : 2)`-coloring with `|Γ(a) ∩ Γ(d)| = 1` on every `√3`-diamond `{a, d}` (constructed in the proof via `(T / √3 T) ∪ (T / 2T)`). -/
theorem triLattice_base_sevenTwo_invariant {n : ℕ} (core : Fin n → ℤ × ℤ) : ∃ col : Fin n → Finset (Fin 7), HasSevenTwoColoring (TriLatticeCoreGraph core) col ∧ ∀ a d : Fin n, isTriDiamondStep (core d - core a) → (col a ∩ col d).card = 1 := by sorry
/-- **Universal Torus `6 ∣ m` Upper Bound:** Whenever `6 ∣ m` and every cap is a diamond, `𝒮_comb(T / mT)` admits a fractional coloring of total weight `7 / 2` (constructed in the proof via a `(7 : 2)`-coloring). -/
theorem scomb_torus_div6_le_seven_halves {m k : ℕ} (h6 : 6 ∣ m) (caps : Fin k → (Fin m × Fin m) × (Fin m × Fin m)) (hcaps : ∀ j : Fin k, isTorusDiamondStep m (caps j).1 (caps j).2) : ∃ fc : FractionalColoring (SCombTorusGraph m k caps), fc.totalWeight = 7 / 2 := by sorry
/-- On the periodic triangular torus `T / mT`, any two vertices `p, q : Fin m × Fin m` in the interior even subgrid (`p.1, p.2, q.1, q.2` even and strictly less than `m - 1`, i.e., `+ 1 < m`) avoid both unit steps and `√3`-diamond steps. For odd `m ≥ 3` this gives an independent set of `((m - 1) / 2)²` pairwise non-diamond-adjacent vertices in `T / mT`. -/
theorem torus_odd_grid_avoids_unit_and_diamond {m : ℕ} {p q : Fin m × Fin m} (hp1 : p.1.val % 2 = 0) (hp1_lt : p.1.val + 1 < m) (hp2 : p.2.val % 2 = 0) (hp2_lt : p.2.val + 1 < m) (hq1 : q.1.val % 2 = 0) (hq1_lt : q.1.val + 1 < m) (hq2 : q.2.val % 2 = 0) (hq2_lt : q.2.val + 1 < m) : ¬ isTorusUnitStep m p q ∧ ¬ isTorusDiamondStep m p q := by sorry
/-- Exact rational inequality for the odd-multiple-of-3 torus upper bound: for every `m ≥ 9`, `7 / 2 < (7m² + 18m - 9) / (2m² + 4m - 2) < 15 / 4`, with value `180 / 49` at `m = 9`. -/
theorem torus_odd_mult3_ub_bounds (m : ℕ) (hm : 9 ≤ m) : (7 : ℚ) / 2 < (7 * (m : ℚ) ^ 2 + 18 * (m : ℚ) - 9) / (2 * (m : ℚ) ^ 2 + 4 * (m : ℚ) - 2) ∧ (7 * (m : ℚ) ^ 2 + 18 * (m : ℚ) - 9) / (2 * (m : ℚ) ^ 2 + 4 * (m : ℚ) - 2) < 15 / 4 := by sorry
theorem torus_m9_ub_eq : ((7 * (9 : ℚ) ^ 2 + 18 * (9 : ℚ) - 9) / (2 * (9 : ℚ) ^ 2 + 4 * (9 : ℚ) - 2)) = 180 / 49 := by sorry
/-- Clique-cutset `(k : b)`-fold coloring amalgamation: gluing two `(k : b)`-fold colorings along a clique cutset yields a fractional coloring of total weight `k / b`. -/
theorem clique_cutset_bfold_gluing {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {k b : ℕ} (hb : 0 < b) (V₁ V₂ : Finset V) (hcov : ∀ v : V, v ∈ V₁ ∨ v ∈ V₂) (hcut : ∀ u ∈ V₁, ∀ v ∈ V₂, G.Adj u v → u ∈ V₂ ∨ v ∈ V₁) (hK_clique : ∀ u ∈ V₁ ∩ V₂, ∀ v ∈ V₁ ∩ V₂, u ≠ v → G.Adj u v) (col₁ : V → Finset (Fin k)) (hcard₁ : ∀ v ∈ V₁, (col₁ v).card = b) (hdisj₁ : ∀ u ∈ V₁, ∀ v ∈ V₁, G.Adj u v → Disjoint (col₁ u) (col₁ v)) (col₂ : V → Finset (Fin k)) (hcard₂ : ∀ v ∈ V₂, (col₂ v).card = b) (hdisj₂ : ∀ u ∈ V₂, ∀ v ∈ V₂, G.Adj u v → Disjoint (col₂ u) (col₂ v)) : ∃ fc : FractionalColoring G, fc.totalWeight = (k : ℚ) / (b : ℚ) := by sorry
/-- **Universal Odd-Multiple-of-3 Torus Cover:** For every odd multiple of `3` (`3 ∣ m`, `m % 2 = 1`) and every all-diamond cap attachment `caps`, there exists a fractional coloring of `SCombTorusGraph m k caps` of total weight `(7m² + 18m - 9) / (2m² + 4m - 2)` (constructed in the proof via an `(m² + 3)`-set `G_m`-mix; evaluates to `27 / 7` at `m = 3` and `180 / 49` at `m = 9`, and is strictly `< 15 / 4` for `m ≥ 9` by `torus_odd_mult3_ub_bounds`). -/
theorem scomb_torus_odd_mult3_ub {m k : ℕ} (h3 : 3 ∣ m) (hodd : m % 2 = 1) (caps : Fin k → (Fin m × Fin m) × (Fin m × Fin m)) (hcaps : ∀ j : Fin k, isTorusDiamondStep m (caps j).1 (caps j).2) : ∃ fc : FractionalColoring (SCombTorusGraph m k caps), fc.totalWeight = (7 * (m : ℚ) ^ 2 + 18 * (m : ℚ) - 9) / (2 * (m : ℚ) ^ 2 + 4 * (m : ℚ) - 2) := by sorry
/-- **Universal Lower Bound on Capped Tori:** For every `m ≥ 3` and any `SCombTorusGraph m k caps` carrying at least one diamond cap `j₀`, every `FractionalColoring` satisfies `7 / 2 ≤ fc.totalWeight` (proved via a homomorphic Moser-spindle embedding; if in addition `6 ∣ m` and every cap is a diamond, `C58` gives exact equality `7 / 2`). -/
theorem scomb_torus_ge_seven_halves_of_cap {m k : ℕ} (hm : 3 ≤ m) (caps : Fin k → (Fin m × Fin m) × (Fin m × Fin m)) (j₀ : Fin k) (hj₀ : isTorusDiamondStep m (caps j₀).1 (caps j₀).2) (fc : FractionalColoring (SCombTorusGraph m k caps)) : (7 : ℚ) / 2 ≤ fc.totalWeight := by sorry
/-- **`UD(𝔽₁₉²)` 76-Point Independent Set Witness and `χ_f(UD(𝔽₁₉²)) ≤ 19 / 4`:** Existence of a `76`-vertex independent set and a fractional coloring of total weight `19 / 4` on `UDPrimeGraph 19` (constructed in the proof via `S₁₉ = {(x, y) | x + y ∈ {0, 3, 8, 11}}` and its 19 translates; together with `ud19_alpha_le_99_spec` and `ud19_chi_f_ge_361_99_spec`, this pins `76 ≤ α(UD(𝔽₁₉²)) ≤ 99` and `361 / 99 ≤ χ_f(UD(𝔽₁₉²)) ≤ 19 / 4`). -/
theorem ud19_witness_76_and_chi_f_le_19_4 : (∃ I : Finset (ZMod 19 × ZMod 19), IsIndepSet (UDPrimeGraph 19) I ∧ I.card = 76) ∧ (∃ fc : FractionalColoring (UDPrimeGraph 19), fc.totalWeight = 19 / 4) := by sorry
/-- **Mod-49 Order-7 Quotient Classification (Part 1 — The 4 Blowup Directions in `ℙ¹(𝔽₇)`):** For every `d ∈ {some 2, some 3, some 4, some 5}`, `Mod49QuotGraph d` is an exact `56`-regular `7`-blowup of `UD(𝔽₇²)` with exact fractional chromatic number `7 / 2`. -/
theorem mod49_quot_blowup_classification (d : Option (ZMod 7)) (hd : d = some 2 ∨ d = some 3 ∨ d = some 4 ∨ d = some 5) : (∀ u v : ZMod 49 × ZMod 7, (Mod49QuotGraph d).Adj u v ↔ (UDPrimeGraph 7).Adj (mod49QuotToMod7 d u) (mod49QuotToMod7 d v)) ∧ (∀ q : ZMod 7 × ZMod 7, (Finset.univ.filter fun u : ZMod 49 × ZMod 7 => mod49QuotToMod7 d u = q).card = 7) ∧ (∀ u : ZMod 49 × ZMod 7, ∃ S : Finset (ZMod 49 × ZMod 7), S.card = 56 ∧ ∀ v, v ∈ S ↔ (Mod49QuotGraph d).Adj u v) ∧ HasFractionalChromaticNumber (Mod49QuotGraph d) (7 / 2) := by sorry
/-- **Mod-49 Order-7 Quotient Classification (Part 2 — The 4 Exceptional Directions in `ℙ¹(𝔽₇)`):** For every remaining direction `d ∈ {none, some 0, some 1, some 6}` (`(1, 0), (0, 1), (1, 1), (6, 1)`), there exists a graph isomorphism from `Q_{1,0}` (`d = none`) to `Mod49QuotGraph d`, the graph is `44`-regular, and it admits a fractional coloring of weight `7 / 2`. (The proof constructs these isomorphisms via rotations in `SO₂(ℤ/49ℤ)` and pulls the coloring back from `UD(𝔽₇²)`.) -/
theorem mod49_quot_exceptional_iso_q10 (d : Option (ZMod 7)) (hd : d = none ∨ d = some 0 ∨ d = some 1 ∨ d = some 6) : Nonempty (Mod49QuotGraph none ≃g Mod49QuotGraph d) ∧ (∀ u : ZMod 49 × ZMod 7, ∃ S : Finset (ZMod 49 × ZMod 7), S.card = 44 ∧ ∀ v, v ∈ S ↔ (Mod49QuotGraph d).Adj u v) ∧ (∃ fc : FractionalColoring (Mod49QuotGraph d), fc.totalWeight = 7 / 2) := by sorry
/-- **Exact Mod-5 Torus Theorem (`α(T / 5T) = 7` and `χ_f(𝒮_comb(T / 5T)) = 25 / 7`):** Establishes exact `α(T / 5T) = 7`, exact `χ_f(T / 5T) = 25 / 7`, and exact `χ_f(SCombTorusGraph 5 k caps) = 25 / 7` whenever every cap in `caps` is a diamond. -/
theorem torus_mod5_alpha_and_scomb_chi_f_exact {k : ℕ} (caps : Fin k → (Fin 5 × Fin 5) × (Fin 5 × Fin 5)) (hcaps : ∀ j : Fin k, isTorusDiamondStep 5 (caps j).1 (caps j).2) : (∀ I : Finset (Fin 5 × Fin 5), IsIndepSet (SimpleGraph.fromRel (isTorusUnitStep 5)) I → I.card ≤ 7) ∧ (∃ I : Finset (Fin 5 × Fin 5), IsIndepSet (SimpleGraph.fromRel (isTorusUnitStep 5)) I ∧ I.card = 7) ∧ HasFractionalChromaticNumber (SimpleGraph.fromRel (isTorusUnitStep 5)) (25 / 7) ∧ HasFractionalChromaticNumber (SCombTorusGraph 5 k caps) (25 / 7) := by sorry
/-- **Exact Mod-4 Torus Theorem (`α(T / 4T) = 4`, Universal Even `4`-Coloring, and Exact `χ_f(𝒮_comb(T / 4T)) = 4`):** Establishes exact `α(T / 4T) = 4`, existence of a proper `4`-coloring of `SCombTorusGraph m k caps` for every even `m` (`2 ∣ m`) and arbitrary `caps`, and exact `HasFractionalChromaticNumber (SCombTorusGraph 4 k caps) 4` for arbitrary `caps`. -/
theorem torus_mod4_alpha_and_even_four_colorable : (∀ I : Finset (Fin 4 × Fin 4), IsIndepSet (SimpleGraph.fromRel (isTorusUnitStep 4)) I → I.card ≤ 4) ∧ (∃ I : Finset (Fin 4 × Fin 4), IsIndepSet (SimpleGraph.fromRel (isTorusUnitStep 4)) I ∧ I.card = 4) ∧ (∀ {m k : ℕ}, 2 ∣ m → ∀ (caps : Fin k → (Fin m × Fin m) × (Fin m × Fin m)), ∃ c : ((Fin m × Fin m) ⊕ (Fin k × Fin 3)) → Fin 4, ∀ u v, (SCombTorusGraph m k caps).Adj u v → c u ≠ c v) ∧ (∀ {k : ℕ} (caps : Fin k → (Fin 4 × Fin 4) × (Fin 4 × Fin 4)), HasFractionalChromaticNumber (SCombTorusGraph 4 k caps) 4) := by sorry
/-- **Complete Mod-49 Order-7 Quotient Exact Independence & Fractional Chromatic Number:** Across ALL `8` order-`7` directions `d : Option (ZMod 7)` in `ℙ¹(𝔽₇)` (both the `4` blowup directions and the `4` exceptional `44`-regular directions isomorphic to `Q_{1,0}`), `Mod49QuotGraph d` (`343` vertices) has exact independence number `α(Mod49QuotGraph d) = 98` and exact fractional chromatic number `χ_f(Mod49QuotGraph d) = 7 / 2`. -/
theorem mod49_quot_all_alpha_98_and_chi_f_exact (d : Option (ZMod 7)) : (∀ I : Finset (ZMod 49 × ZMod 7), IsIndepSet (Mod49QuotGraph d) I → I.card ≤ 98) ∧ (∃ I : Finset (ZMod 49 × ZMod 7), IsIndepSet (Mod49QuotGraph d) I ∧ I.card = 98) ∧ HasFractionalChromaticNumber (Mod49QuotGraph d) (7 / 2) := by sorry
/-- **Exact Independence Number and Fractional Chromatic Number of `UD(𝔽₁₁²)`:** Establishes exact `α(UD(𝔽₁₁²)) = 28` (matching upper bound and explicit `28`-vertex witness), exact `χ_f(UD(𝔽₁₁²)) = 121 / 28`, and `χ_f(UD(𝔽₁₁²)) = 121 / 28 > 4`. -/
theorem ud11_alpha_28_and_chi_f_exact : (∀ I : Finset (ZMod 11 × ZMod 11), IsIndepSet (UDPrimeGraph 11) I → I.card ≤ 28) ∧ (∃ I : Finset (ZMod 11 × ZMod 11), IsIndepSet (UDPrimeGraph 11) I ∧ I.card = 28) ∧ HasFractionalChromaticNumber (UDPrimeGraph 11) (121 / 28) ∧ ((4 : ℚ) < 121 / 28) := by sorry
/-- **Exact Independence Number of the Golomb Graph `G₁₀` (`α(G₁₀) = 4`):** Every independent set of `GolombG10Spec` has cardinality at most `4` (proved via the 4-clique partition `{0, 1, 2}`, `{3, 4}`, `{5, 6}`, `{7, 8, 9}`), and `{2, 4, 6, 7}` attains `4`. -/
theorem golomb10_indepNum_eq_4 : (∀ I : Finset (Fin 10), IsIndepSet GolombG10Spec I → I.card ≤ 4) ∧ (∃ I : Finset (Fin 10), IsIndepSet GolombG10Spec I ∧ I.card = 4) := by sorry
/-- **Complete Small-Order Planar UDG Upper Bound (`n ≤ 9`):** Every finite planar unit-distance graph `G` in `ℝ × ℝ` on `Fintype.card V ≤ 9` vertices admits a rational `FractionalColoring G` of total weight `7 / 2` (establishing `Φ(8) = Φ(9) = 7 / 2` and `n* ≥ 10`, matched by Moser spindle `M₇` in `C41`). -/
theorem planar_udg_chi_f_le_seven_halves_of_le_nine {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {pts : V → ℝ × ℝ} (hUDG : IsUnitDistanceEmbedding G pts) (hcard : Fintype.card V ≤ 9) : ∃ fc : FractionalColoring G, fc.totalWeight = 7 / 2 := by sorry
end HadwigerNelson
