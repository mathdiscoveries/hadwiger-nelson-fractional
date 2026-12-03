/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

/-!
# Pure-Kernel Branch-and-Bound Certificate for `α(UD(𝔽₁₁²)) ≤ 28` (`Init`-Only, Zero Mathlib)

Zero-Mathlib (`Init`-only) pure-kernel branch-and-bound verifier and explicit `148`-leaf
certificate across all `9` nonzero non-unit `SO₂(𝔽₁₁)` norm shells (`r ∈ {5, 9, 6, 10, 4, 2, 3, 7, 8}`)
proving `α(UD(𝔽₁₁²)) ≤ 28`. Every leaf uses only disjoint Moser spindles (`M₇`, bound `2`),
triangles (`K₃`, bound `1`), edges (`K₂`, bound `1`), and singletons (bound `1`), and every
certificate chunk (`≤ 8` leaves) and internal branch merge is discharged directly by `Bool`
kernel reduction (`rfl`, zero `native_decide`, zero `sorry`, default `maxRecDepth`).

Generated and checked by AI systems.
-/

@[expose] public section

namespace HadwigerNelson.UD11Cert

/-- Pure-`Nat` adjacency oracle for `UD(𝔽₁₁²)` indexed on `0..120` via `u = 11 * x + y`. -/
@[inline] def ud11AdjNat (u v : Nat) : Bool :=
  let dx := (u / 11 + 11 - v / 11) % 11
  let dy := (u % 11 + 11 - v % 11) % 11
  Nat.beq ((dx * dx + dy * dy) % 11) 1

/-- Pure-`Nat` reflection `(x, y) ↦ (-x, y)` on `0..120`, fixing `(0, 0)`, `(0, 4)`, and `(0, 3)`. -/
@[inline] def ud11ReflNat (u : Nat) : Nat :=
  ((11 - u / 11) % 11) * 11 + (u % 11)

/-- Pure-`Nat` list membership test using kernel `Nat.beq`. -/
def memNat (x : Nat) : List Nat → Bool
  | [] => false
  | y :: ys => Nat.beq x y || memNat x ys

theorem memNat_eq_true {x : Nat} : ∀ {l : List Nat}, memNat x l = true ↔ x ∈ l
  | [] => by simp [memNat]
  | y :: ys => by
    simp only [memNat, Bool.or_eq_true, Nat.beq_eq, memNat_eq_true, List.mem_cons]

/-- Pure-`Bool` structural equality checker for `List Nat` (avoids deep `List.cons` `isDefEq`). -/
def eqNatList : List Nat → List Nat → Bool
  | [], [] => true
  | x :: xs, y :: ys => Nat.beq x y && eqNatList xs ys
  | _, _ => false

theorem eqNatList_eq_true : ∀ {l1 l2 : List Nat}, eqNatList l1 l2 = true → l1 = l2
  | [], [], _ => rfl
  | x :: xs, y :: ys, h => by
    simp only [eqNatList, Bool.and_eq_true, Nat.beq_eq] at h
    rw [h.1, eqNatList_eq_true h.2]
  | [], _ :: _, h => by simp [eqNatList] at h
  | _ :: _, [], h => by simp [eqNatList] at h

/-- Elementary unweighted subgraph cover item for `UD(𝔽₁₁²)`:
- `s1 a`: `{a}`, bound `1`
- `edge a b`: `{a, b}` with `a ~ b`, bound `1`
- `tri a b c`: triangle `{a, b, c}`, bound `1`
- `moser a u v b1 c1 b2 c2`: Moser spindle (`a ~ b1, c1, b2, c2`, triangles `{u, b1, c1}` and
  `{v, b2, c2}`, edge `u ~ v`), bound `2`. -/
inductive UD11CoverItem where
  | s1 (a : Nat)
  | edge (a b : Nat)
  | tri (a b c : Nat)
  | moser (a u v b1 c1 b2 c2 : Nat)

def UD11CoverItem.valid : UD11CoverItem → Bool
  | .s1 _ => true
  | .edge a b => ud11AdjNat a b
  | .tri a b c => ud11AdjNat a b && ud11AdjNat a c && ud11AdjNat b c
  | .moser a u v b1 c1 b2 c2 =>
      ud11AdjNat a b1 && ud11AdjNat a c1 && ud11AdjNat a b2 && ud11AdjNat a c2 &&
      ud11AdjNat u b1 && ud11AdjNat u c1 && ud11AdjNat b1 c1 &&
      ud11AdjNat v b2 && ud11AdjNat v c2 && ud11AdjNat b2 c2 &&
      ud11AdjNat u v

def UD11CoverItem.bound : UD11CoverItem → Nat
  | .s1 _ => 1
  | .edge _ _ => 1
  | .tri _ _ _ => 1
  | .moser _ _ _ _ _ _ _ => 2

def UD11CoverItem.has (x : Nat) : UD11CoverItem → Bool
  | .s1 a => Nat.beq x a
  | .edge a b => Nat.beq x a || Nat.beq x b
  | .tri a b c => Nat.beq x a || Nat.beq x b || Nat.beq x c
  | .moser a u v b1 c1 b2 c2 =>
      Nat.beq x a || Nat.beq x u || Nat.beq x v ||
      Nat.beq x b1 || Nat.beq x c1 || Nat.beq x b2 || Nat.beq x c2

def sumBounds : List UD11CoverItem → Nat
  | [] => 0
  | it :: rest => it.bound + sumBounds rest

def allItemsValid : List UD11CoverItem → Bool
  | [] => true
  | it :: rest => it.valid && allItemsValid rest

def anyItemHas (x : Nat) : List UD11CoverItem → Bool
  | [] => false
  | it :: rest => it.has x || anyItemHas x rest

def allCovered (items : List UD11CoverItem) : List Nat → Bool
  | [] => true
  | v :: rest => anyItemHas v items && allCovered items rest

def allReflClosed (cand : List Nat) : List Nat → Bool
  | [] => true
  | u :: rest => memNat (ud11ReflNat u) cand && allReflClosed cand rest

def filterWith (v : Nat) : List Nat → List Nat
  | [] => []
  | u :: rest =>
      if !Nat.beq u v && !ud11AdjNat v u then u :: filterWith v rest
      else filterWith v rest

def filterWithout (v : Nat) : List Nat → List Nat
  | [] => []
  | u :: rest =>
      if !Nat.beq u v then u :: filterWithout v rest
      else filterWithout v rest

def filterWithoutPair (v rv : Nat) : List Nat → List Nat
  | [] => []
  | u :: rest =>
      if !Nat.beq u v && !Nat.beq u rv then u :: filterWithoutPair v rv rest
      else filterWithoutPair v rv rest

theorem allItemsValid_mem : ∀ {items : List UD11CoverItem},
    allItemsValid items = true → ∀ it, it ∈ items → it.valid = true
  | [], _, _, h => nomatch h
  | a :: rest, h, it, hmem => by
    simp only [allItemsValid, Bool.and_eq_true] at h
    cases List.mem_cons.mp hmem with
    | inl heq => cases heq; exact h.1
    | inr hrest => exact allItemsValid_mem h.2 it hrest

theorem anyItemHas_eq_true {x : Nat} : ∀ {items : List UD11CoverItem},
    anyItemHas x items = true → ∃ it, it ∈ items ∧ it.has x = true
  | [], h => by simp [anyItemHas] at h
  | a :: rest, h => by
    simp only [anyItemHas, Bool.or_eq_true] at h
    cases h with
    | inl ha => exact ⟨a, List.mem_cons_self, ha⟩
    | inr hrest =>
      match anyItemHas_eq_true hrest with
      | ⟨it, hmem, hhas⟩ => exact ⟨it, List.mem_cons_of_mem a hmem, hhas⟩

theorem allCovered_mem {items : List UD11CoverItem} : ∀ {cand : List Nat},
    allCovered items cand = true → ∀ v, v ∈ cand → anyItemHas v items = true
  | [], _, _, h => nomatch h
  | a :: rest, h, v, hmem => by
    simp only [allCovered, Bool.and_eq_true] at h
    cases List.mem_cons.mp hmem with
    | inl heq => cases heq; exact h.1
    | inr hrest => exact allCovered_mem h.2 v hrest

theorem allReflClosed_mem {cand : List Nat} : ∀ {xs : List Nat},
    allReflClosed cand xs = true → ∀ u, u ∈ xs → ud11ReflNat u ∈ cand
  | [], _, _, h => nomatch h
  | a :: rest, h, u, hmem => by
    simp only [allReflClosed, Bool.and_eq_true] at h
    cases List.mem_cons.mp hmem with
    | inl heq => cases heq; exact memNat_eq_true.mp h.1
    | inr hrest => exact allReflClosed_mem h.2 u hrest

theorem mem_filterWith {v u : Nat} : ∀ {cand : List Nat},
    u ∈ cand → u ≠ v → ud11AdjNat v u = false → u ∈ filterWith v cand
  | [], h, _, _ => nomatch h
  | a :: rest, hmem, hne, hadj => by
    unfold filterWith
    cases List.mem_cons.mp hmem with
    | inl heq =>
      cases heq
      have hbeq : Nat.beq u v = false :=
        Bool.eq_false_iff.mpr (fun h => hne (Nat.beq_eq.mp h))
      have hcond : (!Nat.beq u v && !ud11AdjNat v u) = true := by
        rw [hbeq, hadj]; rfl
      rw [hcond]
      simp only [↓reduceIte]
      exact List.mem_cons_self
    | inr hrest =>
      have ih := mem_filterWith hrest hne hadj
      cases (!Nat.beq a v && !ud11AdjNat v a)
      · simp only [Bool.false_eq_true, ↓reduceIte]; exact ih
      · simp only [↓reduceIte]; exact List.mem_cons_of_mem a ih

theorem mem_filterWithout {v u : Nat} : ∀ {cand : List Nat},
    u ∈ cand → u ≠ v → u ∈ filterWithout v cand
  | [], h, _ => nomatch h
  | a :: rest, hmem, hne => by
    unfold filterWithout
    cases List.mem_cons.mp hmem with
    | inl heq =>
      cases heq
      have hbeq : Nat.beq u v = false :=
        Bool.eq_false_iff.mpr (fun h => hne (Nat.beq_eq.mp h))
      have hcond : (!Nat.beq u v) = true := by
        rw [hbeq]; rfl
      rw [hcond]
      simp only [↓reduceIte]
      exact List.mem_cons_self
    | inr hrest =>
      have ih := mem_filterWithout hrest hne
      cases (!Nat.beq a v)
      · simp only [Bool.false_eq_true, ↓reduceIte]; exact ih
      · simp only [↓reduceIte]; exact List.mem_cons_of_mem a ih

theorem mem_filterWithoutPair {v rv u : Nat} : ∀ {cand : List Nat},
    u ∈ cand → u ≠ v → u ≠ rv → u ∈ filterWithoutPair v rv cand
  | [], h, _, _ => nomatch h
  | a :: rest, hmem, hne1, hne2 => by
    unfold filterWithoutPair
    cases List.mem_cons.mp hmem with
    | inl heq =>
      cases heq
      have h1 : Nat.beq u v = false :=
        Bool.eq_false_iff.mpr (fun h => hne1 (Nat.beq_eq.mp h))
      have h2 : Nat.beq u rv = false :=
        Bool.eq_false_iff.mpr (fun h => hne2 (Nat.beq_eq.mp h))
      have hcond : (!Nat.beq u v && !Nat.beq u rv) = true := by
        rw [h1, h2]; rfl
      rw [hcond]
      simp only [↓reduceIte]
      exact List.mem_cons_self
    | inr hrest =>
      have ih := mem_filterWithoutPair hrest hne1 hne2
      cases (!Nat.beq a v && !Nat.beq a rv)
      · simp only [Bool.false_eq_true, ↓reduceIte]; exact ih
      · simp only [↓reduceIte]; exact List.mem_cons_of_mem a ih

/-- Branch-and-bound proof tree with optional `x ↦ -x` reflection symmetry breaking. -/
inductive UD11BoundTree where
  | cover (items : List UD11CoverItem)
  | branch (v : Nat) (withV withoutV : UD11BoundTree)
  | reflBranch (v : Nat) (withV withoutV : UD11BoundTree)

/-- Single-argument structurally recursive pure-kernel verifier for `UD11BoundTree`. -/
def checkUD11Bound : UD11BoundTree → List Nat → Nat → Bool
  | .cover items, cand, budget =>
      Nat.ble (sumBounds items) budget &&
      allItemsValid items &&
      allCovered items cand
  | .branch v withV withoutV, cand, budget =>
      Nat.ble 1 budget &&
      checkUD11Bound withV (filterWith v cand) (budget - 1) &&
      checkUD11Bound withoutV (filterWithout v cand) budget
  | .reflBranch v withV withoutV, cand, budget =>
      Nat.ble 1 budget &&
      Nat.blt v 121 &&
      allReflClosed cand cand &&
      checkUD11Bound withV (filterWith v cand) (budget - 1) &&
      checkUD11Bound withoutV (filterWithoutPair v (ud11ReflNat v) cand) budget

theorem checkUD11Bound_branch_eq
    {cand : List Nat} {budget v : Nat} {withV withoutV : UD11BoundTree}
    (cand1 cand2 : List Nat) (budget1 : Nat)
    (hb : Nat.ble 1 budget = true)
    (hc1 : eqNatList (filterWith v cand) cand1 = true)
    (hb1 : Nat.beq (budget - 1) budget1 = true)
    (hc2 : eqNatList (filterWithout v cand) cand2 = true)
    (h1 : checkUD11Bound withV cand1 budget1 = true)
    (h2 : checkUD11Bound withoutV cand2 budget = true) :
    checkUD11Bound (.branch v withV withoutV) cand budget = true := by
  change (Nat.ble 1 budget && checkUD11Bound withV (filterWith v cand) (budget - 1) &&
    checkUD11Bound withoutV (filterWithout v cand) budget) = true
  rw [hb, eqNatList_eq_true hc1, Nat.beq_eq.mp hb1, eqNatList_eq_true hc2, h1, h2]
  rfl

theorem checkUD11Bound_reflBranch_eq
    {cand : List Nat} {budget v : Nat} {withV withoutV : UD11BoundTree}
    (cand1 cand2 : List Nat) (budget1 : Nat)
    (hb : Nat.ble 1 budget = true)
    (hv : Nat.blt v 121 = true)
    (hinv : allReflClosed cand cand = true)
    (hc1 : eqNatList (filterWith v cand) cand1 = true)
    (hb1 : Nat.beq (budget - 1) budget1 = true)
    (hc2 : eqNatList (filterWithoutPair v (ud11ReflNat v) cand) cand2 = true)
    (h1 : checkUD11Bound withV cand1 budget1 = true)
    (h2 : checkUD11Bound withoutV cand2 budget = true) :
    checkUD11Bound (.reflBranch v withV withoutV) cand budget = true := by
  change (Nat.ble 1 budget && Nat.blt v 121 && allReflClosed cand cand &&
    checkUD11Bound withV (filterWith v cand) (budget - 1) &&
    checkUD11Bound withoutV (filterWithoutPair v (ud11ReflNat v) cand) budget) = true
  rw [hb, hv, hinv, eqNatList_eq_true hc1, Nat.beq_eq.mp hb1, eqNatList_eq_true hc2, h1, h2]
  rfl

/-! ## Shell-by-Shell Certificate Data and Pure-Kernel `rfl` Verification (`148` Leaves Total) -/

def ud11Cand_r5 : List Nat := [2, 6, 7, 8, 9, 12, 13, 14, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 40, 41, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 57, 59, 60, 61, 64, 65, 66, 68, 70, 71, 72, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 95, 96, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 111, 112, 113, 115, 116, 117, 118, 119, 120]

def ud11Cand_r5_0 : List Nat := [2, 6, 7, 9, 12, 13, 14, 16, 17, 21, 22, 23, 26, 27, 28, 29, 31, 32, 33, 34, 35, 36, 37, 40, 41, 45, 48, 50, 51, 52, 53, 54, 57, 59, 61, 64, 65, 68, 70, 72, 75, 76, 78, 81, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 95, 96, 99, 100, 103, 104, 105, 106, 108, 109, 111, 112, 113, 115, 116, 120]

def ud11Sub_r5_0 : UD11BoundTree :=
  .cover [.moser 2 57 68 95 96 40 41, .moser 9 64 75 91 92 36 37, .moser 13 53 105 14 52 12 106, .moser 112 28 86 111 29 113 85, .moser 6 61 72 88 89 33 34, .tri 45 83 84, .tri 21 103 104, .tri 50 51 78, .tri 26 27 120, .tri 7 65 76, .tri 31 32 59, .tri 22 23 116, .tri 70 108 109, .tri 16 17 99, .s1 35, .s1 90, .edge 54 81, .edge 100 48, .edge 87 115]

theorem check_ud11Sub_r5_0 :
    checkUD11Bound ud11Sub_r5_0 ud11Cand_r5_0 24 = true := rfl

def ud11Cand_r5_1 : List Nat := [2, 6, 7, 9, 12, 13, 14, 17, 22, 23, 24, 25, 26, 28, 29, 31, 33, 34, 35, 36, 37, 40, 41, 44, 45, 48, 49, 50, 53, 54, 55, 57, 59, 60, 61, 64, 65, 70, 72, 75, 76, 81, 83, 84, 85, 86, 87, 88, 89, 91, 92, 95, 96, 99, 100, 103, 104, 105, 106, 107, 108, 109, 111, 112, 113, 115, 116, 119, 120]

def ud11Sub_r5_1 : UD11BoundTree :=
  .branch 86
    (.cover [.moser 25 72 99 83 14 36 88, .moser 100 26 64 37 89 111 53, .tri 22 115 116, .tri 57 95 96, .tri 9 61 119, .tri 13 106 107, .tri 49 60 112, .tri 2 40 41, .tri 29 81 92, .tri 76 103 104, .tri 6 33 34, .tri 7 59 70, .s1 31, .s1 91, .s1 105, .edge 24 35, .edge 50 108, .edge 84 45, .edge 109 120, .edge 44 54, .edge 55 65])
    (.cover [.moser 84 113 44 85 112 83 45, .moser 72 6 17 33 34 99 100, .moser 9 64 75 91 92 36 37, .tri 28 29 111, .tri 57 95 96, .tri 2 40 41, .tri 76 103 104, .tri 22 115 116, .tri 48 49 87, .tri 60 61 88, .tri 7 59 70, .tri 12 105 106, .tri 13 14 107, .tri 53 54 81, .tri 50 108 119, .edge 23 24, .edge 25 26, .edge 31 89, .edge 35 109, .s1 120, .edge 55 65])

theorem check_ud11Sub_r5_1 :
    checkUD11Bound ud11Sub_r5_1 ud11Cand_r5_1 24 = true := rfl

def ud11Cand_r5_2 : List Nat := [2, 6, 7, 9, 14, 16, 17, 21, 22, 24, 25, 26, 27, 28, 29, 31, 32, 33, 34, 35, 36, 37, 40, 41, 44, 45, 48, 49, 52, 53, 54, 55, 57, 59, 60, 61, 64, 65, 68, 72, 76, 78, 80, 83, 84, 85, 87, 88, 89, 90, 91, 92, 95, 96, 99, 100, 103, 104, 107, 108, 109, 111, 112, 113, 115, 116, 117, 119, 120]

def ud11Sub_r5_2 : UD11BoundTree :=
  .cover [.moser 21 76 87 103 104 48 49, .moser 2 57 68 95 96 40 41, .moser 28 65 112 27 55 29 111, .moser 60 89 31 61 88 59 32, .moser 64 119 9 25 26 91 92, .moser 72 6 17 33 34 99 100, .tri 45 83 84, .tri 14 107 108, .tri 52 53 80, .tri 22 115 116, .tri 16 44 54, .edge 37 36, .edge 78 117, .edge 24 35, .edge 7 90, .edge 85 113, .edge 109 120]

theorem check_ud11Sub_r5_2 :
    checkUD11Bound ud11Sub_r5_2 ud11Cand_r5_2 24 = true := rfl

def ud11Cand_r5_3 : List Nat := [2, 6, 7, 13, 14, 16, 17, 21, 22, 23, 24, 27, 28, 29, 31, 32, 33, 34, 35, 36, 37, 40, 41, 44, 48, 49, 51, 52, 53, 54, 55, 57, 59, 60, 64, 65, 68, 70, 72, 75, 76, 78, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 95, 96, 99, 100, 103, 104, 105, 106, 107, 109, 111, 112, 113, 115, 116, 117]

def ud11Sub_r5_3 : UD11BoundTree :=
  .branch 117
    (.cover [.moser 2 49 87 60 112 13 76, .moser 96 16 44 27 85 107 33, .moser 64 100 17 111 53 75 6, .tri 14 72 83, .tri 32 84 95, .tri 34 92 103, .tri 40 51 109, .tri 36 88 99, .tri 41 52 104, .s1 35, .s1 70, .s1 105, .edge 21 68, .edge 37 89, .edge 31 113, .edge 55 28, .s1 86, .edge 29 57, .edge 90 91, .edge 22 115])
    (.cover [.moser 72 6 17 33 34 99 100, .moser 65 91 28 64 92 55 27, .moser 2 57 68 95 96 40 41, .moser 21 76 87 103 104 48 49, .tri 16 44 54, .tri 36 37 75, .tri 7 89 90, .tri 85 86 113, .tri 29 111 112, .tri 13 106 107, .tri 14 52 53, .tri 22 23 116, .tri 31 32 59, .s1 105, .s1 115, .edge 24 35, .edge 60 88, .edge 70 109, .edge 51 78, .edge 83 84])

theorem check_ud11Sub_r5_3 :
    checkUD11Bound ud11Sub_r5_3 ud11Cand_r5_3 24 = true := rfl

def ud11Cand_r5_4 : List Nat := [6, 9, 13, 14, 16, 17, 21, 22, 23, 24, 25, 28, 29, 31, 32, 33, 34, 35, 36, 37, 40, 41, 44, 45, 48, 49, 50, 51, 52, 53, 57, 59, 60, 61, 68, 70, 72, 75, 78, 80, 81, 83, 84, 85, 86, 87, 88, 89, 90, 91, 95, 96, 99, 100, 103, 104, 105, 106, 107, 108, 109, 111, 113, 115, 116, 120]

def ud11Sub_r5_4 : UD11BoundTree :=
  .branch 107
    (.cover [.moser 60 89 31 61 88 59 32, .tri 50 51 78, .tri 85 86 113, .tri 45 83 84, .tri 21 103 104, .tri 6 17 75, .tri 9 36 37, .tri 48 100 111, .tri 53 105 116, .tri 28 80 91, .tri 41 52 99, .s1 90, .edge 16 109, .edge 25 24, .edge 35 34, .s1 72, .edge 40 29, .edge 70 81, .edge 23 22, .edge 87 115, .edge 95 57, .s1 120])
    (.branch 52
      (.cover [.moser 60 89 31 61 88 59 32, .tri 70 108 109, .tri 57 95 96, .tri 9 36 37, .tri 22 33 91, .tri 28 29 111, .tri 48 49 87, .tri 85 86 113, .tri 6 17 75, .tri 44 45 83, .s1 90, .edge 16 68, .edge 25 24, .edge 35 34, .edge 40 103, .edge 21 84, .edge 50 78, .edge 72 100, .edge 106 105, .edge 116 23, .edge 81 120])
      (.branch 109
        (.cover [.moser 60 89 31 61 88 59 32, .tri 13 24 87, .tri 14 25 83, .tri 9 36 37, .tri 57 95 96, .tri 21 48 49, .tri 28 29 111, .tri 53 80 81, .tri 85 86 113, .tri 6 17 75, .tri 34 45 103, .tri 22 23 116, .s1 84, .edge 44 33, .edge 50 78, .edge 72 100, .edge 90 91, .edge 115 104, .edge 41 68, .edge 105 106])
        (.branch 22
          (.cover [.moser 17 72 83 99 100 44 45, .tri 28 29 111, .tri 40 41 68, .tri 21 103 104, .tri 50 51 78, .tri 6 88 89, .tri 13 24 87, .tri 9 36 37, .s1 16, .s1 90, .edge 25 14, .edge 35 34, .edge 49 48, .edge 75 86, .edge 84 95, .edge 57 120, .edge 106 105, .edge 53 81, .edge 108 70, .edge 59 31, .s1 113])
          (.branch 86
            (.cover [.moser 6 61 72 88 89 33 34, .tri 9 36 37, .tri 40 41 68, .tri 50 51 78, .tri 21 103 104, .tri 57 95 96, .tri 31 32 59, .tri 53 80 81, .tri 14 25 83, .s1 120, .edge 29 111, .edge 35 24, .edge 13 106, .edge 49 60, .edge 70 108, .edge 84 45, .edge 44 16, .edge 90 91, .edge 99 100, .edge 105 116, .s1 115])
            (.branch 72
              (.cover [.moser 95 21 48 32 84 106 37, .tri 13 24 87, .tri 25 36 88, .tri 40 41 68, .tri 28 29 111, .tri 6 17 75, .tri 31 78 89, .tri 53 105 116, .edge 23 81, .edge 35 104, .edge 80 91, .s1 90, .edge 115 57, .edge 96 85, .edge 16 44, .edge 113 50, .edge 49 60, .edge 59 70, .edge 108 45, .edge 103 51, .s1 120])
              (.cover [.moser 60 89 31 61 88 59 32, .tri 50 51 78, .tri 40 41 68, .tri 57 95 96, .tri 13 24 87, .tri 14 25 83, .tri 21 48 49, .tri 28 29 111, .tri 9 36 37, .tri 17 99 100, .tri 53 80 81, .tri 6 33 34, .s1 120, .edge 23 116, .edge 35 104, .s1 115, .edge 70 108, .edge 75 103, .edge 90 91, .edge 105 106, .edge 16 44, .edge 45 84, .edge 85 113]))))))

theorem check_ud11Sub_r5_4 :
    checkUD11Bound ud11Sub_r5_4 ud11Cand_r5_4 24 = true := rfl

def ud11Cand_r5_5 : List Nat := [2, 9, 13, 14, 16, 17, 21, 22, 23, 24, 25, 27, 28, 29, 32, 33, 34, 35, 36, 40, 41, 44, 45, 48, 49, 50, 51, 52, 53, 54, 55, 57, 59, 60, 64, 68, 70, 72, 75, 76, 80, 81, 83, 84, 85, 86, 87, 91, 92, 95, 96, 99, 103, 104, 105, 106, 107, 108, 109, 111, 112, 113, 115, 116, 117, 120]

def ud11Sub_r5_5 : UD11BoundTree :=
  .cover [.moser 2 57 68 95 96 40 41, .moser 22 59 117 32 60 23 116, .moser 21 76 87 103 104 48 49, .moser 112 28 86 111 29 113 85, .moser 54 80 17 53 81 44 16, .tri 45 83 84, .tri 9 91 92, .tri 33 34 72, .tri 13 106 107, .tri 70 108 109, .edge 50 51, .edge 55 27, .s1 120, .edge 105 36, .edge 35 24, .edge 75 64, .edge 25 14, .edge 99 52, .s1 115]

theorem check_ud11Sub_r5_5 :
    checkUD11Bound ud11Sub_r5_5 ud11Cand_r5_5 24 = true := rfl

def ud11Cand_r5_6 : List Nat := [2, 6, 7, 9, 13, 14, 16, 17, 21, 24, 25, 26, 27, 28, 29, 31, 34, 35, 36, 37, 40, 41, 44, 45, 48, 49, 50, 51, 52, 53, 54, 55, 57, 59, 64, 68, 70, 72, 75, 76, 78, 81, 83, 84, 86, 87, 88, 90, 92, 95, 99, 100, 103, 104, 105, 106, 107, 108, 109, 111, 112, 113, 117, 120]

def ud11Sub_r5_6 : UD11BoundTree :=
  .branch 111
    (.cover [.moser 68 2 13 40 41 106 107, .tri 44 55 113, .tri 26 37 95, .tri 50 51 78, .tri 17 75 86, .tri 25 36 88, .tri 16 99 109, .tri 21 103 104, .tri 34 45 108, .s1 31, .s1 105, .edge 6 7, .edge 35 24, .edge 49 87, .s1 76, .edge 52 14, .edge 57 120, .edge 27 90, .edge 70 81, .edge 54 117, .edge 72 9, .s1 92])
    (.branch 109
      (.cover [.moser 21 76 87 103 104 48 49, .tri 27 28 55, .tri 29 81 92, .tri 7 59 117, .tri 17 75 86, .tri 9 36 37, .tri 25 26 64, .tri 45 83 84, .tri 14 52 53, .tri 13 106 107, .s1 24, .s1 90, .s1 105, .edge 100 72, .edge 34 6, .edge 88 41, .edge 68 57, .edge 95 2, .edge 31 78, .edge 50 113, .edge 44 54, .s1 112])
      (.cover [.moser 21 76 87 103 104 48 49, .moser 68 2 13 40 41 106 107, .moser 17 72 83 99 100 44 45, .tri 50 51 78, .tri 14 52 53, .tri 29 81 92, .tri 27 28 55, .tri 26 84 95, .tri 6 64 75, .tri 9 36 37, .tri 7 34 35, .s1 90, .s1 105, .edge 16 54, .edge 57 120, .edge 86 113, .s1 112, .edge 31 59, .edge 70 108, .edge 88 25, .edge 24 117]))

theorem check_ud11Sub_r5_6 :
    checkUD11Bound ud11Sub_r5_6 ud11Cand_r5_6 24 = true := rfl

def ud11Cand_r5_7 : List Nat := [2, 6, 7, 9, 14, 16, 17, 21, 23, 25, 26, 27, 28, 31, 32, 33, 34, 35, 36, 37, 40, 41, 44, 45, 50, 51, 52, 53, 54, 55, 57, 59, 60, 61, 64, 68, 70, 72, 75, 78, 80, 81, 83, 84, 85, 88, 90, 91, 92, 95, 96, 99, 100, 103, 104, 105, 106, 107, 108, 109, 111, 112, 113, 116, 117, 120]

def ud11Sub_r5_7 : UD11BoundTree :=
  .cover [.moser 2 57 68 95 96 40 41, .moser 9 64 75 91 92 36 37, .moser 72 6 17 33 34 99 100, .moser 84 113 44 85 112 83 45, .tri 21 103 104, .tri 60 61 88, .tri 27 28 55, .tri 31 32 59, .tri 14 107 108, .tri 50 51 78, .tri 23 116 117, .tri 52 53 80, .s1 111, .edge 25 26, .edge 90 7, .edge 35 109, .edge 16 54, .edge 70 81, .s1 120, .edge 105 106]

theorem check_ud11Sub_r5_7 :
    checkUD11Bound ud11Sub_r5_7 ud11Cand_r5_7 24 = true := rfl

def ud11Cand_r5_8 : List Nat := [2, 6, 7, 9, 13, 14, 16, 17, 21, 23, 24, 25, 26, 27, 28, 29, 31, 32, 33, 34, 35, 36, 37, 40, 41, 44, 45, 48, 49, 50, 51, 52, 53, 54, 55, 57, 59, 60, 61, 64, 68, 70, 72, 75, 76, 78, 80, 81, 83, 84, 85, 86, 88, 90, 91, 92, 95, 96, 99, 100, 103, 104, 105, 106, 107, 108, 109, 111, 112, 113, 115, 116, 117, 120]

def ud11Sub_r5_8 : UD11BoundTree :=
  .branch 116
    (.cover [.moser 40 81 120 92 29 51 109, .moser 25 72 99 83 14 36 88, .moser 37 84 111 95 26 48 100, .moser 96 16 44 27 85 107 33, .tri 17 75 86, .tri 28 80 91, .tri 34 45 108, .tri 7 59 70, .tri 50 61 113, .tri 49 60 112, .tri 2 13 76, .tri 41 52 104, .s1 9, .s1 55, .edge 24 35, .edge 31 32, .s1 90, .edge 54 106, .edge 57 68, .edge 21 103])
    (.branch 34
      (.cover [.moser 2 57 68 95 96 40 41, .moser 54 80 17 53 81 44 16, .moser 112 28 86 111 29 113 85, .tri 51 109 120, .tri 52 104 115, .tri 13 14 107, .tri 21 32 84, .tri 60 61 88, .tri 25 26 64, .tri 37 75 76, .tri 48 106 117, .s1 24, .edge 49 50, .edge 55 27, .edge 70 59, .edge 78 31, .s1 83, .edge 90 91, .edge 9 36, .s1 105, .edge 99 100])
      (.branch 106
        (.cover [.moser 25 72 99 83 14 36 88, .moser 64 100 17 111 53 75 6, .moser 40 81 120 92 29 51 109, .tri 7 59 70, .tri 28 80 91, .tri 41 52 104, .tri 2 60 112, .tri 21 32 84, .tri 16 27 85, .tri 44 55 113, .s1 90, .edge 9 61, .edge 26 78, .s1 31, .edge 33 96, .edge 35 24, .edge 23 86, .edge 49 50, .edge 57 115, .edge 76 103, .edge 45 108])
        (.branch 103
          (.cover [.moser 25 72 99 83 14 36 88, .moser 37 84 111 95 26 48 100, .moser 54 80 17 53 81 44 16, .tri 70 108 109, .tri 23 24 117, .tri 31 32 59, .tri 27 28 55, .tri 85 86 113, .tri 49 60 112, .tri 33 96 107, .s1 105, .edge 29 57, .s1 120, .edge 35 7, .edge 6 64, .edge 68 41, .edge 2 13, .edge 52 115, .edge 78 50, .edge 61 9, .edge 90 91])
          (.branch 17
            (.cover [.moser 2 57 68 95 96 40 41, .tri 52 104 115, .tri 51 109 120, .tri 13 14 107, .tri 21 48 49, .tri 23 24 117, .tri 53 54 81, .tri 7 59 70, .tri 29 111 112, .tri 64 91 92, .tri 60 61 88, .tri 9 36 37, .s1 35, .s1 76, .s1 105, .edge 33 72, .edge 108 50, .edge 25 83, .edge 55 113, .edge 31 78, .edge 26 27, .edge 85 84, .edge 32 90])
            (.branch 84
              (.cover [.moser 9 64 75 91 92 36 37, .tri 27 28 55, .tri 16 44 54, .tri 33 96 107, .tri 72 99 100, .tri 53 80 81, .tri 70 108 109, .tri 40 41 68, .tri 2 13 76, .tri 52 104 115, .tri 50 51 78, .tri 60 61 88, .tri 23 24 117, .s1 105, .edge 6 7, .s1 35, .s1 90, .edge 14 25, .edge 29 57, .s1 120, .edge 49 48, .edge 59 31, .edge 86 113])
              (.branch 36
                (.cover [.moser 2 57 68 95 96 40 41, .moser 112 28 86 111 29 113 85, .tri 21 48 49, .tri 26 27 120, .tri 50 51 78, .tri 64 91 92, .tri 23 24 117, .tri 31 32 59, .tri 70 108 109, .tri 16 44 54, .tri 53 80 81, .tri 52 104 115, .tri 13 14 107, .s1 55, .edge 45 83, .edge 60 61, .edge 76 7, .s1 90, .edge 6 33, .edge 72 100])
                (.cover [.moser 2 57 68 95 96 40 41, .moser 112 28 86 111 29 113 85, .tri 21 48 49, .tri 37 75 76, .tri 9 91 92, .tri 60 61 88, .tri 31 32 59, .tri 23 24 117, .tri 50 51 78, .tri 25 26 64, .tri 52 104 115, .tri 72 99 100, .tri 13 14 107, .tri 44 45 83, .tri 53 80 81, .tri 70 108 109, .s1 105, .edge 33 6, .edge 35 7, .edge 54 16, .edge 55 27, .s1 90, .s1 120])))))))

theorem check_ud11Sub_r5_8 :
    checkUD11Bound ud11Sub_r5_8 ud11Cand_r5_8 25 = true := rfl

def ud11Cand_r5_9 : List Nat := [2, 6, 7, 9, 13, 14, 16, 17, 21, 23, 24, 25, 26, 27, 28, 29, 31, 32, 33, 34, 35, 36, 37, 40, 41, 44, 45, 48, 49, 50, 51, 52, 53, 54, 55, 57, 59, 60, 61, 64, 68, 70, 72, 75, 76, 78, 80, 81, 83, 84, 85, 86, 87, 88, 90, 91, 92, 95, 96, 99, 100, 103, 104, 105, 106, 107, 108, 109, 111, 112, 113, 115, 116, 117, 120]

def ud11Node_r5_9 : UD11BoundTree := .branch 87 ud11Sub_r5_7 ud11Sub_r5_8

theorem check_ud11Node_r5_9 :
    checkUD11Bound ud11Node_r5_9 ud11Cand_r5_9 25 = true :=
  checkUD11Bound_branch_eq ud11Cand_r5_7 ud11Cand_r5_8 24 rfl rfl rfl rfl check_ud11Sub_r5_7 check_ud11Sub_r5_8

def ud11Cand_r5_10 : List Nat := [2, 6, 7, 9, 13, 14, 16, 17, 21, 22, 23, 24, 25, 26, 27, 28, 29, 31, 32, 33, 34, 35, 36, 37, 40, 41, 44, 45, 48, 49, 50, 51, 52, 53, 54, 55, 57, 59, 60, 61, 64, 68, 70, 72, 75, 76, 78, 80, 81, 83, 84, 85, 86, 87, 88, 90, 91, 92, 95, 96, 99, 100, 103, 104, 105, 106, 107, 108, 109, 111, 112, 113, 115, 116, 117, 120]

def ud11Node_r5_10 : UD11BoundTree := .branch 22 ud11Sub_r5_6 ud11Node_r5_9

theorem check_ud11Node_r5_10 :
    checkUD11Bound ud11Node_r5_10 ud11Cand_r5_10 25 = true :=
  checkUD11Bound_branch_eq ud11Cand_r5_6 ud11Cand_r5_9 24 rfl rfl rfl rfl check_ud11Sub_r5_6 check_ud11Node_r5_9

def ud11Cand_r5_11 : List Nat := [2, 6, 7, 9, 13, 14, 16, 17, 21, 22, 23, 24, 25, 26, 27, 28, 29, 31, 32, 33, 34, 35, 36, 37, 40, 41, 44, 45, 48, 49, 50, 51, 52, 53, 54, 55, 57, 59, 60, 61, 64, 68, 70, 72, 75, 76, 78, 80, 81, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 95, 96, 99, 100, 103, 104, 105, 106, 107, 108, 109, 111, 112, 113, 115, 116, 117, 120]

def ud11Node_r5_11 : UD11BoundTree := .branch 89 ud11Sub_r5_5 ud11Node_r5_10

theorem check_ud11Node_r5_11 :
    checkUD11Bound ud11Node_r5_11 ud11Cand_r5_11 25 = true :=
  checkUD11Bound_branch_eq ud11Cand_r5_5 ud11Cand_r5_10 24 rfl rfl rfl rfl check_ud11Sub_r5_5 check_ud11Node_r5_10

def ud11Cand_r5_12 : List Nat := [2, 6, 7, 9, 13, 14, 16, 17, 21, 22, 23, 24, 25, 26, 27, 28, 29, 31, 32, 33, 34, 35, 36, 37, 40, 41, 44, 45, 48, 49, 50, 51, 52, 53, 54, 55, 57, 59, 60, 61, 64, 65, 68, 70, 72, 75, 76, 78, 80, 81, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 95, 96, 99, 100, 103, 104, 105, 106, 107, 108, 109, 111, 112, 113, 115, 116, 117, 120]

def ud11Node_r5_12 : UD11BoundTree := .branch 65 ud11Sub_r5_4 ud11Node_r5_11

theorem check_ud11Node_r5_12 :
    checkUD11Bound ud11Node_r5_12 ud11Cand_r5_12 25 = true :=
  checkUD11Bound_branch_eq ud11Cand_r5_4 ud11Cand_r5_11 24 rfl rfl rfl rfl check_ud11Sub_r5_4 check_ud11Node_r5_11

def ud11Cand_r5_13 : List Nat := [2, 6, 7, 9, 13, 14, 16, 17, 21, 22, 23, 24, 25, 26, 27, 28, 29, 31, 32, 33, 34, 35, 36, 37, 40, 41, 44, 45, 48, 49, 50, 51, 52, 53, 54, 55, 57, 59, 60, 61, 64, 65, 68, 70, 72, 75, 76, 78, 80, 81, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 95, 96, 99, 100, 103, 104, 105, 106, 107, 108, 109, 111, 112, 113, 115, 116, 117, 119, 120]

def ud11Node_r5_13 : UD11BoundTree := .branch 119 ud11Sub_r5_3 ud11Node_r5_12

theorem check_ud11Node_r5_13 :
    checkUD11Bound ud11Node_r5_13 ud11Cand_r5_13 25 = true :=
  checkUD11Bound_branch_eq ud11Cand_r5_3 ud11Cand_r5_12 24 rfl rfl rfl rfl check_ud11Sub_r5_3 check_ud11Node_r5_12

def ud11Cand_r5_14 : List Nat := [2, 6, 7, 9, 12, 13, 14, 16, 17, 21, 22, 23, 24, 25, 26, 27, 28, 29, 31, 32, 33, 34, 35, 36, 37, 40, 41, 44, 45, 48, 49, 50, 51, 52, 53, 54, 55, 57, 59, 60, 61, 64, 65, 68, 70, 72, 75, 76, 78, 80, 81, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 95, 96, 99, 100, 103, 104, 105, 106, 107, 108, 109, 111, 112, 113, 115, 116, 117, 119, 120]

def ud11Node_r5_14 : UD11BoundTree := .branch 12 ud11Sub_r5_2 ud11Node_r5_13

theorem check_ud11Node_r5_14 :
    checkUD11Bound ud11Node_r5_14 ud11Cand_r5_14 25 = true :=
  checkUD11Bound_branch_eq ud11Cand_r5_2 ud11Cand_r5_13 24 rfl rfl rfl rfl check_ud11Sub_r5_2 check_ud11Node_r5_13

def ud11Cand_r5_15 : List Nat := [2, 6, 7, 9, 12, 13, 14, 16, 17, 21, 22, 23, 24, 25, 26, 27, 28, 29, 31, 32, 33, 34, 35, 36, 37, 40, 41, 44, 45, 48, 49, 50, 51, 52, 53, 54, 55, 57, 59, 60, 61, 64, 65, 68, 70, 72, 75, 76, 78, 79, 80, 81, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 95, 96, 99, 100, 103, 104, 105, 106, 107, 108, 109, 111, 112, 113, 115, 116, 117, 119, 120]

def ud11Node_r5_15 : UD11BoundTree := .branch 79 ud11Sub_r5_1 ud11Node_r5_14

theorem check_ud11Node_r5_15 :
    checkUD11Bound ud11Node_r5_15 ud11Cand_r5_15 25 = true :=
  checkUD11Bound_branch_eq ud11Cand_r5_1 ud11Cand_r5_14 24 rfl rfl rfl rfl check_ud11Sub_r5_1 check_ud11Node_r5_14

def ud11Cand_r5_16 : List Nat := [2, 6, 7, 9, 12, 13, 14, 16, 17, 21, 22, 23, 24, 25, 26, 27, 28, 29, 31, 32, 33, 34, 35, 36, 37, 40, 41, 44, 45, 48, 49, 50, 51, 52, 53, 54, 55, 57, 59, 60, 61, 64, 65, 68, 70, 72, 75, 76, 78, 79, 80, 81, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 95, 96, 99, 100, 103, 104, 105, 106, 107, 108, 109, 111, 112, 113, 115, 116, 117, 118, 119, 120]

def ud11Node_r5_16 : UD11BoundTree := .branch 118 ud11Sub_r5_0 ud11Node_r5_15

theorem check_ud11Node_r5_16 :
    checkUD11Bound ud11Node_r5_16 ud11Cand_r5_16 25 = true :=
  checkUD11Bound_branch_eq ud11Cand_r5_0 ud11Cand_r5_15 24 rfl rfl rfl rfl check_ud11Sub_r5_0 check_ud11Node_r5_15

def ud11Cand_r5_17 : List Nat := [2, 6, 7, 8, 9, 12, 13, 14, 17, 18, 20, 21, 24, 25, 26, 27, 28, 29, 30, 31, 34, 35, 36, 37, 40, 41, 45, 46, 47, 48, 49, 50, 51, 52, 55, 57, 59, 64, 66, 68, 70, 71, 72, 75, 76, 77, 78, 79, 83, 84, 86, 87, 88, 89, 90, 92, 95, 99, 100, 102, 103, 104, 105, 107, 108, 109, 111, 113, 119, 120]

def ud11Sub_r5_17 : UD11BoundTree :=
  .branch 76
    (.cover [.moser 25 72 99 83 14 36 88, .moser 49 78 20 50 77 48 21, .tri 30 31 113, .tri 17 28 86, .tri 27 79 90, .tri 26 84 95, .tri 29 40 92, .tri 34 45 108, .tri 46 57 120, .tri 70 71 109, .s1 102, .edge 24 35, .edge 47 105, .edge 12 51, .edge 52 41, .edge 55 8, .edge 9 119, .edge 59 111, .edge 64 6, .edge 68 107, .edge 89 100])
    (.branch 103
      (.cover [.moser 108 13 71 107 14 109 70, .moser 8 37 89 9 36 7 90, .tri 27 28 55, .tri 26 119 120, .tri 17 18 100, .tri 41 52 99, .tri 29 30 57, .tri 48 59 111, .tri 49 77 87, .edge 2 95, .edge 66 105, .edge 68 79, .edge 72 83, .edge 84 46, .edge 35 24, .edge 47 86, .edge 12 50, .edge 78 31, .s1 113, .edge 6 64, .edge 25 88])
      (.branch 26
        (.cover [.moser 59 100 18 111 48 70 7, .moser 50 87 13 49 77 51 12, .moser 99 104 105 41 52 36 47, .tri 21 68 79, .tri 14 107 108, .tri 8 55 66, .tri 17 28 86, .tri 29 30 57, .tri 35 46 109, .tri 20 31 83, .s1 24, .s1 90, .edge 45 34, .edge 88 6, .edge 75 102, .s1 113, .edge 2 40, .edge 71 72, .edge 9 92])
        (.cover [.moser 8 37 89 9 36 7 90, .moser 45 100 111 17 18 83 84, .moser 104 109 99 35 46 41 52, .moser 13 50 108 12 51 14 107, .tri 6 64 75, .tri 27 28 55, .tri 21 68 79, .tri 29 40 92, .tri 20 31 78, .tri 47 48 86, .tri 49 77 87, .edge 24 25, .edge 34 72, .edge 59 70, .edge 66 105, .edge 71 2, .edge 88 30, .edge 95 57, .edge 102 113, .edge 119 120])))

theorem check_ud11Sub_r5_17 :
    checkUD11Bound ud11Sub_r5_17 ud11Cand_r5_17 24 = true := rfl

def ud11Cand_r5_18 : List Nat := [2, 9, 12, 13, 14, 16, 17, 20, 21, 24, 25, 26, 27, 28, 29, 30, 31, 36, 37, 40, 41, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 55, 57, 64, 66, 68, 71, 72, 75, 77, 78, 79, 81, 82, 83, 84, 86, 87, 88, 92, 95, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 111, 112, 113, 119, 120]

def ud11Sub_r5_18 : UD11BoundTree :=
  .cover [.moser 50 44 45 102 113 108 119, .moser 83 77 78 14 25 20 31, .moser 13 68 79 106 107 51 52, .moser 37 84 111 95 26 48 100, .tri 49 101 112, .tri 27 28 55, .tri 21 103 104, .tri 2 40 41, .tri 29 30 57, .tri 46 109 120, .tri 16 17 99, .tri 12 75 86, .tri 36 47 105, .s1 66, .s1 88, .edge 87 24, .edge 9 72, .edge 71 82, .edge 53 64, .edge 81 92]

theorem check_ud11Sub_r5_18 :
    checkUD11Bound ud11Sub_r5_18 ud11Cand_r5_18 24 = true := rfl

def ud11Cand_r5_19 : List Nat := [2, 6, 8, 9, 12, 13, 14, 16, 20, 21, 24, 25, 26, 27, 28, 29, 30, 31, 34, 35, 36, 40, 41, 44, 45, 46, 47, 49, 50, 51, 52, 55, 57, 59, 64, 65, 66, 68, 70, 71, 75, 76, 77, 78, 79, 81, 82, 83, 84, 86, 87, 88, 90, 92, 95, 102, 103, 104, 105, 106, 107, 108, 109, 112, 113, 117, 119, 120]

def ud11Sub_r5_19 : UD11BoundTree :=
  .branch 103
    (.cover [.moser 108 13 71 107 14 109 70, .tri 12 105 106, .tri 8 9 36, .tri 16 68 79, .tri 44 82 83, .tri 81 119 120, .tri 27 28 55, .tri 26 84 95, .tri 2 65 112, .tri 29 30 57, .tri 49 50 77, .s1 66, .s1 90, .edge 52 41, .edge 6 64, .edge 88 25, .edge 35 46, .edge 47 86, .edge 87 24, .edge 113 31, .edge 59 117, .s1 78])
    (.branch 109
      (.cover [.moser 105 13 76 106 12 104 66, .moser 83 77 78 14 25 20 31, .tri 8 9 36, .tri 6 64 75, .tri 26 84 95, .tri 27 79 90, .tri 2 65 112, .tri 30 41 88, .tri 29 81 92, .tri 50 102 113, .s1 52, .edge 34 45, .s1 119, .edge 47 86, .edge 28 55, .edge 57 68, .edge 21 49, .edge 59 117, .edge 87 24, .edge 82 44, .s1 107])
      (.branch 119
        (.cover [.moser 13 68 79 106 107 51 52, .tri 12 75 86, .tri 20 31 78, .tri 36 47 105, .tri 35 46 104, .tri 44 82 83, .tri 27 28 55, .tri 14 66 77, .tri 2 65 76, .tri 29 40 92, .tri 30 41 88, .s1 16, .edge 34 6, .s1 64, .edge 57 95, .edge 90 8, .edge 71 70, .edge 59 117, .edge 24 87, .edge 102 113, .edge 21 49, .edge 84 112])
        (.cover [.moser 83 77 78 14 25 20 31, .moser 13 68 79 106 107 51 52, .tri 34 45 108, .tri 6 64 75, .tri 26 84 95, .tri 46 57 120, .tri 12 70 81, .tri 36 47 105, .tri 30 41 88, .tri 29 40 92, .tri 50 102 113, .tri 2 65 112, .tri 66 76 104, .tri 27 28 55, .edge 9 8, .s1 90, .edge 16 44, .edge 21 49, .edge 35 24, .edge 59 117, .edge 71 82, .edge 86 87])))

theorem check_ud11Sub_r5_19 :
    checkUD11Bound ud11Sub_r5_19 ud11Cand_r5_19 24 = true := rfl

def ud11Cand_r5_20 : List Nat := [6, 8, 9, 16, 17, 18, 20, 21, 25, 26, 27, 28, 29, 30, 31, 34, 35, 36, 37, 40, 41, 44, 45, 46, 47, 48, 49, 50, 53, 55, 57, 59, 64, 65, 66, 68, 70, 72, 75, 77, 78, 79, 81, 83, 84, 86, 88, 89, 90, 92, 95, 99, 101, 102, 103, 104, 105, 108, 109, 111, 112, 113, 117, 119, 120]

def ud11Sub_r5_20 : UD11BoundTree :=
  .cover [.moser 50 44 45 102 113 108 119, .moser 28 65 112 27 55 29 111, .tri 18 70 81, .tri 48 59 117, .tri 17 75 86, .tri 16 68 79, .tri 40 92 103, .tri 46 57 120, .tri 26 84 95, .tri 66 104 105, .tri 30 41 88, .tri 31 78 89, .tri 20 72 83, .tri 9 36 37, .edge 21 49, .edge 47 99, .edge 53 64, .edge 6 34, .edge 25 77, .edge 101 90, .edge 8 35, .s1 109]

theorem check_ud11Sub_r5_20 :
    checkUD11Bound ud11Sub_r5_20 ud11Cand_r5_20 24 = true := rfl

def ud11Cand_r5_21 : List Nat := [2, 6, 8, 9, 12, 14, 18, 20, 21, 24, 25, 26, 27, 28, 29, 30, 31, 34, 35, 37, 40, 44, 45, 46, 48, 49, 50, 51, 53, 55, 57, 59, 64, 65, 66, 68, 70, 75, 76, 77, 78, 79, 81, 82, 83, 84, 86, 87, 89, 90, 92, 95, 101, 102, 103, 104, 105, 106, 107, 108, 111, 112, 113, 117, 119, 120]

def ud11Sub_r5_21 : UD11BoundTree :=
  .branch 87
    (.cover [.moser 112 31 83 113 30 111 84, .moser 26 81 92 119 120 64 65, .tri 27 28 55, .tri 35 46 104, .tri 34 45 108, .tri 20 21 103, .tri 50 51 78, .tri 12 105 106, .edge 25 14, .s1 53, .edge 66 8, .edge 9 37, .edge 70 59, .edge 82 44, .edge 107 68, .edge 40 2, .edge 57 95, .edge 117 79, .edge 6 75, .edge 89 90, .edge 101 102])
    (.cover [.moser 83 77 78 14 25 20 31, .moser 50 44 45 102 113 108 119, .moser 28 65 112 27 55 29 111, .tri 48 59 117, .tri 18 70 81, .tri 12 75 86, .tri 68 106 107, .tri 46 57 120, .tri 26 84 95, .tri 66 104 105, .tri 40 51 103, .edge 2 76, .edge 30 82, .edge 24 35, .edge 53 64, .edge 6 34, .edge 92 9, .edge 8 90, .edge 37 89, .edge 79 21, .edge 49 101])

theorem check_ud11Sub_r5_21 :
    checkUD11Bound ud11Sub_r5_21 ud11Cand_r5_21 24 = true := rfl

def ud11Cand_r5_22 : List Nat := [2, 6, 8, 9, 14, 16, 17, 18, 20, 21, 24, 25, 26, 27, 28, 29, 30, 31, 34, 35, 36, 37, 40, 41, 44, 45, 46, 47, 48, 52, 53, 55, 57, 59, 64, 65, 66, 68, 70, 71, 72, 75, 76, 79, 81, 82, 83, 84, 86, 87, 88, 89, 90, 92, 95, 101, 103, 104, 105, 106, 107, 109, 111, 112, 117, 120]

def ud11Sub_r5_22 : UD11BoundTree :=
  .cover [.moser 28 65 112 27 55 29 111, .moser 76 105 36 66 104 75 37, .tri 14 52 53, .tri 2 40 41, .tri 6 88 89, .tri 25 26 64, .tri 34 92 103, .tri 9 20 72, .tri 47 48 86, .tri 68 106 107, .tri 16 17 44, .tri 45 83 84, .tri 18 70 81, .tri 35 46 109, .edge 21 79, .edge 87 24, .edge 95 57, .edge 101 90, .edge 8 71, .edge 117 59, .edge 31 30, .edge 82 120]

theorem check_ud11Sub_r5_22 :
    checkUD11Bound ud11Sub_r5_22 ud11Cand_r5_22 24 = true := rfl

def ud11Cand_r5_23 : List Nat := [2, 6, 8, 9, 12, 16, 17, 18, 20, 21, 24, 26, 27, 28, 29, 30, 31, 34, 35, 36, 37, 40, 41, 44, 45, 46, 47, 48, 49, 51, 55, 57, 59, 64, 65, 68, 70, 71, 75, 76, 78, 79, 81, 82, 84, 86, 87, 88, 89, 90, 92, 95, 101, 102, 103, 104, 105, 106, 109, 111, 112, 113, 117, 119, 120]

def ud11Sub_r5_23 : UD11BoundTree :=
  .cover [.moser 26 81 92 119 120 64 65, .moser 84 18 29 45 46 111 112, .moser 21 76 87 103 104 48 49, .tri 2 40 41, .tri 70 71 109, .tri 27 28 55, .tri 16 17 44, .tri 6 88 89, .tri 30 31 113, .tri 51 78 79, .tri 12 75 86, .tri 36 47 105, .tri 37 95 106, .edge 34 35, .edge 57 68, .edge 59 117, .edge 24 82, .edge 8 9, .edge 20 102, .edge 90 101]

theorem check_ud11Sub_r5_23 :
    checkUD11Bound ud11Sub_r5_23 ud11Cand_r5_23 24 = true := rfl

def ud11Cand_r5_24 : List Nat := [2, 6, 8, 9, 12, 17, 18, 20, 24, 25, 26, 28, 29, 30, 31, 34, 35, 36, 37, 40, 41, 44, 45, 46, 47, 48, 49, 53, 55, 57, 59, 64, 65, 66, 70, 71, 72, 75, 76, 77, 81, 82, 83, 84, 86, 87, 88, 89, 92, 95, 101, 102, 103, 104, 105, 106, 107, 108, 109, 111, 112, 113, 119, 120]

def ud11Sub_r5_24 : UD11BoundTree :=
  .branch 75
    (.cover [.moser 82 119 45 81 120 83 44, .tri 9 20 72, .tri 8 55 66, .tri 25 77 88, .tri 30 31 113, .tri 2 40 41, .tri 70 71 109, .tri 26 84 95, .tri 35 46 104, .tri 49 101 112, .tri 18 29 87, .tri 48 59 111, .s1 24, .s1 28, .s1 57, .s1 89, .edge 47 105, .s1 53, .edge 65 92, .edge 34 108, .edge 106 107])
    (.cover [.moser 26 81 92 119 120 64 65, .moser 112 31 83 113 30 111 84, .tri 6 88 89, .tri 2 40 41, .tri 9 20 72, .tri 37 95 106, .tri 8 55 66, .tri 17 28 86, .tri 36 47 105, .tri 76 103 104, .tri 34 45 108, .tri 35 46 109, .tri 18 29 87, .s1 53, .s1 57, .edge 12 70, .edge 59 48, .edge 71 82, .edge 24 25, .edge 77 49, .edge 101 102, .edge 44 107])

theorem check_ud11Sub_r5_24 :
    checkUD11Bound ud11Sub_r5_24 ud11Cand_r5_24 24 = true := rfl

def ud11Cand_r5_25 : List Nat := [2, 6, 8, 9, 12, 16, 17, 18, 24, 25, 26, 27, 28, 29, 30, 31, 34, 35, 36, 40, 41, 44, 45, 46, 51, 52, 53, 55, 57, 64, 65, 66, 68, 70, 71, 72, 75, 76, 77, 78, 81, 82, 83, 84, 88, 89, 90, 92, 95, 101, 102, 103, 104, 105, 107, 108, 109, 112, 113, 119, 120]

def ud11Sub_r5_25 : UD11BoundTree :=
  .branch 109
    (.cover [.moser 92 18 45 29 81 103 34, .tri 41 52 104, .tri 2 65 76, .tri 27 28 55, .tri 6 17 75, .tri 8 9 36, .tri 44 102 113, .tri 31 78 89, .tri 26 84 95, .tri 30 77 88, .edge 12 105, .s1 66, .edge 53 64, .edge 57 68, .s1 107, .edge 72 83, .edge 82 24, .edge 25 119, .edge 90 101, .s1 112])
    (.cover [.moser 26 81 92 119 120 64 65, .tri 27 28 55, .tri 31 78 89, .tri 25 77 88, .tri 8 9 36, .tri 6 17 75, .tri 44 102 113, .tri 29 30 57, .tri 40 41 68, .tri 66 104 105, .tri 18 45 46, .s1 16, .edge 53 52, .edge 90 101, .edge 107 108, .edge 12 51, .edge 70 71, .edge 24 35, .edge 82 83, .edge 72 34, .edge 103 76, .edge 2 95, .edge 84 112])

theorem check_ud11Sub_r5_25 :
    checkUD11Bound ud11Sub_r5_25 ud11Cand_r5_25 24 = true := rfl

def ud11Cand_r5_26 : List Nat := [2, 6, 8, 9, 16, 17, 20, 21, 24, 25, 26, 27, 28, 30, 31, 34, 35, 36, 37, 40, 41, 44, 45, 46, 47, 49, 51, 52, 55, 57, 59, 64, 65, 66, 68, 71, 72, 75, 76, 77, 78, 83, 84, 86, 87, 88, 89, 90, 95, 101, 102, 103, 104, 105, 106, 107, 108, 109, 111, 112, 113, 117]

def ud11Sub_r5_26 : UD11BoundTree :=
  .cover [.moser 103 108 109 34 45 40 51, .moser 112 31 83 113 30 111 84, .moser 76 105 36 66 104 75 37, .tri 9 20 72, .tri 17 28 86, .tri 6 88 89, .tri 49 77 87, .tri 25 26 64, .tri 27 55 65, .tri 68 106 107, .s1 21, .edge 16 44, .edge 47 46, .edge 52 41, .edge 57 95, .edge 2 71, .edge 59 117, .s1 78, .edge 24 35, .edge 8 90, .edge 101 102]

theorem check_ud11Sub_r5_26 :
    checkUD11Bound ud11Sub_r5_26 ud11Cand_r5_26 24 = true := rfl

def ud11Cand_r5_27 : List Nat := [2, 6, 8, 9, 12, 16, 17, 18, 20, 21, 24, 28, 29, 30, 31, 34, 35, 36, 40, 41, 44, 45, 46, 47, 49, 51, 52, 53, 55, 57, 59, 66, 68, 70, 71, 72, 75, 76, 77, 82, 83, 86, 87, 88, 90, 92, 101, 102, 103, 104, 105, 106, 107, 108, 109, 111, 112, 113, 117]

def ud11Sub_r5_27 : UD11BoundTree :=
  .branch 103
    (.cover [.tri 12 105 106, .tri 70 108 109, .tri 8 9 36, .tri 16 17 44, .tri 49 77 87, .tri 28 29 111, .tri 30 41 88, .s1 6, .edge 52 53, .edge 66 55, .edge 90 101, .edge 18 46, .edge 35 24, .edge 47 86, .edge 57 68, .s1 107, .edge 117 59, .edge 2 112, .edge 113 31, .edge 71 72, .edge 82 83])
    (.branch 44
      (.cover [.tri 9 20 72, .tri 49 101 112, .tri 28 29 111, .tri 30 77 88, .tri 18 76 87, .tri 12 75 86, .tri 36 47 105, .tri 2 40 41, .tri 70 71 109, .tri 35 46 104, .edge 6 34, .s1 92, .s1 108, .edge 21 68, .s1 57, .edge 24 117, .s1 106, .edge 31 59, .edge 51 52, .s1 53, .edge 66 8, .s1 90])
      (.branch 112
        (.cover [.tri 20 31 83, .tri 68 106 107, .tri 34 45 108, .tri 17 28 86, .tri 18 76 87, .tri 8 55 66, .tri 36 47 105, .tri 35 46 104, .tri 40 51 109, .s1 16, .s1 21, .s1 57, .s1 90, .edge 53 52, .edge 41 88, .s1 77, .edge 6 75, .s1 102, .edge 12 70, .edge 59 117, .edge 24 82, .edge 71 72, .edge 9 92])
        (.cover [.tri 68 106 107, .tri 2 40 41, .tri 30 77 88, .tri 8 55 66, .tri 28 29 111, .tri 36 47 105, .tri 9 20 72, .tri 6 17 75, .tri 34 45 108, .tri 18 76 87, .tri 35 46 104, .tri 70 71 109, .s1 16, .s1 57, .s1 92, .edge 21 49, .edge 53 52, .edge 51 12, .edge 86 113, .edge 90 101, .s1 102, .edge 24 82, .edge 83 31, .edge 59 117])))

theorem check_ud11Sub_r5_27 :
    checkUD11Bound ud11Sub_r5_27 ud11Cand_r5_27 24 = true := rfl

def ud11Cand_r5_28 : List Nat := [2, 6, 8, 12, 16, 17, 18, 24, 25, 27, 28, 29, 30, 34, 35, 36, 37, 40, 41, 44, 45, 46, 49, 51, 52, 53, 55, 57, 59, 64, 65, 66, 68, 70, 71, 75, 76, 77, 82, 84, 86, 87, 88, 89, 90, 92, 95, 101, 104, 105, 106, 107, 108, 109, 111, 112, 113, 117, 119, 120]

def ud11Sub_r5_28 : UD11BoundTree :=
  .cover [.moser 76 105 36 66 104 75 37, .moser 28 65 112 27 55 29 111, .tri 6 88 89, .tri 49 77 87, .tri 2 40 41, .tri 68 106 107, .tri 16 17 44, .tri 34 45 108, .tri 70 71 109, .tri 46 57 120, .edge 18 101, .edge 59 117, .edge 84 95, .edge 90 8, .edge 35 24, .edge 82 30, .edge 92 64, .edge 25 119, .edge 53 52, .edge 51 12, .edge 86 113]

theorem check_ud11Sub_r5_28 :
    checkUD11Bound ud11Sub_r5_28 ud11Cand_r5_28 24 = true := rfl

def ud11Cand_r5_29 : List Nat := [2, 6, 8, 9, 12, 18, 21, 24, 25, 27, 28, 29, 30, 31, 34, 35, 36, 37, 40, 41, 46, 47, 49, 51, 52, 53, 57, 59, 64, 65, 66, 68, 70, 71, 72, 75, 76, 77, 78, 84, 86, 87, 88, 89, 90, 92, 95, 101, 103, 104, 105, 106, 108, 109, 111, 112, 117, 119, 120]

def ud11Sub_r5_29 : UD11BoundTree :=
  .cover [.moser 76 112 29 2 65 87 18, .moser 109 103 104 40 51 35 46, .tri 31 78 89, .tri 30 41 88, .tri 6 64 75, .tri 37 95 106, .tri 36 47 105, .edge 52 53, .edge 12 86, .edge 24 117, .edge 25 77, .edge 66 8, .edge 28 27, .edge 90 101, .edge 49 21, .edge 68 57, .edge 84 111, .edge 59 70, .edge 71 72, .edge 120 119, .edge 9 92, .edge 34 108]

theorem check_ud11Sub_r5_29 :
    checkUD11Bound ud11Sub_r5_29 ud11Cand_r5_29 24 = true := rfl

def ud11Cand_r5_30 : List Nat := [2, 6, 8, 9, 12, 16, 17, 21, 24, 25, 27, 28, 29, 30, 31, 34, 36, 37, 40, 41, 49, 51, 52, 53, 55, 59, 64, 65, 66, 68, 70, 71, 72, 75, 76, 77, 78, 82, 83, 86, 87, 88, 89, 90, 92, 95, 101, 102, 103, 105, 106, 107, 108, 111, 112, 113, 117, 119]

def ud11Sub_r5_30 : UD11BoundTree :=
  .branch 112
    (.cover [.tri 27 28 55, .tri 31 78 89, .tri 37 95 106, .tri 40 41 68, .tri 25 77 88, .tri 8 9 36, .tri 34 92 103, .tri 6 64 75, .s1 21, .s1 90, .s1 102, .edge 16 17, .edge 107 108, .s1 119, .edge 51 52, .edge 53 105, .edge 66 76, .edge 12 86, .edge 87 24, .edge 117 59, .edge 70 71, .edge 72 83, .s1 82])
    (.cover [.tri 8 55 66, .tri 17 28 86, .tri 12 105 106, .tri 53 64 111, .tri 9 36 37, .tri 6 88 89, .tri 30 31 113, .tri 49 77 87, .tri 29 40 92, .tri 75 102 103, .tri 2 65 76, .s1 95, .edge 21 68, .edge 16 27, .edge 41 52, .edge 51 78, .edge 90 101, .edge 107 108, .edge 34 72, .edge 119 25, .edge 83 82, .edge 24 117, .edge 59 70, .s1 71])

theorem check_ud11Sub_r5_30 :
    checkUD11Bound ud11Sub_r5_30 ud11Cand_r5_30 24 = true := rfl

def ud11Cand_r5_31 : List Nat := [2, 8, 9, 16, 18, 21, 24, 25, 27, 28, 29, 30, 31, 34, 35, 40, 41, 45, 47, 49, 51, 52, 53, 55, 57, 59, 65, 66, 68, 70, 71, 72, 77, 78, 82, 83, 84, 87, 88, 89, 90, 92, 95, 101, 104, 105, 106, 107, 108, 109, 111, 112, 113, 117, 119, 120]

def ud11Sub_r5_31 : UD11BoundTree :=
  .cover [.moser 28 65 112 27 55 29 111, .tri 30 31 113, .tri 25 77 88, .tri 45 83 84, .tri 66 104 105, .tri 2 40 41, .tri 68 106 107, .tri 51 109 120, .s1 16, .s1 47, .edge 21 49, .edge 52 53, .edge 57 95, .edge 59 117, .edge 78 89, .edge 82 24, .edge 87 18, .edge 101 90, .edge 35 8, .edge 70 71, .edge 72 9, .edge 92 34, .edge 108 119]

theorem check_ud11Sub_r5_31 :
    checkUD11Bound ud11Sub_r5_31 ud11Cand_r5_31 24 = true := rfl

def ud11Cand_r5_32 : List Nat := [2, 6, 8, 9, 12, 16, 17, 18, 21, 24, 25, 27, 28, 29, 30, 31, 34, 35, 36, 37, 40, 41, 45, 47, 49, 51, 52, 53, 55, 57, 59, 64, 65, 66, 68, 70, 71, 72, 76, 77, 78, 82, 83, 84, 86, 87, 88, 89, 90, 92, 95, 101, 102, 103, 104, 105, 106, 107, 108, 109, 111, 112, 113, 117, 119, 120]

def ud11Sub_r5_32 : UD11BoundTree :=
  .branch 111
    (.branch 109
      (.cover [.tri 17 18 45, .tri 27 55 65, .tri 34 92 103, .tri 31 78 89, .tri 41 52 104, .tri 68 106 107, .tri 36 47 105, .tri 25 77 88, .s1 6, .edge 12 86, .edge 21 49, .edge 72 9, .s1 119, .edge 117 24, .edge 82 30, .edge 57 95, .edge 2 76, .s1 37, .s1 87, .edge 66 8, .edge 90 101, .edge 102 113])
      (.cover [.tri 31 78 89, .tri 27 55 65, .tri 37 95 106, .tri 36 47 105, .tri 25 77 88, .tri 45 108 119, .tri 2 40 41, .tri 66 76 104, .tri 34 92 103, .edge 6 17, .edge 16 68, .edge 21 49, .s1 107, .edge 52 51, .edge 117 24, .edge 35 8, .edge 9 72, .edge 90 101, .edge 102 113, .edge 12 86, .edge 87 18, .edge 70 71, .edge 30 57, .edge 82 120]))
    (.branch 30
      (.cover [.moser 103 108 109 34 45 40 51, .tri 17 28 86, .tri 68 106 107, .tri 18 76 87, .tri 64 65 92, .tri 8 55 66, .tri 36 47 105, .edge 6 89, .edge 12 70, .edge 16 27, .edge 53 52, .edge 59 117, .s1 78, .edge 90 101, .s1 102, .edge 49 21, .edge 104 35, .edge 24 25, .edge 120 119, .edge 2 71, .edge 9 37, .edge 72 83, .edge 84 95])
      (.branch 109
        (.cover [.moser 76 112 29 2 65 87 18, .tri 27 28 55, .tri 41 52 104, .tri 34 92 103, .tri 45 83 84, .tri 31 78 89, .tri 25 77 88, .tri 8 9 36, .tri 37 95 106, .s1 72, .s1 119, .edge 57 68, .edge 21 49, .s1 107, .edge 59 117, .edge 24 82, .edge 66 105, .edge 12 86, .s1 47, .edge 17 6, .edge 53 64, .edge 90 101, .edge 102 113])
        (.branch 104
          (.cover [.tri 68 106 107, .tri 49 77 87, .tri 6 88 89, .tri 9 36 37, .tri 17 28 86, .tri 29 40 92, .tri 34 45 108, .tri 2 65 112, .s1 47, .edge 16 27, .edge 53 64, .edge 12 51, .edge 18 70, .edge 55 8, .edge 90 101, .edge 102 113, .edge 57 95, .edge 84 83, .edge 72 71, .edge 25 119, .edge 120 82, .edge 24 117, .edge 59 31, .s1 78])
          (.branch 103
            (.cover [.tri 31 78 89, .tri 17 28 86, .tri 18 29 87, .tri 49 101 112, .tri 25 77 88, .tri 36 47 105, .tri 8 55 66, .tri 37 95 106, .s1 113, .edge 6 64, .edge 12 70, .edge 35 24, .edge 53 52, .edge 59 117, .edge 84 83, .edge 90 27, .edge 16 68, .edge 41 2, .s1 65, .edge 57 120, .edge 82 71, .edge 72 9, .edge 107 108, .s1 119])
            (.branch 83
              (.cover [.moser 76 112 29 2 65 87 18, .tri 17 28 86, .tri 6 88 89, .tri 36 47 105, .tri 37 95 106, .tri 8 55 66, .tri 40 41 68, .edge 16 27, .edge 21 49, .edge 57 120, .edge 71 70, .edge 12 51, .edge 52 53, .edge 59 117, .edge 24 35, .edge 64 92, .edge 9 119, .edge 34 108, .s1 107, .edge 77 78, .edge 90 101, .edge 102 113])
              (.cover [.moser 76 112 29 2 65 87 18, .tri 17 28 86, .tri 45 108 119, .tri 8 55 66, .tri 36 47 105, .tri 25 77 88, .tri 31 78 89, .tri 37 95 106, .tri 40 41 68, .edge 16 27, .edge 57 120, .edge 84 21, .edge 90 101, .edge 49 107, .edge 102 113, .edge 6 64, .edge 53 52, .edge 51 12, .edge 9 92, .edge 34 35, .edge 72 71, .edge 70 59, .edge 82 24, .s1 117]))))))

theorem check_ud11Sub_r5_32 :
    checkUD11Bound ud11Sub_r5_32 ud11Cand_r5_32 25 = true := rfl

def ud11Cand_r5_33 : List Nat := [2, 6, 8, 9, 12, 16, 17, 18, 21, 24, 25, 27, 28, 29, 30, 31, 34, 35, 36, 37, 40, 41, 45, 47, 49, 51, 52, 53, 55, 57, 59, 64, 65, 66, 68, 70, 71, 72, 75, 76, 77, 78, 82, 83, 84, 86, 87, 88, 89, 90, 92, 95, 101, 102, 103, 104, 105, 106, 107, 108, 109, 111, 112, 113, 117, 119, 120]

def ud11Node_r5_33 : UD11BoundTree := .branch 75 ud11Sub_r5_31 ud11Sub_r5_32

theorem check_ud11Node_r5_33 :
    checkUD11Bound ud11Node_r5_33 ud11Cand_r5_33 25 = true :=
  checkUD11Bound_branch_eq ud11Cand_r5_31 ud11Cand_r5_32 24 rfl rfl rfl rfl check_ud11Sub_r5_31 check_ud11Sub_r5_32

def ud11Cand_r5_34 : List Nat := [2, 6, 8, 9, 12, 16, 17, 18, 21, 24, 25, 27, 28, 29, 30, 31, 34, 35, 36, 37, 40, 41, 45, 46, 47, 49, 51, 52, 53, 55, 57, 59, 64, 65, 66, 68, 70, 71, 72, 75, 76, 77, 78, 82, 83, 84, 86, 87, 88, 89, 90, 92, 95, 101, 102, 103, 104, 105, 106, 107, 108, 109, 111, 112, 113, 117, 119, 120]

def ud11Node_r5_34 : UD11BoundTree := .branch 46 ud11Sub_r5_30 ud11Node_r5_33

theorem check_ud11Node_r5_34 :
    checkUD11Bound ud11Node_r5_34 ud11Cand_r5_34 25 = true :=
  checkUD11Bound_branch_eq ud11Cand_r5_30 ud11Cand_r5_33 24 rfl rfl rfl rfl check_ud11Sub_r5_30 check_ud11Node_r5_33

def ud11Cand_r5_35 : List Nat := [2, 6, 8, 9, 12, 16, 17, 18, 21, 24, 25, 27, 28, 29, 30, 31, 34, 35, 36, 37, 40, 41, 44, 45, 46, 47, 49, 51, 52, 53, 55, 57, 59, 64, 65, 66, 68, 70, 71, 72, 75, 76, 77, 78, 82, 83, 84, 86, 87, 88, 89, 90, 92, 95, 101, 102, 103, 104, 105, 106, 107, 108, 109, 111, 112, 113, 117, 119, 120]

def ud11Node_r5_35 : UD11BoundTree := .branch 44 ud11Sub_r5_29 ud11Node_r5_34

theorem check_ud11Node_r5_35 :
    checkUD11Bound ud11Node_r5_35 ud11Cand_r5_35 25 = true :=
  checkUD11Bound_branch_eq ud11Cand_r5_29 ud11Cand_r5_34 24 rfl rfl rfl rfl check_ud11Sub_r5_29 check_ud11Node_r5_34

def ud11Cand_r5_36 : List Nat := [2, 6, 8, 9, 12, 16, 17, 18, 20, 21, 24, 25, 27, 28, 29, 30, 31, 34, 35, 36, 37, 40, 41, 44, 45, 46, 47, 49, 51, 52, 53, 55, 57, 59, 64, 65, 66, 68, 70, 71, 72, 75, 76, 77, 78, 82, 83, 84, 86, 87, 88, 89, 90, 92, 95, 101, 102, 103, 104, 105, 106, 107, 108, 109, 111, 112, 113, 117, 119, 120]

def ud11Node_r5_36 : UD11BoundTree := .branch 20 ud11Sub_r5_28 ud11Node_r5_35

theorem check_ud11Node_r5_36 :
    checkUD11Bound ud11Node_r5_36 ud11Cand_r5_36 25 = true :=
  checkUD11Bound_branch_eq ud11Cand_r5_28 ud11Cand_r5_35 24 rfl rfl rfl rfl check_ud11Sub_r5_28 check_ud11Node_r5_35

def ud11Cand_r5_37 : List Nat := [2, 6, 8, 9, 12, 16, 17, 18, 20, 21, 24, 25, 26, 27, 28, 29, 30, 31, 34, 35, 36, 37, 40, 41, 44, 45, 46, 47, 49, 51, 52, 53, 55, 57, 59, 64, 65, 66, 68, 70, 71, 72, 75, 76, 77, 78, 82, 83, 84, 86, 87, 88, 89, 90, 92, 95, 101, 102, 103, 104, 105, 106, 107, 108, 109, 111, 112, 113, 117, 119, 120]

def ud11Node_r5_37 : UD11BoundTree := .branch 26 ud11Sub_r5_27 ud11Node_r5_36

theorem check_ud11Node_r5_37 :
    checkUD11Bound ud11Node_r5_37 ud11Cand_r5_37 25 = true :=
  checkUD11Bound_branch_eq ud11Cand_r5_27 ud11Cand_r5_36 24 rfl rfl rfl rfl check_ud11Sub_r5_27 check_ud11Node_r5_36

def ud11Cand_r5_38 : List Nat := [2, 6, 8, 9, 12, 16, 17, 18, 20, 21, 24, 25, 26, 27, 28, 29, 30, 31, 34, 35, 36, 37, 40, 41, 44, 45, 46, 47, 49, 51, 52, 53, 55, 57, 59, 64, 65, 66, 68, 70, 71, 72, 75, 76, 77, 78, 81, 82, 83, 84, 86, 87, 88, 89, 90, 92, 95, 101, 102, 103, 104, 105, 106, 107, 108, 109, 111, 112, 113, 117, 119, 120]

def ud11Node_r5_38 : UD11BoundTree := .branch 81 ud11Sub_r5_26 ud11Node_r5_37

theorem check_ud11Node_r5_38 :
    checkUD11Bound ud11Node_r5_38 ud11Cand_r5_38 25 = true :=
  checkUD11Bound_branch_eq ud11Cand_r5_26 ud11Cand_r5_37 24 rfl rfl rfl rfl check_ud11Sub_r5_26 check_ud11Node_r5_37

def ud11Cand_r5_39 : List Nat := [2, 6, 8, 9, 12, 16, 17, 18, 20, 21, 24, 25, 26, 27, 28, 29, 30, 31, 34, 35, 36, 37, 40, 41, 44, 45, 46, 47, 48, 49, 51, 52, 53, 55, 57, 59, 64, 65, 66, 68, 70, 71, 72, 75, 76, 77, 78, 81, 82, 83, 84, 86, 87, 88, 89, 90, 92, 95, 101, 102, 103, 104, 105, 106, 107, 108, 109, 111, 112, 113, 117, 119, 120]

def ud11Node_r5_39 : UD11BoundTree := .branch 48 ud11Sub_r5_25 ud11Node_r5_38

theorem check_ud11Node_r5_39 :
    checkUD11Bound ud11Node_r5_39 ud11Cand_r5_39 25 = true :=
  checkUD11Bound_branch_eq ud11Cand_r5_25 ud11Cand_r5_38 24 rfl rfl rfl rfl check_ud11Sub_r5_25 check_ud11Node_r5_38

def ud11Cand_r5_40 : List Nat := [2, 6, 8, 9, 12, 16, 17, 18, 20, 21, 24, 25, 26, 27, 28, 29, 30, 31, 34, 35, 36, 37, 40, 41, 44, 45, 46, 47, 48, 49, 51, 52, 53, 55, 57, 59, 64, 65, 66, 68, 70, 71, 72, 75, 76, 77, 78, 79, 81, 82, 83, 84, 86, 87, 88, 89, 90, 92, 95, 101, 102, 103, 104, 105, 106, 107, 108, 109, 111, 112, 113, 117, 119, 120]

def ud11Node_r5_40 : UD11BoundTree := .branch 79 ud11Sub_r5_24 ud11Node_r5_39

theorem check_ud11Node_r5_40 :
    checkUD11Bound ud11Node_r5_40 ud11Cand_r5_40 25 = true :=
  checkUD11Bound_branch_eq ud11Cand_r5_24 ud11Cand_r5_39 24 rfl rfl rfl rfl check_ud11Sub_r5_24 check_ud11Node_r5_39

def ud11Cand_r5_41 : List Nat := [2, 6, 8, 9, 12, 14, 16, 17, 18, 20, 21, 24, 25, 26, 27, 28, 29, 30, 31, 34, 35, 36, 37, 40, 41, 44, 45, 46, 47, 48, 49, 51, 52, 53, 55, 57, 59, 64, 65, 66, 68, 70, 71, 72, 75, 76, 77, 78, 79, 81, 82, 83, 84, 86, 87, 88, 89, 90, 92, 95, 101, 102, 103, 104, 105, 106, 107, 108, 109, 111, 112, 113, 117, 119, 120]

def ud11Node_r5_41 : UD11BoundTree := .branch 14 ud11Sub_r5_23 ud11Node_r5_40

theorem check_ud11Node_r5_41 :
    checkUD11Bound ud11Node_r5_41 ud11Cand_r5_41 25 = true :=
  checkUD11Bound_branch_eq ud11Cand_r5_23 ud11Cand_r5_40 24 rfl rfl rfl rfl check_ud11Sub_r5_23 check_ud11Node_r5_40

def ud11Cand_r5_42 : List Nat := [2, 6, 8, 9, 12, 14, 16, 17, 18, 20, 21, 24, 25, 26, 27, 28, 29, 30, 31, 34, 35, 36, 37, 40, 41, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 55, 57, 59, 64, 65, 66, 68, 70, 71, 72, 75, 76, 77, 78, 79, 81, 82, 83, 84, 86, 87, 88, 89, 90, 92, 95, 101, 102, 103, 104, 105, 106, 107, 108, 109, 111, 112, 113, 117, 119, 120]

def ud11Node_r5_42 : UD11BoundTree := .branch 50 ud11Sub_r5_22 ud11Node_r5_41

theorem check_ud11Node_r5_42 :
    checkUD11Bound ud11Node_r5_42 ud11Cand_r5_42 25 = true :=
  checkUD11Bound_branch_eq ud11Cand_r5_22 ud11Cand_r5_41 24 rfl rfl rfl rfl check_ud11Sub_r5_22 check_ud11Node_r5_41

def ud11Cand_r5_43 : List Nat := [2, 6, 8, 9, 12, 14, 16, 17, 18, 20, 21, 24, 25, 26, 27, 28, 29, 30, 31, 34, 35, 36, 37, 40, 41, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 55, 57, 59, 64, 65, 66, 68, 70, 71, 72, 75, 76, 77, 78, 79, 81, 82, 83, 84, 86, 87, 88, 89, 90, 92, 95, 99, 101, 102, 103, 104, 105, 106, 107, 108, 109, 111, 112, 113, 117, 119, 120]

def ud11Node_r5_43 : UD11BoundTree := .branch 99 ud11Sub_r5_21 ud11Node_r5_42

theorem check_ud11Node_r5_43 :
    checkUD11Bound ud11Node_r5_43 ud11Cand_r5_43 25 = true :=
  checkUD11Bound_branch_eq ud11Cand_r5_21 ud11Cand_r5_42 24 rfl rfl rfl rfl check_ud11Sub_r5_21 check_ud11Node_r5_42

def ud11Cand_r5_44 : List Nat := [2, 6, 8, 9, 12, 13, 14, 16, 17, 18, 20, 21, 24, 25, 26, 27, 28, 29, 30, 31, 34, 35, 36, 37, 40, 41, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 55, 57, 59, 64, 65, 66, 68, 70, 71, 72, 75, 76, 77, 78, 79, 81, 82, 83, 84, 86, 87, 88, 89, 90, 92, 95, 99, 101, 102, 103, 104, 105, 106, 107, 108, 109, 111, 112, 113, 117, 119, 120]

def ud11Node_r5_44 : UD11BoundTree := .branch 13 ud11Sub_r5_20 ud11Node_r5_43

theorem check_ud11Node_r5_44 :
    checkUD11Bound ud11Node_r5_44 ud11Cand_r5_44 25 = true :=
  checkUD11Bound_branch_eq ud11Cand_r5_20 ud11Cand_r5_43 24 rfl rfl rfl rfl check_ud11Sub_r5_20 check_ud11Node_r5_43

def ud11Cand_r5_45 : List Nat := [2, 6, 8, 9, 12, 13, 14, 16, 17, 18, 20, 21, 24, 25, 26, 27, 28, 29, 30, 31, 34, 35, 36, 37, 40, 41, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 55, 57, 59, 64, 65, 66, 68, 70, 71, 72, 75, 76, 77, 78, 79, 81, 82, 83, 84, 86, 87, 88, 89, 90, 92, 95, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 111, 112, 113, 117, 119, 120]

def ud11Node_r5_45 : UD11BoundTree := .branch 100 ud11Sub_r5_19 ud11Node_r5_44

theorem check_ud11Node_r5_45 :
    checkUD11Bound ud11Node_r5_45 ud11Cand_r5_45 25 = true :=
  checkUD11Bound_branch_eq ud11Cand_r5_19 ud11Cand_r5_44 24 rfl rfl rfl rfl check_ud11Sub_r5_19 check_ud11Node_r5_44

def ud11Cand_r5_46 : List Nat := [2, 6, 7, 8, 9, 12, 13, 14, 16, 17, 18, 20, 21, 24, 25, 26, 27, 28, 29, 30, 31, 34, 35, 36, 37, 40, 41, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 55, 57, 59, 64, 65, 66, 68, 70, 71, 72, 75, 76, 77, 78, 79, 81, 82, 83, 84, 86, 87, 88, 89, 90, 92, 95, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 111, 112, 113, 117, 119, 120]

def ud11Node_r5_46 : UD11BoundTree := .branch 7 ud11Sub_r5_18 ud11Node_r5_45

theorem check_ud11Node_r5_46 :
    checkUD11Bound ud11Node_r5_46 ud11Cand_r5_46 25 = true :=
  checkUD11Bound_branch_eq ud11Cand_r5_18 ud11Cand_r5_45 24 rfl rfl rfl rfl check_ud11Sub_r5_18 check_ud11Node_r5_45

def ud11Cand_r5_47 : List Nat := [2, 6, 7, 8, 9, 12, 13, 14, 16, 17, 18, 20, 21, 24, 25, 26, 27, 28, 29, 30, 31, 34, 35, 36, 37, 40, 41, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 57, 59, 64, 65, 66, 68, 70, 71, 72, 75, 76, 77, 78, 79, 81, 82, 83, 84, 86, 87, 88, 89, 90, 92, 95, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 111, 112, 113, 117, 119, 120]

def ud11Node_r5_47 : UD11BoundTree := .branch 54 ud11Sub_r5_17 ud11Node_r5_46

theorem check_ud11Node_r5_47 :
    checkUD11Bound ud11Node_r5_47 ud11Cand_r5_47 25 = true :=
  checkUD11Bound_branch_eq ud11Cand_r5_17 ud11Cand_r5_46 24 rfl rfl rfl rfl check_ud11Sub_r5_17 check_ud11Node_r5_46

def ud11Cand_r5_48 : List Nat := [9, 16, 17, 20, 21, 23, 25, 26, 27, 28, 29, 30, 31, 32, 33, 36, 37, 40, 41, 44, 45, 46, 47, 48, 49, 50, 53, 54, 55, 57, 60, 61, 64, 66, 68, 72, 75, 77, 78, 79, 80, 81, 83, 84, 85, 86, 88, 91, 92, 95, 96, 100, 101, 102, 103, 104, 105, 108, 109, 111, 112, 113, 115, 116, 119, 120]

def ud11Sub_r5_48 : UD11BoundTree :=
  .cover [.moser 54 80 17 53 81 44 16, .moser 64 119 9 25 26 91 92, .moser 49 78 20 50 77 48 21, .moser 112 28 86 111 29 113 85, .tri 40 41 68, .tri 60 61 88, .tri 75 102 103, .tri 36 47 105, .tri 45 83 84, .tri 57 95 96, .tri 46 104 115, .edge 23 116, .edge 30 31, .edge 32 79, .edge 33 72, .edge 37 100, .s1 101, .edge 66 55, .edge 27 120, .edge 108 109]

theorem check_ud11Sub_r5_48 :
    checkUD11Bound ud11Sub_r5_48 ud11Cand_r5_48 24 = true := rfl

def ud11Cand_r5_49 : List Nat := [6, 8, 16, 17, 18, 20, 21, 23, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 40, 41, 44, 46, 47, 48, 49, 53, 54, 55, 57, 59, 60, 64, 65, 66, 68, 70, 72, 75, 77, 78, 79, 83, 84, 85, 86, 88, 89, 90, 91, 92, 95, 96, 100, 101, 102, 103, 104, 105, 109, 111, 112, 113, 115, 116, 117]

def ud11Sub_r5_49 : UD11BoundTree :=
  .branch 48
    (.cover [.moser 65 91 28 64 92 55 27, .moser 112 46 57 84 85 29 30, .tri 40 41 68, .tri 66 104 105, .tri 8 35 36, .tri 75 102 103, .tri 33 34 72, .tri 6 88 89, .tri 77 115 116, .tri 32 79 90, .tri 16 17 44, .s1 23, .s1 60, .edge 53 54, .edge 78 31, .s1 83, .s1 113, .edge 95 96, .edge 101 18, .edge 70 109])
    (.cover [.moser 17 54 101 16 44 18 100, .moser 65 91 28 64 92 55 27, .moser 112 31 83 113 30 111 84, .tri 33 34 72, .tri 57 95 96, .tri 40 41 68, .tri 20 102 103, .tri 47 85 86, .tri 35 46 109, .tri 36 37 75, .tri 6 88 89, .tri 66 104 105, .tri 23 116 117, .tri 21 32 79, .s1 29, .s1 53, .edge 70 59, .edge 78 77, .s1 115, .edge 49 60, .edge 8 90])

theorem check_ud11Sub_r5_49 :
    checkUD11Bound ud11Sub_r5_49 ud11Cand_r5_49 24 = true := rfl

def ud11Cand_r5_50 : List Nat := [8, 9, 16, 17, 18, 20, 21, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 40, 41, 44, 45, 46, 48, 49, 50, 54, 55, 57, 59, 60, 61, 65, 66, 68, 70, 72, 75, 79, 80, 81, 83, 84, 85, 86, 88, 89, 90, 91, 92, 95, 96, 100, 101, 102, 103, 104, 108, 109, 111, 112, 113, 120]

def ud11Sub_r5_50 : UD11BoundTree :=
  .cover [.moser 75 9 20 36 37 102 103, .moser 60 89 31 61 88 59 32, .moser 17 54 101 16 44 18 100, .moser 28 65 112 27 55 29 111, .tri 8 90 91, .tri 21 48 49, .tri 40 41 68, .tri 33 34 72, .tri 85 86 113, .tri 45 83 84, .tri 57 95 96, .tri 35 46 104, .tri 70 108 109, .s1 30, .s1 50, .s1 66, .edge 25 26, .edge 79 80, .edge 92 81, .s1 120]

theorem check_ud11Sub_r5_50 :
    checkUD11Bound ud11Sub_r5_50 ud11Cand_r5_50 24 = true := rfl

def ud11Cand_r5_51 : List Nat := [6, 8, 9, 16, 17, 20, 21, 23, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 36, 37, 40, 41, 44, 48, 49, 50, 53, 54, 55, 59, 60, 61, 64, 65, 66, 68, 70, 72, 75, 77, 78, 79, 80, 81, 83, 86, 88, 89, 90, 91, 92, 95, 96, 100, 101, 102, 103, 105, 108, 111, 112, 113, 117]

def ud11Sub_r5_51 : UD11BoundTree :=
  .cover [.moser 54 80 17 53 81 44 16, .moser 28 65 112 27 55 29 111, .moser 9 64 75 91 92 36 37, .moser 6 61 72 88 89 33 34, .moser 49 78 20 50 77 48 21, .tri 40 41 68, .tri 30 31 113, .tri 32 59 60, .edge 70 108, .edge 83 25, .edge 26 95, .s1 96, .edge 86 23, .edge 100 101, .edge 102 103, .edge 105 66, .edge 8 90, .edge 79 117]

theorem check_ud11Sub_r5_51 :
    checkUD11Bound ud11Sub_r5_51 ud11Cand_r5_51 24 = true := rfl

def ud11Cand_r5_52 : List Nat := [6, 8, 9, 16, 17, 18, 20, 21, 23, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 40, 41, 44, 45, 47, 48, 49, 50, 53, 54, 55, 57, 59, 60, 61, 64, 65, 66, 68, 70, 72, 75, 77, 78, 79, 80, 81, 83, 84, 85, 86, 88, 89, 90, 91, 92, 95, 96, 100, 101, 102, 103, 104, 105, 108, 109, 111, 112, 113, 115, 117, 120]

def ud11Sub_r5_52 : UD11BoundTree :=
  .branch 26
    (.cover [.moser 54 80 17 53 81 44 16, .moser 112 28 86 111 29 113 85, .tri 18 100 101, .tri 70 108 109, .tri 40 41 68, .tri 8 55 66, .tri 36 47 105, .tri 30 77 88, .tri 32 79 90, .tri 48 59 117, .tri 20 31 83, .tri 9 61 72, .tri 23 34 92, .tri 33 91 102, .tri 21 103 104, .s1 35, .s1 45, .edge 6 75, .edge 50 49, .s1 60, .edge 96 57, .s1 115])
    (.branch 17
      (.cover [.moser 20 61 89 72 9 31 78, .moser 117 111 112 48 59 54 65, .tri 70 108 109, .tri 36 47 105, .tri 8 55 66, .tri 27 85 96, .tri 50 102 113, .tri 25 77 88, .tri 29 30 57, .tri 40 41 68, .tri 23 81 92, .tri 21 103 104, .tri 32 79 90, .s1 115, .s1 120, .edge 35 34, .edge 33 91, .edge 37 95, .edge 53 64, .edge 60 49, .s1 101, .edge 83 84])
      (.branch 81
        (.cover [.moser 6 61 72 88 89 33 34, .moser 75 9 20 36 37 102 103, .moser 31 60 112 32 59 30 113, .tri 57 95 96, .tri 66 104 105, .tri 8 90 91, .tri 40 41 68, .tri 44 45 83, .tri 47 85 86, .tri 48 100 111, .tri 49 50 77, .tri 78 79 117, .tri 27 28 55, .s1 101, .s1 115, .edge 16 109, .s1 35, .s1 108, .edge 21 84, .edge 25 64, .s1 65])
        (.branch 79
          (.cover [.moser 6 61 72 88 89 33 34, .moser 9 64 75 91 92 36 37, .moser 85 111 48 84 112 86 47, .tri 57 95 96, .tri 18 100 101, .tri 70 108 109, .tri 49 50 77, .tri 20 102 103, .tri 44 45 83, .tri 30 31 113, .tri 8 55 66, .s1 23, .s1 25, .s1 120, .edge 28 29, .edge 35 104, .s1 115, .edge 40 41, .edge 59 60, .edge 65 54, .edge 53 105])
          (.branch 20
            (.cover [.moser 65 91 28 64 92 55 27, .tri 40 41 68, .tri 66 104 105, .tri 8 35 36, .tri 70 108 109, .tri 6 33 34, .tri 16 44 54, .tri 25 77 88, .tri 37 89 100, .tri 50 61 113, .tri 57 95 96, .tri 32 59 60, .tri 29 30 112, .s1 115, .s1 120, .edge 49 101, .s1 90, .edge 18 45, .edge 75 86, .edge 23 117, .edge 80 53, .edge 85 84, .s1 111])
            (.branch 111
              (.cover [.moser 6 61 72 88 89 33 34, .tri 70 108 109, .tri 40 41 68, .tri 57 95 96, .tri 47 85 86, .tri 30 31 113, .tri 16 44 54, .tri 27 55 65, .tri 50 77 78, .tri 66 104 105, .tri 36 37 75, .tri 9 91 92, .s1 25, .s1 80, .s1 120, .edge 23 117, .edge 35 8, .edge 115 32, .edge 60 49, .edge 21 103, .edge 45 18, .edge 90 101, .s1 102])
              (.branch 88
                (.cover [.moser 65 91 28 64 92 55 27, .moser 84 113 44 85 112 83 45, .tri 57 95 96, .tri 31 32 59, .tri 33 34 72, .tri 70 108 109, .tri 66 104 105, .tri 75 102 103, .tri 47 48 86, .tri 18 100 101, .s1 115, .s1 120, .edge 23 117, .edge 29 40, .edge 35 8, .s1 90, .edge 9 37, .edge 78 50, .edge 49 21, .edge 68 16, .edge 54 53, .s1 80])
                (.cover [.moser 65 91 28 64 92 55 27, .moser 31 60 112 32 59 30 113, .tri 40 41 68, .tri 57 95 96, .tri 70 108 109, .tri 16 44 54, .tri 45 83 84, .tri 47 85 86, .tri 6 33 34, .tri 75 102 103, .tri 9 61 72, .tri 8 35 36, .tri 66 104 105, .tri 21 48 49, .tri 50 77 78, .tri 37 89 100, .s1 25, .s1 115, .s1 120, .edge 23 117, .edge 29 18, .edge 53 80, .edge 90 101])))))))

theorem check_ud11Sub_r5_52 :
    checkUD11Bound ud11Sub_r5_52 ud11Cand_r5_52 25 = true := rfl

def ud11Cand_r5_53 : List Nat := [6, 8, 9, 16, 17, 18, 20, 21, 23, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 40, 41, 44, 45, 46, 47, 48, 49, 50, 53, 54, 55, 57, 59, 60, 61, 64, 65, 66, 68, 70, 72, 75, 77, 78, 79, 80, 81, 83, 84, 85, 86, 88, 89, 90, 91, 92, 95, 96, 100, 101, 102, 103, 104, 105, 108, 109, 111, 112, 113, 115, 117, 120]

def ud11Node_r5_53 : UD11BoundTree := .branch 46 ud11Sub_r5_51 ud11Sub_r5_52

theorem check_ud11Node_r5_53 :
    checkUD11Bound ud11Node_r5_53 ud11Cand_r5_53 25 = true :=
  checkUD11Bound_branch_eq ud11Cand_r5_51 ud11Cand_r5_52 24 rfl rfl rfl rfl check_ud11Sub_r5_51 check_ud11Sub_r5_52

def ud11Cand_r5_54 : List Nat := [6, 8, 9, 16, 17, 18, 20, 21, 23, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 40, 41, 44, 45, 46, 47, 48, 49, 50, 53, 54, 55, 57, 59, 60, 61, 64, 65, 66, 68, 70, 72, 75, 77, 78, 79, 80, 81, 83, 84, 85, 86, 88, 89, 90, 91, 92, 95, 96, 100, 101, 102, 103, 104, 105, 108, 109, 111, 112, 113, 115, 116, 117, 120]

def ud11Node_r5_54 : UD11BoundTree := .branch 116 ud11Sub_r5_50 ud11Node_r5_53

theorem check_ud11Node_r5_54 :
    checkUD11Bound ud11Node_r5_54 ud11Cand_r5_54 25 = true :=
  checkUD11Bound_branch_eq ud11Cand_r5_50 ud11Cand_r5_53 24 rfl rfl rfl rfl check_ud11Sub_r5_50 check_ud11Node_r5_53

def ud11Cand_r5_55 : List Nat := [6, 8, 9, 16, 17, 18, 20, 21, 23, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 40, 41, 44, 45, 46, 47, 48, 49, 50, 53, 54, 55, 57, 59, 60, 61, 64, 65, 66, 68, 70, 72, 75, 77, 78, 79, 80, 81, 83, 84, 85, 86, 88, 89, 90, 91, 92, 95, 96, 100, 101, 102, 103, 104, 105, 108, 109, 111, 112, 113, 115, 116, 117, 119, 120]

def ud11Node_r5_55 : UD11BoundTree := .branch 119 ud11Sub_r5_49 ud11Node_r5_54

theorem check_ud11Node_r5_55 :
    checkUD11Bound ud11Node_r5_55 ud11Cand_r5_55 25 = true :=
  checkUD11Bound_branch_eq ud11Cand_r5_49 ud11Cand_r5_54 24 rfl rfl rfl rfl check_ud11Sub_r5_49 check_ud11Node_r5_54

def ud11Cand_r5_56 : List Nat := [6, 7, 8, 9, 16, 17, 18, 20, 21, 23, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 40, 41, 44, 45, 46, 47, 48, 49, 50, 53, 54, 55, 57, 59, 60, 61, 64, 65, 66, 68, 70, 72, 75, 77, 78, 79, 80, 81, 83, 84, 85, 86, 88, 89, 90, 91, 92, 95, 96, 100, 101, 102, 103, 104, 105, 108, 109, 111, 112, 113, 115, 116, 117, 119, 120]

def ud11Node_r5_56 : UD11BoundTree := .branch 7 ud11Sub_r5_48 ud11Node_r5_55

theorem check_ud11Node_r5_56 :
    checkUD11Bound ud11Node_r5_56 ud11Cand_r5_56 25 = true :=
  checkUD11Bound_branch_eq ud11Cand_r5_48 ud11Cand_r5_55 24 rfl rfl rfl rfl check_ud11Sub_r5_48 check_ud11Node_r5_55

def ud11Cand_r5_57 : List Nat := [2, 6, 7, 8, 9, 12, 14, 16, 17, 18, 23, 24, 28, 29, 30, 31, 32, 33, 35, 36, 41, 44, 46, 47, 48, 49, 50, 52, 53, 54, 55, 57, 59, 60, 61, 66, 68, 70, 71, 72, 77, 79, 80, 81, 82, 83, 85, 86, 87, 88, 90, 91, 96, 100, 101, 105, 106, 107, 108, 109, 111, 113, 115, 116, 117]

def ud11Sub_r5_57 : UD11BoundTree :=
  .branch 8
    (.cover [.moser 17 54 101 16 44 18 100, .moser 116 24 87 117 23 115 77, .tri 31 32 59, .tri 70 108 109, .tri 14 72 83, .tri 50 61 113, .tri 46 47 85, .tri 12 105 106, .tri 33 96 107, .tri 52 79 80, .tri 28 29 111, .tri 30 41 88, .s1 2, .s1 6, .edge 49 48, .s1 86, .edge 53 81, .s1 82, .edge 57 68])
    (.cover [.moser 17 54 101 16 44 18 100, .moser 70 117 23 7 59 81 12, .moser 87 116 47 77 115 86 48, .tri 32 79 90, .tri 35 46 109, .tri 28 29 111, .tri 52 53 80, .tri 2 60 71, .tri 9 61 72, .tri 30 41 88, .tri 68 106 107, .edge 6 33, .s1 91, .edge 24 82, .edge 36 105, .edge 49 50, .edge 57 96, .edge 85 113, .edge 31 83, .edge 55 66, .edge 14 108])

theorem check_ud11Sub_r5_57 :
    checkUD11Bound ud11Sub_r5_57 ud11Cand_r5_57 24 = true := rfl

def ud11Cand_r5_58 : List Nat := [2, 6, 8, 9, 12, 14, 16, 20, 21, 23, 24, 28, 30, 31, 32, 33, 34, 35, 36, 40, 41, 44, 47, 48, 49, 50, 51, 52, 53, 54, 55, 57, 59, 60, 61, 66, 68, 71, 72, 75, 77, 79, 80, 82, 83, 85, 86, 88, 90, 91, 92, 96, 102, 104, 105, 106, 107, 108, 109, 111, 113, 115, 116, 117]

def ud11Sub_r5_58 : UD11BoundTree :=
  .cover [.moser 41 77 115 88 30 52 104, .moser 61 102 20 113 50 72 9, .tri 28 80 91, .tri 8 55 66, .tri 2 60 71, .tri 31 32 59, .tri 40 51 109, .tri 21 48 49, .tri 12 75 86, .tri 36 47 105, .tri 23 34 92, .tri 14 107 108, .tri 44 82 83, .tri 16 68 79, .tri 54 106 117, .s1 90, .edge 24 35, .edge 57 96, .s1 85, .edge 33 6, .edge 111 53, .s1 116]

theorem check_ud11Sub_r5_58 :
    checkUD11Bound ud11Sub_r5_58 ud11Cand_r5_58 24 = true := rfl

def ud11Cand_r5_59 : List Nat := [2, 6, 7, 8, 9, 14, 16, 17, 20, 21, 24, 28, 29, 30, 31, 32, 33, 34, 35, 36, 40, 41, 44, 45, 46, 47, 48, 49, 52, 53, 54, 55, 57, 59, 60, 61, 66, 68, 71, 72, 76, 77, 79, 80, 82, 83, 85, 87, 88, 90, 91, 92, 96, 100, 101, 102, 104, 107, 108, 109, 111, 113, 115, 116, 117]

def ud11Sub_r5_59 : UD11BoundTree :=
  .cover [.moser 41 77 115 88 30 52 104, .moser 91 17 44 28 80 102 33, .tri 29 40 92, .tri 34 45 108, .tri 35 46 109, .tri 8 55 66, .tri 2 60 71, .tri 9 61 72, .tri 53 100 111, .tri 20 31 83, .tri 32 79 90, .tri 7 59 117, .tri 21 48 49, .edge 6 116, .edge 14 107, .edge 36 47, .edge 76 87, .edge 24 82, .edge 101 54, .edge 113 85, .edge 16 68, .edge 57 96]

theorem check_ud11Sub_r5_59 :
    checkUD11Bound ud11Sub_r5_59 ud11Cand_r5_59 24 = true := rfl

def ud11Cand_r5_60 : List Nat := [2, 6, 7, 8, 9, 16, 17, 20, 21, 23, 24, 28, 29, 30, 31, 32, 33, 34, 35, 36, 40, 41, 44, 45, 46, 47, 48, 49, 50, 51, 55, 57, 59, 60, 61, 66, 68, 70, 71, 72, 75, 76, 77, 79, 82, 83, 85, 86, 87, 88, 90, 91, 92, 96, 101, 102, 104, 106, 107, 108, 109, 113, 115, 117]

def ud11Sub_r5_60 : UD11BoundTree :=
  .cover [.moser 71 108 34 70 109 72 33, .tri 2 40 41, .tri 68 106 107, .tri 9 91 92, .tri 23 24 117, .tri 29 30 57, .tri 44 82 83, .tri 60 61 88, .tri 31 32 59, .tri 6 17 75, .tri 7 8 90, .tri 66 76 104, .tri 77 87 115, .tri 20 21 48, .tri 50 102 113, .tri 47 85 86, .s1 96, .edge 16 79, .s1 51, .edge 28 55, .edge 36 35, .edge 45 46, .edge 49 101]

theorem check_ud11Sub_r5_60 :
    checkUD11Bound ud11Sub_r5_60 ud11Cand_r5_60 24 = true := rfl

def ud11Cand_r5_61 : List Nat := [2, 6, 14, 16, 17, 20, 21, 23, 24, 28, 29, 30, 31, 32, 33, 34, 40, 41, 44, 45, 46, 47, 48, 49, 50, 51, 52, 54, 57, 59, 61, 68, 70, 72, 75, 76, 77, 79, 80, 81, 82, 83, 85, 86, 87, 88, 92, 96, 100, 101, 102, 104, 105, 106, 107, 108, 109, 111, 113, 115, 116, 117]

def ud11Sub_r5_61 : UD11BoundTree :=
  .cover [.moser 41 77 115 88 30 52 104, .tri 31 32 59, .tri 47 105 116, .tri 40 51 109, .tri 50 61 113, .tri 21 68 79, .tri 23 24 117, .tri 29 81 92, .tri 17 28 80, .tri 48 100 111, .tri 20 72 83, .tri 6 33 34, .tri 14 107 108, .tri 44 54 82, .s1 70, .s1 106, .edge 16 85, .edge 45 46, .edge 57 96, .edge 2 76, .edge 49 87, .edge 86 75, .edge 101 102]

theorem check_ud11Sub_r5_61 :
    checkUD11Bound ud11Sub_r5_61 ud11Cand_r5_61 24 = true := rfl

def ud11Cand_r5_62 : List Nat := [2, 9, 14, 16, 17, 20, 21, 24, 28, 29, 30, 31, 32, 36, 40, 41, 44, 46, 47, 48, 49, 50, 51, 52, 54, 55, 57, 59, 60, 61, 66, 68, 70, 71, 75, 76, 77, 79, 80, 81, 82, 83, 85, 86, 87, 88, 90, 91, 96, 100, 101, 102, 104, 105, 106, 107, 109, 111, 113, 115, 116, 117]

def ud11Sub_r5_62 : UD11BoundTree :=
  .branch 104
    (.cover [.tri 40 51 109, .tri 2 60 71, .tri 32 79 90, .tri 28 80 91, .tri 68 106 107, .tri 29 30 57, .tri 54 81 82, .tri 16 17 44, .tri 20 31 83, .tri 48 100 111, .tri 47 85 86, .tri 49 77 87, .tri 50 61 113, .s1 14, .s1 55, .s1 96, .edge 9 36, .s1 88, .edge 24 117, .s1 116, .edge 59 70, .edge 75 102, .s1 101])
    (.cover [.moser 87 116 47 77 115 86 48, .tri 70 71 109, .tri 2 40 41, .tri 60 61 88, .tri 29 30 57, .tri 31 32 59, .tri 51 52 79, .tri 28 80 91, .tri 50 102 113, .tri 54 81 82, .tri 16 17 44, .tri 68 106 107, .edge 24 117, .edge 46 85, .s1 96, .edge 55 66, .edge 14 83, .edge 76 75, .edge 90 101, .edge 49 21, .edge 20 9, .edge 36 105, .edge 100 111])

theorem check_ud11Sub_r5_62 :
    checkUD11Bound ud11Sub_r5_62 ud11Cand_r5_62 24 = true := rfl

def ud11Cand_r5_63 : List Nat := [2, 6, 7, 9, 14, 16, 17, 23, 24, 28, 29, 30, 31, 32, 33, 35, 36, 40, 41, 44, 45, 46, 50, 51, 52, 54, 55, 57, 60, 61, 66, 68, 70, 71, 72, 75, 76, 77, 79, 80, 81, 82, 83, 85, 88, 90, 91, 92, 96, 101, 102, 104, 105, 107, 108, 109, 113, 115, 116]

def ud11Sub_r5_63 : UD11BoundTree :=
  .cover [.moser 41 77 115 88 30 52 104, .moser 91 17 44 28 80 102 33, .tri 32 79 90, .tri 2 60 71, .tri 9 61 72, .tri 29 40 92, .tri 54 81 82, .tri 14 107 108, .tri 35 46 109, .s1 101, .edge 24 23, .edge 45 83, .edge 31 113, .edge 50 51, .edge 55 66, .edge 70 7, .edge 76 75, .edge 6 116, .edge 36 105, .edge 16 68, .edge 57 96, .s1 85]

theorem check_ud11Sub_r5_63 :
    checkUD11Bound ud11Sub_r5_63 ud11Cand_r5_63 24 = true := rfl

def ud11Cand_r5_64 : List Nat := [2, 6, 7, 9, 14, 16, 17, 20, 23, 24, 28, 29, 30, 31, 32, 33, 36, 40, 44, 45, 47, 49, 50, 51, 54, 55, 57, 59, 60, 61, 68, 70, 71, 72, 75, 77, 79, 80, 81, 82, 83, 85, 86, 87, 88, 90, 91, 92, 96, 100, 101, 102, 106, 107, 108, 109, 111, 113, 116, 117]

def ud11Sub_r5_64 : UD11BoundTree :=
  .cover [.moser 61 102 20 113 50 72 9, .tri 40 51 109, .tri 2 60 71, .tri 31 32 59, .tri 30 77 88, .tri 14 107 108, .tri 16 68 79, .tri 44 45 83, .tri 54 106 117, .tri 47 85 86, .tri 6 17 75, .tri 28 80 91, .tri 23 81 92, .s1 36, .s1 55, .s1 116, .edge 33 96, .edge 57 29, .edge 70 7, .edge 82 24, .edge 87 49, .edge 90 101, .edge 100 111]

theorem check_ud11Sub_r5_64 :
    checkUD11Bound ud11Sub_r5_64 ud11Cand_r5_64 24 = true := rfl

def ud11Cand_r5_65 : List Nat := [2, 6, 7, 9, 14, 16, 17, 20, 21, 23, 24, 28, 29, 30, 31, 32, 33, 35, 36, 40, 41, 44, 45, 46, 47, 49, 50, 51, 52, 54, 55, 57, 59, 60, 61, 66, 68, 70, 71, 72, 75, 76, 77, 79, 80, 81, 82, 83, 85, 86, 87, 88, 90, 91, 92, 96, 100, 101, 102, 105, 106, 107, 108, 109, 111, 113, 115, 116, 117]

def ud11Sub_r5_65 : UD11BoundTree :=
  .branch 79
    (.cover [.moser 61 102 20 113 50 72 9, .tri 2 40 41, .tri 23 81 92, .tri 7 59 70, .tri 28 29 111, .tri 35 46 109, .tri 47 85 86, .tri 6 17 75, .tri 14 107 108, .tri 44 45 83, .tri 77 115 116, .edge 31 30, .edge 55 66, .edge 57 96, .edge 76 87, .edge 24 82, .edge 91 33, .edge 71 60, .edge 49 101, .s1 100, .edge 54 106, .edge 88 36, .s1 105])
    (.branch 77
      (.cover [.moser 91 17 44 28 80 102 33, .tri 36 47 105, .tri 85 86 113, .tri 9 61 72, .tri 20 31 83, .tri 23 24 117, .tri 29 81 92, .tri 32 59 60, .tri 2 40 41, .tri 68 106 107, .tri 35 46 109, .s1 21, .s1 55, .edge 16 54, .edge 45 108, .edge 51 52, .edge 57 96, .edge 82 71, .edge 70 7, .edge 6 75, .s1 76, .edge 90 101, .edge 100 111])
      (.branch 44
        (.cover [.tri 28 80 91, .tri 9 20 72, .tri 23 81 92, .tri 47 85 86, .tri 29 30 57, .tri 40 41 68, .tri 35 46 109, .tri 2 60 71, .tri 31 32 59, .s1 96, .edge 21 49, .edge 111 100, .edge 101 90, .edge 24 87, .edge 51 50, .edge 61 88, .edge 36 75, .edge 6 7, .edge 70 108, .edge 76 66, .edge 14 52, .edge 115 116, .edge 105 106, .s1 117])
        (.branch 109
          (.cover [.moser 61 102 20 113 50 72 9, .tri 36 47 105, .tri 30 41 88, .tri 68 106 107, .tri 54 81 82, .tri 23 24 117, .tri 31 32 59, .tri 6 17 75, .tri 28 80 91, .edge 21 49, .edge 33 96, .edge 45 83, .edge 55 66, .edge 14 52, .edge 60 2, .edge 85 86, .edge 92 29, .edge 57 115, .s1 116, .edge 87 76, .edge 7 90, .edge 101 100, .s1 111])
          (.branch 29
            (.cover [.moser 61 102 20 113 50 72 9, .tri 23 24 117, .tri 31 32 59, .tri 2 60 71, .tri 33 96 107, .tri 47 85 86, .tri 6 17 75, .edge 51 52, .edge 55 66, .edge 76 7, .edge 70 108, .edge 14 83, .edge 45 46, .edge 35 36, .edge 80 91, .edge 82 54, .edge 16 68, .edge 21 49, .edge 41 88, .edge 90 101, .s1 100, .edge 106 105, .edge 115 116])
            (.branch 17
              (.cover [.moser 61 102 20 113 50 72 9, .tri 46 47 85, .tri 23 81 92, .tri 14 107 108, .tri 54 106 117, .tri 7 59 70, .tri 40 41 68, .tri 2 60 71, .edge 51 52, .edge 55 66, .edge 76 87, .edge 111 83, .edge 21 49, .edge 101 90, .edge 91 33, .edge 96 57, .edge 24 35, .edge 82 30, .edge 31 32, .edge 88 36, .edge 105 116, .s1 115])
              (.branch 7
                (.cover [.moser 61 102 20 113 50 72 9, .tri 28 80 91, .tri 23 81 92, .tri 2 60 71, .tri 30 41 88, .tri 33 96 107, .tri 36 47 105, .tri 46 57 115, .s1 116, .edge 55 66, .edge 75 86, .edge 85 16, .edge 24 87, .edge 31 32, .edge 21 49, .edge 40 51, .edge 52 14, .edge 68 106, .edge 108 45, .edge 54 82, .edge 83 111, .edge 100 101])
                (.cover [.moser 61 102 20 113 50 72 9, .tri 28 80 91, .tri 23 81 92, .tri 47 85 86, .tri 33 96 107, .tri 46 57 115, .tri 54 106 117, .tri 31 32 59, .tri 2 60 71, .tri 30 41 88, .edge 16 68, .edge 21 49, .edge 40 51, .edge 52 14, .edge 55 66, .edge 70 108, .edge 45 83, .edge 82 24, .edge 35 36, .edge 87 76, .edge 75 6, .edge 90 101, .edge 100 111, .edge 105 116])))))))

theorem check_ud11Sub_r5_65 :
    checkUD11Bound ud11Sub_r5_65 ud11Cand_r5_65 25 = true := rfl

def ud11Cand_r5_66 : List Nat := [2, 6, 7, 9, 14, 16, 17, 20, 21, 23, 24, 28, 29, 30, 31, 32, 33, 35, 36, 40, 41, 44, 45, 46, 47, 49, 50, 51, 52, 54, 55, 57, 59, 60, 61, 66, 68, 70, 71, 72, 75, 76, 77, 79, 80, 81, 82, 83, 85, 86, 87, 88, 90, 91, 92, 96, 100, 101, 102, 104, 105, 106, 107, 108, 109, 111, 113, 115, 116, 117]

def ud11Node_r5_66 : UD11BoundTree := .branch 104 ud11Sub_r5_64 ud11Sub_r5_65

theorem check_ud11Node_r5_66 :
    checkUD11Bound ud11Node_r5_66 ud11Cand_r5_66 25 = true :=
  checkUD11Bound_branch_eq ud11Cand_r5_64 ud11Cand_r5_65 24 rfl rfl rfl rfl check_ud11Sub_r5_64 check_ud11Sub_r5_65

def ud11Cand_r5_67 : List Nat := [2, 6, 7, 9, 14, 16, 17, 20, 21, 23, 24, 28, 29, 30, 31, 32, 33, 35, 36, 40, 41, 44, 45, 46, 47, 48, 49, 50, 51, 52, 54, 55, 57, 59, 60, 61, 66, 68, 70, 71, 72, 75, 76, 77, 79, 80, 81, 82, 83, 85, 86, 87, 88, 90, 91, 92, 96, 100, 101, 102, 104, 105, 106, 107, 108, 109, 111, 113, 115, 116, 117]

def ud11Node_r5_67 : UD11BoundTree := .branch 48 ud11Sub_r5_63 ud11Node_r5_66

theorem check_ud11Node_r5_67 :
    checkUD11Bound ud11Node_r5_67 ud11Cand_r5_67 25 = true :=
  checkUD11Bound_branch_eq ud11Cand_r5_63 ud11Cand_r5_66 24 rfl rfl rfl rfl check_ud11Sub_r5_63 check_ud11Node_r5_66

def ud11Cand_r5_68 : List Nat := [2, 6, 7, 9, 14, 16, 17, 20, 21, 23, 24, 28, 29, 30, 31, 32, 33, 34, 35, 36, 40, 41, 44, 45, 46, 47, 48, 49, 50, 51, 52, 54, 55, 57, 59, 60, 61, 66, 68, 70, 71, 72, 75, 76, 77, 79, 80, 81, 82, 83, 85, 86, 87, 88, 90, 91, 92, 96, 100, 101, 102, 104, 105, 106, 107, 108, 109, 111, 113, 115, 116, 117]

def ud11Node_r5_68 : UD11BoundTree := .branch 34 ud11Sub_r5_62 ud11Node_r5_67

theorem check_ud11Node_r5_68 :
    checkUD11Bound ud11Node_r5_68 ud11Cand_r5_68 25 = true :=
  checkUD11Bound_branch_eq ud11Cand_r5_62 ud11Cand_r5_67 24 rfl rfl rfl rfl check_ud11Sub_r5_62 check_ud11Node_r5_67

def ud11Cand_r5_69 : List Nat := [2, 6, 7, 8, 9, 14, 16, 17, 20, 21, 23, 24, 28, 29, 30, 31, 32, 33, 34, 35, 36, 40, 41, 44, 45, 46, 47, 48, 49, 50, 51, 52, 54, 55, 57, 59, 60, 61, 66, 68, 70, 71, 72, 75, 76, 77, 79, 80, 81, 82, 83, 85, 86, 87, 88, 90, 91, 92, 96, 100, 101, 102, 104, 105, 106, 107, 108, 109, 111, 113, 115, 116, 117]

def ud11Node_r5_69 : UD11BoundTree := .branch 8 ud11Sub_r5_61 ud11Node_r5_68

theorem check_ud11Node_r5_69 :
    checkUD11Bound ud11Node_r5_69 ud11Cand_r5_69 25 = true :=
  checkUD11Bound_branch_eq ud11Cand_r5_61 ud11Cand_r5_68 24 rfl rfl rfl rfl check_ud11Sub_r5_61 check_ud11Node_r5_68

def ud11Cand_r5_70 : List Nat := [2, 6, 7, 8, 9, 14, 16, 17, 20, 21, 23, 24, 28, 29, 30, 31, 32, 33, 34, 35, 36, 40, 41, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 57, 59, 60, 61, 66, 68, 70, 71, 72, 75, 76, 77, 79, 80, 81, 82, 83, 85, 86, 87, 88, 90, 91, 92, 96, 100, 101, 102, 104, 105, 106, 107, 108, 109, 111, 113, 115, 116, 117]

def ud11Node_r5_70 : UD11BoundTree := .branch 53 ud11Sub_r5_60 ud11Node_r5_69

theorem check_ud11Node_r5_70 :
    checkUD11Bound ud11Node_r5_70 ud11Cand_r5_70 25 = true :=
  checkUD11Bound_branch_eq ud11Cand_r5_60 ud11Cand_r5_69 24 rfl rfl rfl rfl check_ud11Sub_r5_60 check_ud11Node_r5_69

def ud11Cand_r5_71 : List Nat := [2, 6, 7, 8, 9, 12, 14, 16, 17, 20, 21, 23, 24, 28, 29, 30, 31, 32, 33, 34, 35, 36, 40, 41, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 57, 59, 60, 61, 66, 68, 70, 71, 72, 75, 76, 77, 79, 80, 81, 82, 83, 85, 86, 87, 88, 90, 91, 92, 96, 100, 101, 102, 104, 105, 106, 107, 108, 109, 111, 113, 115, 116, 117]

def ud11Node_r5_71 : UD11BoundTree := .branch 12 ud11Sub_r5_59 ud11Node_r5_70

theorem check_ud11Node_r5_71 :
    checkUD11Bound ud11Node_r5_71 ud11Cand_r5_71 25 = true :=
  checkUD11Bound_branch_eq ud11Cand_r5_59 ud11Cand_r5_70 24 rfl rfl rfl rfl check_ud11Sub_r5_59 check_ud11Node_r5_70

def ud11Cand_r5_72 : List Nat := [2, 6, 7, 8, 9, 12, 14, 16, 17, 18, 20, 21, 23, 24, 28, 29, 30, 31, 32, 33, 34, 35, 36, 40, 41, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 57, 59, 60, 61, 66, 68, 70, 71, 72, 75, 76, 77, 79, 80, 81, 82, 83, 85, 86, 87, 88, 90, 91, 92, 96, 100, 101, 102, 104, 105, 106, 107, 108, 109, 111, 113, 115, 116, 117]

def ud11Node_r5_72 : UD11BoundTree := .branch 18 ud11Sub_r5_58 ud11Node_r5_71

theorem check_ud11Node_r5_72 :
    checkUD11Bound ud11Node_r5_72 ud11Cand_r5_72 25 = true :=
  checkUD11Bound_branch_eq ud11Cand_r5_58 ud11Cand_r5_71 24 rfl rfl rfl rfl check_ud11Sub_r5_58 check_ud11Node_r5_71

def ud11Cand_r5_73 : List Nat := [2, 6, 7, 8, 9, 12, 14, 16, 17, 18, 20, 21, 23, 24, 28, 29, 30, 31, 32, 33, 34, 35, 36, 40, 41, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 57, 59, 60, 61, 66, 68, 70, 71, 72, 75, 76, 77, 79, 80, 81, 82, 83, 85, 86, 87, 88, 90, 91, 92, 96, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 111, 113, 115, 116, 117]

def ud11Node_r5_73 : UD11BoundTree := .branch 103 ud11Sub_r5_57 ud11Node_r5_72

theorem check_ud11Node_r5_73 :
    checkUD11Bound ud11Node_r5_73 ud11Cand_r5_73 25 = true :=
  checkUD11Bound_branch_eq ud11Cand_r5_57 ud11Cand_r5_72 24 rfl rfl rfl rfl check_ud11Sub_r5_57 check_ud11Node_r5_72

def ud11Cand_r5_74 : List Nat := [2, 7, 8, 9, 12, 14, 20, 21, 23, 24, 25, 27, 29, 30, 31, 32, 33, 34, 35, 36, 37, 40, 41, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 57, 59, 60, 61, 64, 65, 66, 68, 70, 71, 72, 76, 77, 78, 79, 81, 82, 83, 84, 85, 87, 88, 89, 90, 91, 92, 95, 96, 101, 102, 104, 105, 106, 107, 108, 109, 111, 113, 115, 116, 117, 119, 120]

def ud11Sub_r5_74 : UD11BoundTree :=
  .branch 117
    (.cover [.moser 2 57 68 95 96 40 41, .moser 71 108 34 70 109 72 33, .tri 12 50 51, .tri 81 82 120, .tri 53 64 111, .tri 9 91 92, .tri 20 31 83, .tri 21 32 84, .tri 46 47 85, .tri 52 104 115, .tri 8 35 36, .tri 60 61 88, .tri 14 25 77, .s1 119, .edge 105 66, .edge 107 49, .edge 27 55, .edge 29 30, .edge 87 76, .edge 37 89, .edge 90 101, .edge 102 113])
    (.branch 81
      (.cover [.moser 2 57 68 95 96 40 41, .moser 78 115 52 77 116 79 51, .moser 60 89 31 61 88 59 32, .moser 47 84 21 46 85 48 20, .moser 34 71 8 33 72 35 7, .tri 9 36 37, .tri 27 55 65, .tri 66 76 104, .tri 14 25 83, .tri 50 102 113, .s1 30, .edge 24 87, .edge 105 106, .edge 109 108, .edge 107 49, .edge 101 90, .edge 91 64, .s1 111])
      (.branch 50
        (.cover [.moser 2 57 68 95 96 40 41, .moser 47 84 21 46 85 48 20, .moser 8 37 89 9 36 7 90, .tri 27 55 65, .tri 66 76 104, .tri 70 71 109, .tri 32 59 60, .tri 33 34 72, .tri 64 91 92, .tri 53 105 116, .tri 14 25 83, .edge 23 24, .s1 35, .edge 31 30, .s1 88, .edge 79 52, .edge 101 54, .edge 82 120, .edge 106 107, .edge 111 29, .edge 87 115])
        (.branch 7
          (.cover [.moser 2 57 68 95 96 40 41, .moser 46 51 52 109 120 104 115, .moser 36 77 116 88 25 47 105, .tri 14 107 108, .tri 53 64 111, .tri 33 91 102, .tri 37 48 106, .tri 9 61 119, .tri 20 72 83, .tri 21 32 84, .tri 30 31 113, .edge 12 23, .edge 66 55, .edge 78 79, .edge 27 85, .edge 92 29, .edge 24 87, .edge 49 60, .edge 71 82, .edge 54 101])
          (.cover [.moser 71 108 34 70 109 72 33, .moser 2 57 68 95 96 40 41, .moser 60 89 31 61 88 59 32, .moser 47 84 21 46 85 48 20, .moser 78 115 52 77 116 79 51, .tri 12 105 106, .tri 66 76 104, .tri 9 36 37, .tri 8 90 91, .tri 27 55 65, .tri 53 64 111, .tri 14 25 83, .edge 35 24, .edge 23 92, .edge 107 49, .edge 87 29, .edge 119 120, .edge 30 82, .edge 54 101, .edge 102 113]))))

theorem check_ud11Sub_r5_74 :
    checkUD11Bound ud11Sub_r5_74 ud11Cand_r5_74 25 = true := rfl

def ud11Cand_r5_75 : List Nat := [2, 9, 12, 14, 16, 20, 21, 23, 24, 25, 27, 28, 29, 30, 31, 32, 33, 36, 37, 40, 41, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 57, 60, 61, 64, 66, 68, 71, 72, 75, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 91, 92, 95, 96, 100, 101, 102, 104, 105, 106, 107, 108, 109, 111, 113, 115, 119, 120]

def ud11Sub_r5_75 : UD11BoundTree :=
  .cover [.moser 9 64 75 91 92 36 37, .moser 2 57 68 95 96 40 41, .moser 46 51 52 109 120 104 115, .moser 79 84 85 21 32 16 27, .moser 50 44 45 102 113 108 119, .moser 83 77 78 14 25 20 31, .tri 33 71 72, .tri 60 61 88, .tri 12 23 86, .tri 28 29 111, .tri 53 80 81, .tri 48 49 87, .edge 24 82, .s1 30, .edge 47 105, .edge 55 66, .edge 100 101, .edge 54 106, .s1 107]

theorem check_ud11Sub_r5_75 :
    checkUD11Bound ud11Sub_r5_75 ud11Cand_r5_75 25 = true := rfl

def ud11Cand_r5_76 : List Nat := [2, 6, 14, 16, 21, 24, 25, 27, 28, 30, 31, 32, 33, 34, 35, 40, 41, 44, 45, 46, 47, 48, 49, 50, 51, 52, 55, 57, 59, 60, 64, 65, 66, 68, 71, 75, 76, 77, 78, 79, 83, 84, 85, 86, 87, 88, 89, 90, 95, 96, 100, 101, 102, 104, 105, 106, 107, 108, 109, 111, 113, 115, 117]

def ud11Sub_r5_76 : UD11BoundTree :=
  .cover [.moser 2 57 68 95 96 40 41, .moser 79 84 85 21 32 16 27, .tri 6 64 75, .tri 34 45 108, .tri 35 46 109, .tri 52 104 115, .tri 50 51 78, .tri 33 44 102, .tri 30 31 113, .tri 14 25 83, .tri 47 48 86, .tri 49 77 87, .edge 24 117, .edge 71 60, .edge 59 111, .edge 28 55, .edge 65 76, .edge 66 105, .edge 88 89, .edge 90 101, .s1 100, .edge 106 107]

theorem check_ud11Sub_r5_76 :
    checkUD11Bound ud11Sub_r5_76 ud11Cand_r5_76 24 = true := rfl

def ud11Cand_r5_77 : List Nat := [2, 6, 12, 14, 16, 18, 21, 23, 24, 25, 27, 28, 29, 30, 31, 32, 33, 34, 35, 40, 41, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 57, 59, 60, 64, 65, 66, 68, 70, 71, 75, 76, 77, 78, 79, 80, 82, 83, 84, 85, 86, 87, 88, 89, 90, 95, 96, 100, 101, 102, 104, 105, 106, 107, 108, 109, 111, 113, 115, 117, 120]

def ud11Sub_r5_77 : UD11BoundTree :=
  .branch 79
    (.cover [.tri 2 40 41, .tri 6 88 89, .tri 57 95 96, .tri 30 31 113, .tri 28 29 111, .tri 18 100 101, .tri 45 83 84, .tri 33 44 102, .tri 46 47 85, .tri 70 71 109, .tri 14 107 108, .tri 49 50 77, .tri 12 23 86, .tri 66 104 105, .edge 34 35, .edge 55 65, .edge 60 59, .edge 115 87, .edge 48 106, .edge 76 75, .edge 120 82, .edge 24 25, .edge 54 53, .s1 64])
    (.branch 77
      (.cover [.moser 2 57 68 95 96 40 41, .moser 48 53 54 100 111 106 117, .tri 32 59 60, .tri 6 64 75, .tri 12 23 86, .tri 27 55 65, .tri 51 109 120, .tri 34 45 108, .tri 33 44 107, .tri 46 47 85, .s1 16, .edge 105 104, .edge 21 84, .edge 35 24, .edge 52 80, .edge 28 29, .edge 76 18, .edge 70 71, .edge 82 83, .edge 31 89, .edge 90 101, .edge 102 113])
      (.branch 44
        (.cover [.moser 2 57 68 95 96 40 41, .moser 46 51 52 109 120 104 115, .tri 21 32 84, .tri 31 78 89, .tri 6 64 75, .tri 47 85 86, .tri 12 105 106, .tri 23 24 117, .tri 18 76 87, .tri 28 29 111, .edge 30 88, .edge 25 14, .s1 66, .edge 35 34, .edge 65 27, .edge 80 53, .edge 90 101, .edge 100 48, .edge 49 50, .edge 108 70, .edge 59 60, .s1 71])
        (.branch 87
          (.cover [.moser 2 57 68 95 96 40 41, .tri 6 64 75, .tri 52 53 80, .tri 66 104 105, .tri 14 25 83, .tri 21 32 84, .tri 46 47 85, .tri 27 28 55, .tri 30 31 113, .tri 34 45 108, .tri 50 51 78, .tri 54 65 117, .tri 70 71 109, .s1 16, .s1 35, .edge 23 12, .edge 82 120, .edge 106 107, .edge 33 102, .edge 59 60, .edge 88 89, .edge 90 101, .edge 100 111])
          (.branch 57
            (.cover [.moser 48 53 54 100 111 106 117, .tri 14 25 83, .tri 21 32 84, .tri 27 28 55, .tri 31 78 89, .tri 6 33 34, .tri 50 102 113, .tri 12 23 86, .tri 66 104 105, .tri 2 65 76, .tri 40 51 109, .edge 16 85, .s1 47, .edge 35 24, .edge 64 75, .edge 80 52, .edge 41 88, .edge 82 71, .edge 90 101, .edge 18 45, .edge 49 60, .edge 59 70, .edge 107 108])
            (.branch 46
              (.cover [.moser 48 53 54 100 111 106 117, .tri 14 25 83, .tri 6 64 75, .tri 12 23 86, .tri 31 78 89, .tri 50 102 113, .tri 30 41 88, .tri 32 59 60, .tri 2 65 76, .tri 27 28 55, .tri 33 96 107, .s1 95, .edge 16 68, .edge 21 49, .edge 24 82, .edge 29 40, .edge 34 108, .edge 51 52, .s1 80, .edge 66 105, .edge 70 71, .edge 90 101])
              (.branch 54
                (.cover [.tri 6 64 75, .tri 14 25 83, .tri 31 78 89, .tri 30 41 88, .tri 50 102 113, .tri 34 45 108, .tri 33 96 107, .tri 2 60 71, .tri 32 84 95, .tri 21 48 49, .tri 47 85 86, .tri 27 28 55, .tri 51 109 120, .tri 52 104 115, .s1 80, .s1 90, .edge 35 24, .edge 23 12, .edge 68 40, .edge 105 66, .edge 76 18, .edge 29 111, .s1 100, .edge 59 70])
                (.cover [.tri 18 100 101, .tri 52 53 80, .tri 28 29 111, .tri 6 64 75, .tri 14 25 83, .tri 34 45 108, .tri 23 24 117, .tri 31 78 89, .tri 30 41 88, .tri 50 102 113, .tri 27 55 65, .tri 66 76 104, .tri 33 96 107, .tri 47 85 86, .tri 12 105 106, .tri 21 48 49, .tri 32 84 95, .tri 2 60 71, .tri 40 51 109, .s1 35, .s1 90, .s1 115, .edge 16 68, .edge 59 70, .edge 82 120])))))))

theorem check_ud11Sub_r5_77 :
    checkUD11Bound ud11Sub_r5_77 ud11Cand_r5_77 25 = true := rfl

def ud11Cand_r5_78 : List Nat := [2, 6, 12, 14, 16, 18, 21, 23, 24, 25, 27, 28, 29, 30, 31, 32, 33, 34, 35, 40, 41, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 57, 59, 60, 64, 65, 66, 68, 70, 71, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 95, 96, 100, 101, 102, 104, 105, 106, 107, 108, 109, 111, 113, 115, 117, 120]

def ud11Node_r5_78 : UD11BoundTree := .branch 81 ud11Sub_r5_76 ud11Sub_r5_77

theorem check_ud11Node_r5_78 :
    checkUD11Bound ud11Node_r5_78 ud11Cand_r5_78 25 = true :=
  checkUD11Bound_branch_eq ud11Cand_r5_76 ud11Cand_r5_77 24 rfl rfl rfl rfl check_ud11Sub_r5_76 check_ud11Sub_r5_77

def ud11Cand_r5_79 : List Nat := [2, 8, 12, 14, 16, 18, 20, 21, 23, 24, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 40, 41, 44, 45, 46, 47, 48, 49, 50, 51, 52, 54, 55, 57, 59, 60, 61, 66, 68, 70, 71, 72, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 95, 96, 100, 101, 102, 104, 105, 106, 107, 108, 109, 113, 115, 117, 119, 120]

def ud11Sub_r5_79 : UD11BoundTree :=
  .branch 46
    (.cover [.moser 60 89 31 61 88 59 32, .moser 49 78 20 50 77 48 21, .tri 2 95 96, .tri 40 41 68, .tri 51 52 79, .tri 23 24 117, .tri 80 81 119, .tri 12 105 106, .tri 14 107 108, .tri 33 34 72, .tri 8 55 66, .tri 16 44 54, .edge 36 37, .edge 70 71, .edge 76 87, .edge 83 82, .edge 100 101, .edge 90 27, .edge 102 113, .edge 30 29, .edge 28 86])
    (.cover [.moser 71 108 34 70 109 72 33, .moser 2 57 68 95 96 40 41, .moser 49 78 20 50 77 48 21, .moser 60 89 31 61 88 59 32, .moser 80 120 51 81 119 79 52, .tri 8 35 36, .tri 18 29 87, .tri 66 76 104, .tri 12 105 106, .tri 23 24 117, .tri 27 28 55, .tri 47 85 86, .tri 45 83 84, .tri 16 44 54, .s1 115, .edge 14 107, .edge 37 100, .edge 82 30, .edge 90 101, .edge 102 113])

theorem check_ud11Sub_r5_79 :
    checkUD11Bound ud11Sub_r5_79 ud11Cand_r5_79 25 = true := rfl

def ud11Cand_r5_80 : List Nat := [2, 6, 8, 12, 14, 16, 20, 21, 23, 24, 25, 27, 28, 29, 30, 31, 32, 33, 34, 36, 37, 40, 41, 44, 48, 49, 50, 51, 52, 53, 54, 55, 59, 60, 61, 65, 66, 68, 70, 71, 72, 76, 77, 78, 79, 80, 81, 82, 83, 86, 87, 88, 89, 90, 91, 92, 95, 96, 100, 101, 102, 105, 106, 107, 108, 111, 113, 117, 119]

def ud11Sub_r5_80 : UD11BoundTree :=
  .branch 48
    (.cover [.moser 6 61 72 88 89 33 34, .tri 2 95 96, .tri 8 60 71, .tri 40 41 68, .tri 14 107 108, .tri 30 31 113, .tri 44 82 83, .tri 50 77 78, .tri 32 79 90, .tri 27 28 55, .tri 52 53 80, .tri 12 70 81, .s1 51, .edge 16 54, .edge 29 92, .edge 23 24, .edge 65 76, .edge 66 105, .edge 36 25, .s1 119, .edge 91 102, .s1 101])
    (.cover [.moser 6 61 72 88 89 33 34, .moser 83 77 78 14 25 20 31, .tri 50 108 119, .tri 44 102 113, .tri 2 95 96, .tri 8 60 71, .tri 27 55 65, .tri 23 24 117, .tri 12 105 106, .tri 29 40 92, .tri 54 81 82, .tri 53 100 111, .tri 28 80 91, .tri 16 68 79, .edge 30 41, .edge 36 37, .edge 51 52, .edge 66 76, .edge 70 59, .edge 86 87, .edge 107 49, .edge 21 32, .edge 90 101])

theorem check_ud11Sub_r5_80 :
    checkUD11Bound ud11Sub_r5_80 ud11Cand_r5_80 25 = true := rfl

def ud11Cand_r5_81 : List Nat := [2, 6, 8, 12, 14, 16, 18, 23, 24, 25, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 40, 41, 44, 45, 50, 51, 52, 53, 54, 55, 57, 60, 61, 65, 66, 68, 70, 71, 72, 76, 77, 78, 80, 81, 82, 83, 84, 85, 88, 89, 90, 91, 92, 95, 96, 101, 102, 104, 105, 107, 108, 109, 113, 115, 119, 120]

def ud11Sub_r5_81 : UD11BoundTree :=
  .cover [.moser 41 77 115 88 30 52 104, .moser 40 81 120 92 29 51 109, .moser 50 44 45 102 113 108 119, .tri 31 78 89, .tri 14 25 83, .tri 28 80 91, .tri 8 35 36, .tri 16 27 85, .tri 2 65 76, .tri 32 84 95, .tri 6 33 34, .edge 55 66, .edge 90 101, .edge 18 70, .edge 12 105, .edge 53 54, .edge 23 24, .edge 82 71, .edge 60 61, .s1 72, .edge 57 68, .edge 96 107]

theorem check_ud11Sub_r5_81 :
    checkUD11Bound ud11Sub_r5_81 ud11Cand_r5_81 25 = true := rfl

def ud11Cand_r5_82 : List Nat := [2, 6, 8, 12, 14, 16, 18, 20, 21, 23, 24, 25, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 40, 41, 44, 45, 47, 49, 50, 51, 52, 53, 54, 55, 57, 59, 60, 61, 65, 66, 68, 70, 71, 72, 76, 77, 78, 80, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 95, 96, 100, 101, 102, 104, 105, 106, 107, 108, 109, 111, 113, 115, 117, 119, 120]

def ud11Sub_r5_82 : UD11BoundTree :=
  .branch 8
    (.cover [.moser 6 61 72 88 89 33 34, .moser 2 57 68 95 96 40 41, .moser 50 44 45 102 113 108 119, .moser 83 77 78 14 25 20 31, .tri 21 32 84, .tri 51 109 120, .tri 16 27 85, .tri 52 104 115, .tri 12 23 86, .tri 28 29 111, .tri 18 76 87, .tri 54 65 117, .s1 92, .edge 24 82, .s1 30, .edge 47 105, .edge 59 70, .edge 80 53, .edge 37 100, .edge 101 49, .edge 106 107])
    (.reflBranch 32
      (.cover [.moser 6 61 72 88 89 33 34, .moser 50 44 45 102 113 108 119, .tri 28 80 91, .tri 18 100 101, .tri 70 71 109, .tri 12 23 86, .tri 16 27 85, .tri 36 47 105, .tri 29 40 92, .tri 49 77 87, .tri 68 106 107, .tri 14 25 83, .tri 41 52 104, .tri 2 65 76, .s1 37, .edge 20 78, .edge 35 24, .edge 51 120, .edge 55 66, .edge 96 57, .edge 30 82, .edge 111 53, .edge 54 117])
      (.reflBranch 44
        (.cover [.moser 2 57 68 95 96 40 41, .tri 28 80 91, .tri 47 85 86, .tri 12 105 106, .tri 23 24 117, .tri 20 31 78, .tri 52 104 115, .tri 53 100 111, .tri 18 29 87, .tri 14 66 77, .tri 25 36 88, .tri 50 108 119, .s1 30, .edge 35 34, .edge 6 89, .edge 37 76, .edge 51 120, .edge 84 21, .edge 92 65, .edge 27 90, .edge 101 49, .edge 59 70, .edge 60 61, .edge 71 72])
        (.reflBranch 27
          (.cover [.moser 6 61 72 88 89 33 34, .tri 2 60 71, .tri 29 40 92, .tri 12 23 86, .tri 36 47 105, .tri 37 95 106, .tri 66 76 104, .tri 18 100 101, .tri 30 31 113, .tri 50 51 78, .tri 45 108 119, .tri 52 53 80, .tri 14 25 83, .edge 35 24, .edge 41 68, .edge 57 115, .edge 70 59, .edge 82 54, .s1 117, .edge 87 49, .s1 107, .edge 91 102, .edge 20 21, .edge 84 111])
          (.reflBranch 23
            (.cover [.moser 2 57 68 95 96 40 41, .tri 28 80 91, .tri 36 47 105, .tri 6 88 89, .tri 33 71 72, .tri 20 31 78, .tri 50 102 113, .tri 45 108 119, .tri 14 25 83, .tri 53 100 111, .tri 18 29 87, .s1 35, .edge 30 82, .edge 70 59, .edge 60 49, .edge 21 84, .edge 85 16, .edge 90 101, .edge 107 106, .edge 37 76, .edge 54 65, .edge 55 66, .edge 115 52, .edge 51 120])
            (.reflBranch 20
              (.cover [.moser 2 57 68 95 96 40 41, .tri 18 76 87, .tri 28 29 111, .tri 52 53 80, .tri 54 65 117, .tri 12 105 106, .tri 85 86 113, .tri 6 33 34, .tri 14 107 108, .tri 25 36 88, .tri 50 61 119, .s1 16, .s1 115, .edge 30 82, .edge 24 35, .edge 37 89, .edge 45 84, .edge 51 120, .edge 55 66, .edge 92 91, .edge 90 101, .edge 49 60, .edge 59 70, .s1 71])
              (.reflBranch 53
                (.cover [.moser 2 57 68 95 96 40 41, .moser 6 61 72 88 89 33 34, .tri 45 83 84, .tri 47 85 86, .tri 30 31 113, .tri 50 51 78, .tri 18 29 87, .s1 16, .s1 115, .edge 21 49, .edge 120 82, .edge 12 70, .edge 71 60, .edge 59 117, .edge 108 107, .edge 106 37, .edge 24 25, .edge 35 36, .edge 28 55, .edge 66 76, .edge 65 92, .edge 90 91, .edge 101 102])
                (.cover [.moser 2 57 68 95 96 40 41, .moser 6 61 72 88 89 33 34, .tri 28 80 91, .tri 36 47 105, .tri 14 107 108, .tri 45 83 84, .tri 30 31 113, .tri 50 51 78, .tri 18 29 87, .tri 54 106 117, .edge 12 70, .edge 16 85, .edge 21 49, .edge 25 24, .s1 35, .edge 37 76, .edge 52 115, .edge 66 55, .edge 65 92, .edge 90 101, .s1 102, .edge 111 59, .edge 60 71, .edge 82 120])))))))

theorem check_ud11Sub_r5_82 :
    checkUD11Bound ud11Sub_r5_82 ud11Cand_r5_82 26 = true := rfl

def ud11Cand_r5_83 : List Nat := [2, 6, 8, 12, 14, 16, 18, 20, 21, 23, 24, 25, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 40, 41, 44, 45, 47, 48, 49, 50, 51, 52, 53, 54, 55, 57, 59, 60, 61, 65, 66, 68, 70, 71, 72, 76, 77, 78, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 95, 96, 100, 101, 102, 104, 105, 106, 107, 108, 109, 111, 113, 115, 117, 119, 120]

def ud11Node_r5_83 : UD11BoundTree := .reflBranch 48 ud11Sub_r5_81 ud11Sub_r5_82

theorem check_ud11Node_r5_83 :
    checkUD11Bound ud11Node_r5_83 ud11Cand_r5_83 26 = true :=
  checkUD11Bound_reflBranch_eq ud11Cand_r5_81 ud11Cand_r5_82 25 rfl rfl rfl rfl rfl rfl check_ud11Sub_r5_81 check_ud11Sub_r5_82

def ud11Cand_r5_84 : List Nat := [2, 6, 8, 12, 14, 16, 18, 20, 21, 23, 24, 25, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 40, 41, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 57, 59, 60, 61, 65, 66, 68, 70, 71, 72, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 95, 96, 100, 101, 102, 104, 105, 106, 107, 108, 109, 111, 113, 115, 117, 119, 120]

def ud11Node_r5_84 : UD11BoundTree := .reflBranch 46 ud11Sub_r5_80 ud11Node_r5_83

theorem check_ud11Node_r5_84 :
    checkUD11Bound ud11Node_r5_84 ud11Cand_r5_84 26 = true :=
  checkUD11Bound_reflBranch_eq ud11Cand_r5_80 ud11Cand_r5_83 25 rfl rfl rfl rfl rfl rfl check_ud11Sub_r5_80 check_ud11Node_r5_83

def ud11Cand_r5_85 : List Nat := [2, 6, 8, 12, 14, 16, 18, 20, 21, 23, 24, 25, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 40, 41, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 57, 59, 60, 61, 64, 65, 66, 68, 70, 71, 72, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 95, 96, 100, 101, 102, 104, 105, 106, 107, 108, 109, 111, 113, 115, 117, 119, 120]

def ud11Node_r5_85 : UD11BoundTree := .reflBranch 64 ud11Sub_r5_79 ud11Node_r5_84

theorem check_ud11Node_r5_85 :
    checkUD11Bound ud11Node_r5_85 ud11Cand_r5_85 26 = true :=
  checkUD11Bound_reflBranch_eq ud11Cand_r5_79 ud11Cand_r5_84 25 rfl rfl rfl rfl rfl rfl check_ud11Sub_r5_79 check_ud11Node_r5_84

def ud11Cand_r5_86 : List Nat := [2, 6, 8, 9, 12, 14, 16, 18, 20, 21, 23, 24, 25, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 40, 41, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 57, 59, 60, 61, 64, 65, 66, 68, 70, 71, 72, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 95, 96, 100, 101, 102, 104, 105, 106, 107, 108, 109, 111, 113, 115, 117, 119, 120]

def ud11Node_r5_86 : UD11BoundTree := .branch 9 ud11Node_r5_78 ud11Node_r5_85

theorem check_ud11Node_r5_86 :
    checkUD11Bound ud11Node_r5_86 ud11Cand_r5_86 26 = true :=
  checkUD11Bound_branch_eq ud11Cand_r5_78 ud11Cand_r5_85 25 rfl rfl rfl rfl check_ud11Node_r5_78 check_ud11Node_r5_85

def ud11Cand_r5_87 : List Nat := [2, 6, 7, 8, 9, 12, 14, 16, 18, 20, 21, 23, 24, 25, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 40, 41, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 57, 59, 60, 61, 64, 65, 66, 68, 70, 71, 72, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 95, 96, 100, 101, 102, 104, 105, 106, 107, 108, 109, 111, 113, 115, 117, 119, 120]

def ud11Node_r5_87 : UD11BoundTree := .branch 7 ud11Sub_r5_75 ud11Node_r5_86

theorem check_ud11Node_r5_87 :
    checkUD11Bound ud11Node_r5_87 ud11Cand_r5_87 26 = true :=
  checkUD11Bound_branch_eq ud11Cand_r5_75 ud11Cand_r5_86 25 rfl rfl rfl rfl check_ud11Sub_r5_75 check_ud11Node_r5_86

def ud11Cand_r5_88 : List Nat := [2, 6, 7, 8, 9, 12, 14, 16, 17, 18, 20, 21, 23, 24, 25, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 40, 41, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 57, 59, 60, 61, 64, 65, 66, 68, 70, 71, 72, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 95, 96, 100, 101, 102, 104, 105, 106, 107, 108, 109, 111, 113, 115, 116, 117, 119, 120]

def ud11Node_r5_88 : UD11BoundTree := .reflBranch 17 ud11Sub_r5_74 ud11Node_r5_87

theorem check_ud11Node_r5_88 :
    checkUD11Bound ud11Node_r5_88 ud11Cand_r5_88 26 = true :=
  checkUD11Bound_reflBranch_eq ud11Cand_r5_74 ud11Cand_r5_87 25 rfl rfl rfl rfl rfl rfl check_ud11Sub_r5_74 check_ud11Node_r5_87

def ud11Cand_r5_89 : List Nat := [2, 6, 7, 8, 9, 12, 14, 16, 17, 18, 20, 21, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 40, 41, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 57, 59, 60, 61, 64, 65, 66, 68, 70, 71, 72, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 95, 96, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 111, 113, 115, 116, 117, 119, 120]

def ud11Node_r5_89 : UD11BoundTree := .reflBranch 26 ud11Node_r5_73 ud11Node_r5_88

theorem check_ud11Node_r5_89 :
    checkUD11Bound ud11Node_r5_89 ud11Cand_r5_89 26 = true :=
  checkUD11Bound_reflBranch_eq ud11Cand_r5_73 ud11Cand_r5_88 25 rfl rfl rfl rfl rfl rfl check_ud11Node_r5_73 check_ud11Node_r5_88

def ud11Cand_r5_90 : List Nat := [2, 6, 7, 8, 9, 12, 13, 14, 16, 17, 18, 20, 21, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 40, 41, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 57, 59, 60, 61, 64, 65, 66, 68, 70, 71, 72, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 95, 96, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 111, 112, 113, 115, 116, 117, 119, 120]

def ud11Node_r5_90 : UD11BoundTree := .reflBranch 13 ud11Node_r5_56 ud11Node_r5_89

theorem check_ud11Node_r5_90 :
    checkUD11Bound ud11Node_r5_90 ud11Cand_r5_90 26 = true :=
  checkUD11Bound_reflBranch_eq ud11Cand_r5_56 ud11Cand_r5_89 25 rfl rfl rfl rfl rfl rfl check_ud11Node_r5_56 check_ud11Node_r5_89

def ud11Cand_r5_91 : List Nat := [2, 6, 7, 8, 9, 12, 13, 14, 16, 17, 18, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 40, 41, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 57, 59, 60, 61, 64, 65, 66, 68, 70, 71, 72, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 95, 96, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 111, 112, 113, 115, 116, 117, 119, 120]

def ud11Node_r5_91 : UD11BoundTree := .reflBranch 22 ud11Node_r5_47 ud11Node_r5_90

theorem check_ud11Node_r5_91 :
    checkUD11Bound ud11Node_r5_91 ud11Cand_r5_91 26 = true :=
  checkUD11Bound_reflBranch_eq ud11Cand_r5_47 ud11Cand_r5_90 25 rfl rfl rfl rfl rfl rfl check_ud11Node_r5_47 check_ud11Node_r5_90

def ud11Tree_r5 : UD11BoundTree := .reflBranch 19 ud11Node_r5_16 ud11Node_r5_91

theorem check_ud11Tree_r5 :
    checkUD11Bound ud11Tree_r5 ud11Cand_r5 26 = true :=
  checkUD11Bound_reflBranch_eq ud11Cand_r5_16 ud11Cand_r5_91 25 rfl rfl rfl rfl rfl rfl check_ud11Node_r5_16 check_ud11Node_r5_91

def ud11Cand_r9 : List Nat := [5, 6, 8, 9, 12, 15, 16, 17, 18, 19, 21, 22, 24, 25, 26, 27, 28, 29, 30, 31, 33, 34, 35, 36, 37, 40, 43, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 56, 57, 59, 60, 62, 64, 65, 67, 68, 70, 71, 73, 75, 76, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 95, 98, 99, 101, 102, 103, 104, 105, 106, 107, 108, 111, 114, 115, 116, 117, 118, 120]

def ud11Cand_r9_0 : List Nat := [8, 9, 12, 15, 16, 17, 18, 19, 21, 24, 25, 26, 27, 28, 29, 30, 31, 35, 36, 37, 40, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 56, 57, 59, 60, 62, 64, 65, 67, 68, 70, 73, 75, 76, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 92, 95, 98, 99, 101, 103, 104, 105, 106, 108, 111, 114, 115, 116, 117, 118, 120]

def ud11Sub_r9_0 : UD11BoundTree :=
  .cover [.moser 12 17 18 75 86 70 81, .moser 21 76 87 103 104 48 49, .moser 111 45 56 83 84 28 29, .moser 120 114 115 51 62 46 57, .moser 53 79 16 52 80 54 15, .moser 25 65 117 26 64 24 118, .tri 19 30 82, .tri 37 95 106, .tri 40 67 68, .tri 31 78 89, .tri 47 105 116, .tri 59 60 98, .tri 36 88 99, .edge 50 108, .edge 85 27, .edge 92 9, .edge 8 35, .edge 73 101, .s1 90]

theorem check_ud11Sub_r9_0 :
    checkUD11Bound ud11Sub_r9_0 ud11Cand_r9_0 25 = true := rfl

def ud11Cand_r9_1 : List Nat := [5, 6, 8, 9, 12, 15, 16, 17, 18, 21, 22, 24, 25, 26, 27, 28, 29, 30, 31, 34, 35, 37, 40, 43, 45, 49, 50, 51, 52, 53, 54, 56, 57, 59, 60, 62, 64, 65, 67, 68, 70, 71, 73, 75, 76, 78, 79, 80, 81, 82, 83, 84, 87, 89, 90, 91, 92, 95, 98, 101, 102, 103, 104, 106, 107, 108, 111, 114, 115, 117, 118, 120]

def ud11Sub_r9_1 : UD11BoundTree :=
  .branch 29
    (.cover [.moser 25 65 117 26 64 24 118, .moser 53 79 16 52 80 54 15, .tri 6 17 75, .tri 8 9 91, .tri 34 35 73, .tri 45 83 84, .tri 76 103 104, .tri 37 95 106, .tri 31 78 89, .tri 51 62 114, .tri 43 90 101, .edge 27 120, .edge 67 68, .edge 5 115, .edge 21 49, .edge 22 60, .edge 59 70, .edge 12 50, .s1 102, .edge 71 82, .edge 107 108])
    (.branch 103
      (.cover [.moser 25 65 117 26 64 24 118, .moser 53 79 16 52 80 54 15, .tri 83 84 111, .tri 31 78 89, .tri 9 56 67, .tri 37 95 106, .tri 5 57 68, .tri 59 60 98, .tri 81 82 120, .tri 43 70 71, .tri 8 90 91, .s1 30, .edge 6 17, .edge 12 50, .edge 22 115, .edge 27 28, .edge 35 73, .s1 62, .edge 108 107, .edge 18 87, .edge 49 101])
      (.branch 26
        (.cover [.moser 80 117 54 79 118 81 53, .tri 6 17 75, .tri 12 50 51, .tri 52 104 115, .tri 18 76 87, .tri 34 45 108, .tri 24 35 98, .tri 5 16 68, .tri 43 70 71, .tri 9 56 67, .tri 8 90 91, .edge 22 60, .edge 28 111, .edge 40 92, .edge 57 30, .edge 59 31, .edge 82 83, .edge 102 101, .edge 106 107, .edge 49 21, .edge 73 62, .s1 114])
        (.branch 54
          (.cover [.moser 17 64 91 75 6 28 80, .tri 83 84 111, .tri 18 76 87, .tri 24 25 118, .tri 8 60 71, .tri 34 35 73, .tri 52 104 115, .tri 27 79 90, .tri 31 78 89, .tri 51 62 120, .tri 45 56 114, .tri 5 57 68, .s1 22, .s1 30, .edge 21 49, .edge 95 37, .edge 102 50, .edge 12 70, .edge 59 98, .edge 107 108, .edge 9 67, .edge 40 92])
          (.branch 75
            (.cover [.moser 21 15 16 73 84 68 79, .tri 34 45 108, .tri 52 104 115, .tri 50 51 78, .tri 9 56 67, .tri 43 95 106, .tri 62 89 90, .tri 22 80 91, .tri 8 60 71, .tri 49 107 118, .tri 18 70 81, .tri 24 35 98, .s1 101, .edge 5 57, .edge 25 83, .edge 40 92, .edge 53 111, .edge 28 27, .edge 65 117, .edge 59 31, .edge 30 82, .s1 120, .edge 87 114])
            (.cover [.moser 21 15 16 73 84 68 79, .tri 52 104 115, .tri 53 64 111, .tri 17 28 80, .tri 18 76 87, .tri 34 45 108, .tri 12 70 81, .tri 37 95 106, .tri 9 56 67, .tri 49 107 118, .tri 8 60 71, .tri 43 90 101, .tri 24 35 98, .tri 51 62 114, .tri 31 78 89, .edge 6 5, .edge 22 91, .edge 25 83, .edge 40 92, .edge 50 102, .edge 59 117, .edge 65 27, .edge 30 57, .edge 82 120])))))

theorem check_ud11Sub_r9_1 :
    checkUD11Bound ud11Sub_r9_1 ud11Cand_r9_1 25 = true := rfl

def ud11Cand_r9_2 : List Nat := [5, 6, 8, 9, 12, 15, 16, 17, 18, 19, 21, 22, 24, 25, 26, 27, 28, 29, 30, 31, 34, 35, 36, 37, 40, 43, 45, 46, 48, 49, 50, 51, 52, 53, 54, 56, 57, 59, 60, 62, 64, 65, 67, 68, 70, 71, 73, 75, 76, 78, 79, 81, 82, 83, 84, 85, 86, 87, 89, 90, 91, 92, 95, 98, 99, 101, 102, 103, 104, 105, 106, 107, 108, 111, 114, 115, 116, 117, 118, 120]

def ud11Sub_r9_2 : UD11BoundTree :=
  .reflBranch 54
    (.branch 29
      (.cover [.tri 24 25 118, .tri 8 19 71, .tri 34 35 73, .tri 6 64 116, .tri 62 89 90, .tri 26 27 120, .tri 9 36 37, .tri 46 84 85, .tri 17 75 86, .tri 21 48 49, .tri 76 103 104, .tri 51 52 79, .s1 95, .s1 99, .edge 5 68, .edge 107 108, .edge 45 83, .edge 60 22, .edge 91 102, .edge 115 114, .edge 31 59, .edge 70 12, .edge 50 78, .edge 67 105])
      (.cover [.moser 9 64 75 91 92 36 37, .moser 21 76 87 103 104 48 49, .moser 120 114 115 51 62 46 57, .tri 34 35 73, .tri 24 25 118, .tri 40 67 68, .tri 27 79 90, .tri 8 19 71, .tri 59 60 98, .tri 26 78 89, .tri 83 84 111, .tri 17 18 45, .edge 5 6, .edge 30 31, .edge 52 99, .edge 95 56, .edge 28 86, .edge 85 22, .edge 102 50, .edge 107 108, .edge 70 12, .edge 105 116]))
    (.reflBranch 26
      (.branch 29
        (.cover [.tri 53 105 116, .tri 16 17 99, .tri 19 71 82, .tri 8 9 36, .tri 43 90 101, .tri 67 68 106, .tri 24 117 118, .tri 34 35 73, .tri 21 48 49, .tri 51 52 79, .tri 46 104 115, .tri 75 76 103, .edge 5 6, .edge 62 114, .edge 107 108, .edge 45 83, .edge 31 59, .edge 60 22, .edge 70 12, .edge 50 102, .s1 91, .edge 85 86])
        (.cover [.moser 12 17 18 75 86 70 81, .tri 43 90 101, .tri 19 30 82, .tri 53 105 116, .tri 48 59 111, .tri 24 35 98, .tri 8 60 71, .tri 49 107 118, .tri 9 91 92, .tri 34 45 108, .tri 51 62 114, .tri 76 103 104, .tri 46 57 115, .tri 5 16 68, .s1 6, .edge 22 85, .edge 28 56, .edge 31 83, .edge 36 99, .edge 40 67, .edge 50 102, .edge 52 79, .edge 21 73, .edge 106 117]))
      (.reflBranch 28
        (.cover [.moser 120 114 115 51 62 46 57, .moser 21 15 16 73 84 68 79, .tri 34 45 108, .tri 19 30 82, .tri 18 70 81, .tri 43 90 101, .tri 31 78 89, .tri 49 107 118, .tri 8 60 71, .tri 24 35 98, .tri 48 59 117, .tri 37 95 106, .tri 64 65 92, .tri 53 105 116, .edge 5 6, .edge 22 85, .edge 40 67, .edge 9 36, .edge 25 83, .edge 99 52, .edge 104 76, .edge 12 50, .edge 75 102])
        (.cover [.moser 12 17 18 75 86 70 81, .moser 111 116 117 53 64 48 59, .moser 21 15 16 73 84 68 79, .moser 120 114 115 51 62 46 57, .tri 31 78 89, .tri 34 45 108, .tri 19 30 82, .tri 29 40 92, .tri 9 56 67, .tri 37 95 106, .tri 24 35 98, .tri 49 107 118, .tri 8 60 71, .tri 43 90 101, .edge 5 6, .edge 50 102, .edge 83 25, .edge 36 99, .edge 52 104, .edge 76 65, .edge 27 85, .edge 22 91])))

theorem check_ud11Sub_r9_2 :
    checkUD11Bound ud11Sub_r9_2 ud11Cand_r9_2 26 = true := rfl

def ud11Cand_r9_3 : List Nat := [5, 6, 8, 9, 12, 15, 16, 17, 18, 19, 21, 22, 24, 25, 26, 27, 28, 29, 30, 31, 34, 35, 36, 37, 40, 43, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 56, 57, 59, 60, 62, 64, 65, 67, 68, 70, 71, 73, 75, 76, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 89, 90, 91, 92, 95, 98, 99, 101, 102, 103, 104, 105, 106, 107, 108, 111, 114, 115, 116, 117, 118, 120]

def ud11Node_r9_3 : UD11BoundTree := .reflBranch 47 ud11Sub_r9_1 ud11Sub_r9_2

theorem check_ud11Node_r9_3 :
    checkUD11Bound ud11Node_r9_3 ud11Cand_r9_3 26 = true :=
  checkUD11Bound_reflBranch_eq ud11Cand_r9_1 ud11Cand_r9_2 25 rfl rfl rfl rfl rfl rfl check_ud11Sub_r9_1 check_ud11Sub_r9_2

def ud11Tree_r9 : UD11BoundTree := .reflBranch 33 ud11Sub_r9_0 ud11Node_r9_3

theorem check_ud11Tree_r9 :
    checkUD11Bound ud11Tree_r9 ud11Cand_r9 26 = true :=
  checkUD11Bound_reflBranch_eq ud11Cand_r9_0 ud11Cand_r9_3 25 rfl rfl rfl rfl rfl rfl check_ud11Sub_r9_0 check_ud11Node_r9_3

def ud11Cand_r6 : List Nat := [2, 5, 6, 9, 12, 17, 18, 19, 21, 22, 24, 25, 27, 28, 30, 31, 34, 35, 36, 37, 40, 41, 42, 43, 45, 47, 48, 49, 50, 51, 52, 55, 56, 57, 59, 60, 61, 62, 64, 65, 66, 68, 70, 71, 72, 75, 76, 80, 81, 82, 83, 85, 87, 89, 90, 91, 92, 95, 96, 97, 98, 99, 101, 102, 104, 105, 107, 111, 113, 114, 115, 116, 117, 118, 120]

def ud11Tree_r6 : UD11BoundTree :=
  .branch 64
    (.branch 104
      (.cover [.moser 56 96 27 57 95 55 28, .tri 9 36 37, .tri 12 50 51, .tri 49 107 118, .tri 48 59 117, .tri 24 87 98, .tri 22 60 61, .tri 62 89 90, .tri 31 113 114, .tri 42 43 70, .tri 19 101 102, .tri 17 18 45, .tri 81 82 120, .tri 71 72 99, .s1 30, .s1 80, .s1 83, .edge 2 40, .edge 5 68, .edge 34 97, .edge 47 85])
      (.cover [.moser 2 57 68 95 96 40 41, .tri 9 36 37, .tri 21 48 49, .tri 12 50 51, .tri 19 101 102, .tri 18 76 87, .tri 81 82 120, .tri 24 35 98, .tri 62 89 90, .tri 42 43 70, .tri 30 31 113, .tri 45 56 114, .tri 27 28 55, .tri 22 60 61, .tri 71 72 99, .s1 83, .edge 5 115, .edge 17 80, .s1 52, .edge 34 97, .edge 59 117, .edge 66 105, .edge 47 85, .edge 107 118]))
    (.branch 98
      (.cover [.moser 22 27 28 85 96 80 91, .moser 99 104 105 41 52 36 47, .tri 21 48 49, .tri 2 65 76, .tri 6 17 75, .tri 12 50 51, .tri 9 61 72, .tri 62 89 90, .tri 42 43 70, .tri 19 101 102, .tri 30 31 113, .tri 81 82 120, .tri 56 57 95, .s1 37, .s1 71, .edge 18 45, .edge 34 92, .edge 66 55, .edge 68 107, .edge 111 83, .edge 25 118, .edge 114 115, .edge 116 117])
      (.branch 76
        (.cover [.moser 56 96 27 57 95 55 28, .tri 40 41 68, .tri 9 91 92, .tri 19 101 102, .tri 21 48 49, .tri 12 50 51, .tri 81 82 120, .tri 30 31 113, .tri 42 43 70, .tri 62 89 90, .tri 36 47 105, .tri 71 72 99, .tri 22 60 61, .tri 24 25 118, .s1 85, .s1 107, .edge 35 34, .edge 97 59, .edge 111 83, .edge 117 116, .edge 5 6, .edge 17 45, .edge 80 52, .edge 114 115])
        (.branch 36
          (.cover [.moser 115 41 68 52 104 5 57, .moser 22 27 28 85 96 80 91, .tri 12 50 51, .tri 21 48 49, .tri 19 101 102, .tri 17 18 45, .tri 81 82 120, .tri 42 43 70, .tri 62 89 90, .tri 30 31 113, .tri 2 60 71, .tri 24 117 118, .s1 107, .edge 40 92, .edge 61 72, .edge 65 55, .s1 66, .edge 83 111, .edge 59 97, .edge 34 6, .s1 116, .edge 87 114, .edge 56 95])
          (.branch 41
            (.cover [.moser 22 27 28 85 96 80 91, .tri 47 105 116, .tri 6 17 75, .tri 5 57 115, .tri 9 61 72, .tri 45 56 114, .tri 50 102 113, .tri 51 62 120, .tri 12 70 81, .tri 19 71 82, .tri 43 90 101, .tri 24 25 118, .tri 21 48 49, .s1 107, .edge 18 87, .edge 35 34, .edge 60 59, .s1 97, .edge 66 55, .edge 92 65, .s1 117, .edge 95 37, .edge 89 31, .edge 83 111])
            (.branch 115
              (.cover [.tri 6 17 75, .tri 12 50 51, .tri 21 48 49, .tri 24 25 118, .tri 28 80 91, .tri 62 89 90, .tri 81 82 120, .tri 19 101 102, .tri 30 31 113, .tri 42 43 70, .tri 27 55 65, .tri 2 60 71, .tri 9 61 72, .edge 18 45, .edge 35 34, .edge 37 95, .s1 56, .edge 66 105, .edge 83 111, .edge 92 40, .edge 68 107, .edge 99 47, .edge 85 96, .edge 97 59, .s1 117])
              (.cover [.moser 22 27 28 85 96 80 91, .tri 5 57 68, .tri 6 17 75, .tri 47 105 116, .tri 43 90 101, .tri 31 42 89, .tri 12 70 81, .tri 50 102 113, .tri 19 30 82, .tri 51 62 120, .tri 45 56 114, .tri 9 61 72, .tri 2 60 71, .tri 49 107 118, .tri 48 59 111, .edge 18 87, .edge 21 104, .edge 37 95, .edge 40 92, .edge 52 99, .edge 66 55, .edge 65 117, .edge 83 25, .edge 24 35, .edge 34 97]))))))

theorem check_ud11Tree_r6 :
    checkUD11Bound ud11Tree_r6 ud11Cand_r6 26 = true := rfl

def ud11Cand_r10 : List Nat := [2, 5, 6, 9, 12, 16, 17, 19, 21, 22, 24, 27, 28, 30, 31, 34, 35, 36, 37, 40, 41, 42, 43, 47, 48, 49, 50, 51, 55, 56, 57, 59, 62, 64, 65, 67, 68, 70, 73, 75, 76, 80, 81, 82, 84, 85, 89, 90, 91, 92, 95, 96, 97, 98, 99, 101, 102, 104, 105, 111, 113, 115, 116, 118, 120]

def ud11Tree_r10 : UD11BoundTree :=
  .cover [.moser 2 57 68 95 96 40 41, .moser 65 91 28 64 92 55 27, .tri 9 56 67, .tri 16 17 99, .tri 22 115 116, .tri 19 30 82, .tri 50 102 113, .tri 51 62 120, .tri 12 70 81, .tri 43 90 101, .tri 31 42 89, .tri 37 75 76, .tri 36 47 105, .tri 48 59 111, .tri 21 73 84, .tri 24 35 98, .s1 85, .s1 104, .edge 5 6, .edge 34 97, .edge 49 118, .s1 80]

theorem check_ud11Tree_r10 :
    checkUD11Bound ud11Tree_r10 ud11Cand_r10 26 = true := rfl

def ud11Cand_r4 : List Nat := [5, 6, 9, 12, 16, 17, 21, 22, 24, 25, 27, 28, 30, 31, 35, 36, 37, 42, 47, 49, 50, 52, 55, 56, 57, 59, 62, 64, 66, 67, 68, 70, 73, 75, 80, 82, 83, 85, 90, 91, 92, 97, 99, 101, 102, 104, 105, 107, 108, 111, 115, 116, 120]

def ud11Tree_r4 : UD11BoundTree :=
  .cover [.moser 9 64 75 91 92 36 37, .tri 16 17 99, .tri 28 55 56, .tri 66 67 105, .tri 5 57 68, .tri 52 104 115, .edge 6 116, .edge 47 85, .edge 22 80, .edge 12 50, .edge 102 101, .edge 21 49, .edge 107 108, .edge 97 59, .edge 70 42, .edge 111 83, .edge 25 24, .edge 31 30, .edge 35 73, .edge 82 120, .edge 27 90, .s1 62]

theorem check_ud11Tree_r4 :
    checkUD11Bound ud11Tree_r4 ud11Cand_r4 26 = true := rfl

def ud11Cand_r2 : List Nat := [5, 6, 21, 24, 25, 27, 28, 30, 31, 35, 36, 37, 40, 41, 42, 47, 49, 52, 55, 57, 59, 62, 64, 66, 68, 73, 80, 82, 83, 85, 90, 91, 92, 95, 96, 97, 101, 102, 104, 107, 108, 111, 120]

def ud11Tree_r2 : UD11BoundTree :=
  .cover [.tri 41 52 104, .tri 5 57 68, .tri 27 85 96, .tri 28 80 91, .edge 6 64, .edge 40 92, .edge 42 31, .edge 30 82, .edge 47 36, .edge 37 95, .edge 55 66, .edge 102 101, .edge 90 62, .s1 120, .edge 21 49, .edge 73 35, .edge 24 25, .edge 83 111, .edge 59 97, .edge 107 108]

theorem check_ud11Tree_r2 :
    checkUD11Bound ud11Tree_r2 ud11Cand_r2 26 = true := rfl

def ud11Cand_r3 : List Nat := [24, 27, 28, 31, 36, 37, 40, 41, 47, 49, 50, 52, 55, 59, 62, 64, 66, 70, 73, 75, 80, 82, 83, 85, 91, 92, 95, 96, 101, 104, 105, 108]

def ud11Tree_r3 : UD11BoundTree :=
  .cover [.tri 27 85 96, .tri 28 80 91, .tri 41 52 104, .tri 36 47 105, .edge 40 92, .edge 55 66, .edge 64 75, .edge 37 95, .edge 24 62, .edge 73 101, .edge 49 50, .edge 82 83, .edge 31 59, .edge 70 108]

theorem check_ud11Tree_r3 :
    checkUD11Bound ud11Tree_r3 ud11Cand_r3 26 = true := rfl

def ud11Cand_r7 : List Nat := [24, 31, 36, 41, 49, 50, 57, 59, 62, 64, 68, 70, 73, 75, 82, 83, 91, 101, 104, 105, 108]

def ud11Tree_r7 : UD11BoundTree :=
  .cover [.s1 24, .s1 31, .s1 36, .s1 41, .s1 49, .s1 50, .s1 57, .s1 59, .s1 62, .s1 64, .s1 68, .s1 70, .s1 73, .s1 75, .s1 82, .s1 83, .s1 91, .s1 101, .s1 104, .s1 105, .s1 108]

theorem check_ud11Tree_r7 :
    checkUD11Bound ud11Tree_r7 ud11Cand_r7 26 = true := rfl

def ud11Cand_r8 : List Nat := [31, 49, 50, 59, 70, 73, 83, 101, 108]

def ud11Tree_r8 : UD11BoundTree :=
  .cover [.s1 31, .s1 49, .s1 50, .s1 59, .s1 70, .s1 73, .s1 83, .s1 101, .s1 108]

theorem check_ud11Tree_r8 :
    checkUD11Bound ud11Tree_r8 ud11Cand_r8 26 = true := rfl

end HadwigerNelson.UD11Cert
