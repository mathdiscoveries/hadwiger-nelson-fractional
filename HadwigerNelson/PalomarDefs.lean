/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import HadwigerNelson.Basic
public import HadwigerNelson.AlgebraicUnitGraphs
public import HadwigerNelson.FractionalCertificates
public import HadwigerNelson.CompactExtensions
public import HadwigerNelson.ExtremalBarriers
public import HadwigerNelson.SpindleTreeTorus

/-!
# Tactic-Free Specification Definitions for `HadwigerNelson`

Self-contained, tactic-free (`0 by` in `def`/`abbrev`) specification definitions matching
`Challenge.lean` bit-for-bit for Palomar Comparator verification:
* Finite-field unit-distance graphs `UDPrimeGraph p` (`SimpleGraph.fromRel`) and order-`7`
  mod-`49` Hensel quotient graphs `Mod49QuotGraph d` (`mod49QuotProj`, `mod49QuotToMod7`)
* Algebraic squared-distance formulas `quadSqDist` and `biquadSqDist` and real subfield
  membership predicates `InQuadField` and `InBiquadField`
* Tactic-free concrete graph wrappers `EdgeListGraph`, `AdjListGraph`, `MultiSpindleSpec`,
  `SCombSpec`, and concrete graph abbreviations (`K3GraphSpec`, `Cycle5GraphSpec`,
  `MoserSpindleSpec`, `GolombG10Spec`, `GeomM2Spec`, `MRVZG27Spec`, `G8StarSpec`, `G9StarSpec`,
  `G26Spec`, `G23Spec`, `G_FU57_combSpec`, `G_FU57_parSpec`, `G_FU57Spec`, `G_FU57_outSpec`,
  `G_AS29_69Spec`, `SCombTorusMod3Spec`).

Generated and checked by AI systems.
-/

@[expose] public section

namespace HadwigerNelson

/-- Squared Euclidean norm `x^2 + y^2` in `(ZMod p) × (ZMod p)`. -/
def zmodSqNorm (p : ℕ) (u : ZMod p × ZMod p) : ZMod p :=
  u.1 ^ 2 + u.2 ^ 2

/-- On `ZMod p × ZMod p`, distinct vertices are adjacent iff the sum of squares of their coordinate differences is 1. For prime p this is `UD(𝔽_p²)`. -/
def UDPrimeGraph (p : ℕ) : SimpleGraph (ZMod p × ZMod p) :=
  SimpleGraph.fromRel fun u v => zmodSqNorm p (u - v) = 1

/-- Canonical `343`-vertex quotient projection `(ℤ/49ℤ)² → (ℤ/49ℤ) × (ℤ/7ℤ)` for each of the
`8` order-`7` directions in `ℙ¹(𝔽₇)`: `none` gives `(x, y) ↦ (y, x mod 7)` (kernel `⟨(7, 0)⟩`),
and `some a` gives `(x, y) ↦ (x - a·y, y mod 7)` (kernel `⟨(7a, 7)⟩`). -/
def mod49QuotProj (d : Option (ZMod 7)) (p : ZMod 49 × ZMod 49) : ZMod 49 × ZMod 7 :=
  match d with
  | none => (p.2, ZMod.castHom (⟨7, rfl⟩ : 7 ∣ 49) (ZMod 7) p.1)
  | some a => (p.1 - (a.val : ZMod 49) * p.2, ZMod.castHom (⟨7, rfl⟩ : 7 ∣ 49) (ZMod 7) p.2)

/-- Reduction from the `343`-vertex order-`7` quotient `ZMod 49 × ZMod 7` to `𝔽₇² = ZMod 7 × ZMod 7`,
satisfying `mod49QuotToMod7 d (mod49QuotProj d (x, y)) = (x mod 7, y mod 7)`. -/
def mod49QuotToMod7 (d : Option (ZMod 7)) (u : ZMod 49 × ZMod 7) : ZMod 7 × ZMod 7 :=
  match d with
  | none => (u.2, ZMod.castHom (⟨7, rfl⟩ : 7 ∣ 49) (ZMod 7) u.1)
  | some a => (ZMod.castHom (⟨7, rfl⟩ : 7 ∣ 49) (ZMod 7) u.1 + a * u.2, u.2)

/-- Order-`7` Hensel quotient graph `Q_d = UD((ℤ/49ℤ)²) / ⟨7 v_d⟩` on `ZMod 49 × ZMod 7`
(`343` vertices): two cosets `u, v` are adjacent iff `u - v` is the image under `mod49QuotProj d`
of a unit-norm step `w ∈ (ℤ/49ℤ)²` (`zmodSqNorm 49 w = 1`). -/
def Mod49QuotGraph (d : Option (ZMod 7)) : SimpleGraph (ZMod 49 × ZMod 7) :=
  SimpleGraph.fromRel fun u v =>
    ∃ w : ZMod 49 × ZMod 49, zmodSqNorm 49 w = 1 ∧ mod49QuotProj d w = u - v

/-- Formal algebraic squared Euclidean distance in the coefficient plane over `ℚ[X]/(X² - D)`
represented on `(ℚ × ℚ) × (ℚ × ℚ)`: for `p = ((x₁, x₂), (y₁, y₂))`, returns the `(1, X)`-components
of `(dx₁ + dx₂ X)² + (dy₁ + dy₂ X)² mod (X² - D)` (representing squared distance in `ℚ(√D)²` when
`D` is positive nonsquare). -/
def quadSqDist (D : ℤ) (p q : (ℚ × ℚ) × (ℚ × ℚ)) : ℚ × ℚ :=
  let dx0 := p.1.1 - q.1.1
  let dx1 := p.1.2 - q.1.2
  let dy0 := p.2.1 - q.2.1
  let dy1 := p.2.2 - q.2.2
  (dx0 ^ 2 + (D : ℚ) * dx1 ^ 2 + dy0 ^ 2 + (D : ℚ) * dy1 ^ 2,
   2 * (dx0 * dx1 + dy0 * dy1))

/-- Square of an element `a + b√3 + c√11 + d√33` in `K = ℚ(√3, √11)`. -/
def biquadSq (x : ℚ × ℚ × ℚ × ℚ) : ℚ × ℚ × ℚ × ℚ :=
  let (a, b, c, d) := x
  (a * a + 3 * b * b + 11 * c * c + 33 * d * d,
   2 * (a * b + 11 * c * d),
   2 * (a * c + 3 * b * d),
   2 * (a * d + b * c))

/-- Coordinatewise difference in `K = ℚ(√3, √11)`. -/
def biquadSub (x y : ℚ × ℚ × ℚ × ℚ) : ℚ × ℚ × ℚ × ℚ :=
  (x.1 - y.1, x.2.1 - y.2.1, x.2.2.1 - y.2.2.1, x.2.2.2 - y.2.2.2)

/-- Coordinatewise sum in `K = ℚ(√3, √11)`. -/
def biquadAdd (x y : ℚ × ℚ × ℚ × ℚ) : ℚ × ℚ × ℚ × ℚ :=
  (x.1 + y.1, x.2.1 + y.2.1, x.2.2.1 + y.2.2.1, x.2.2.2 + y.2.2.2)

/-- Algebraic squared Euclidean distance in `K² = ℚ(√3, √11)²`. -/
def biquadSqDist (p q : (ℚ × ℚ × ℚ × ℚ) × (ℚ × ℚ × ℚ × ℚ)) : ℚ × ℚ × ℚ × ℚ :=
  biquadAdd (biquadSq (biquadSub p.1 q.1)) (biquadSq (biquadSub p.2 q.2))

/-- Real membership predicate `{a + b√D : a, b ∈ ℚ} ⊂ ℝ` (equal to `ℚ(√D) ⊂ ℝ` for positive nonsquare `D`). -/
def InQuadField (D : ℤ) (x : ℝ) : Prop :=
  ∃ a b : ℚ, x = (a : ℝ) + (b : ℝ) * Real.sqrt (D : ℝ)

/-- Real membership predicate for `K = ℚ(√3, √11) ⊂ ℝ`. -/
def InBiquadField (x : ℝ) : Prop :=
  ∃ a b c d : ℚ,
    x = (a : ℝ) + (b : ℝ) * Real.sqrt 3 + (c : ℝ) * Real.sqrt 11 +
      (d : ℝ) * (Real.sqrt 3 * Real.sqrt 11)

/-- Tactic-free `SimpleGraph (Fin n)` built from an undirected edge list `List (Nat × Nat)`. -/
def EdgeListGraph (n : ℕ) (edges : List (Nat × Nat)) : SimpleGraph (Fin n) :=
  SimpleGraph.fromRel fun u v => edgeListAdjBool edges u.val v.val = true

/-- Tactic-free `SimpleGraph (Fin n)` built from an adjacency-list oracle `Nat → List Nat`. -/
def AdjListGraph (n : ℕ) (nbrs : Nat → List Nat) : SimpleGraph (Fin n) :=
  SimpleGraph.fromRel fun u v => adjListBool nbrs u.val v.val = true

/-- Tactic-free `m`-cap single-diamond amalgamation graph `M^(m)` (`|V| = 4 + 3m`, `|E| = 5 + 6m`). -/
def MultiSpindleSpec (m : ℕ) : SimpleGraph (MultiSpindleVert m) :=
  SimpleGraph.fromRel (multiSpindleAdj m)

/-- Tactic-free combinatorial spindle-inflation graph `𝒮_comb(H)` on `T = ℤ[1, ω₁]`. -/
def SCombSpec {n k : ℕ} (core : Fin n → ℤ × ℤ) (caps : Fin k → Fin n × Fin n) :
    SimpleGraph (SCombVert n k) :=
  SimpleGraph.fromRel (scombAdj core caps)

/-- Concrete specification graph abbreviations (tactic-free). -/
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

end HadwigerNelson
