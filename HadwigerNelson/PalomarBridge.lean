/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import HadwigerNelson.Basic
public import HadwigerNelson.FiniteFieldUD19
public import HadwigerNelson.FiniteFieldPrimes
public import HadwigerNelson.AlgebraicUnitGraphs
public import HadwigerNelson.FractionalCertificates
public import HadwigerNelson.CompactExtensions
public import HadwigerNelson.ExtremalBarriers
public import HadwigerNelson.SpindleTreeTorus
public import HadwigerNelson.PalomarDefs

public import Mathlib.Tactic.LinearCombination

/-!
# Palomar Comparator Bridge Theorems for `HadwigerNelson`

Connects the tactic-free specification definitions in `HadwigerNelson.PalomarDefs` (which match
`Challenge.lean` bit-for-bit) to the full pure-kernel proofs across `HadwigerNelson`.

Generated and checked by AI systems.
-/

@[expose] public section

namespace HadwigerNelson

/-! ## Internal Equality & Coordinate Bridges -/

section Bridges

theorem EdgeListGraph_eq_graphOfEdgeList (n : ℕ) (edges : List (Nat × Nat)) :
    EdgeListGraph n edges = graphOfEdgeList n edges := by
  ext u v
  change (u ≠ v ∧ (edgeListAdjBool edges u.val v.val = true ∨ edgeListAdjBool edges v.val u.val = true)) ↔
    edgeListAdjBool edges u.val v.val = true
  constructor
  · rintro ⟨_, h | h⟩
    · exact h
    · rwa [edgeListAdjBool_symm] at h
  · intro h
    refine ⟨?_, Or.inl h⟩
    rintro rfl
    rw [edgeListAdjBool_irrefl] at h
    exact Bool.false_ne_true h

theorem AdjListGraph_eq_graphOfAdjList (n : ℕ) (nbrs : Nat → List Nat)
    (hsymm : ∀ u v : Fin n, adjListBool nbrs u.val v.val = adjListBool nbrs v.val u.val)
    (hirr : ∀ u : Fin n, adjListBool nbrs u.val u.val = false) :
    AdjListGraph n nbrs = graphOfAdjList n nbrs hsymm hirr := by
  ext u v
  change (u ≠ v ∧ (adjListBool nbrs u.val v.val = true ∨ adjListBool nbrs v.val u.val = true)) ↔
    adjListBool nbrs u.val v.val = true
  constructor
  · rintro ⟨_, h | h⟩
    · exact h
    · rwa [hsymm v u] at h
  · intro h
    refine ⟨?_, Or.inl h⟩
    rintro rfl
    rw [hirr u] at h
    exact Bool.false_ne_true h

theorem K3GraphSpec_eq : K3GraphSpec = K3Graph :=
  EdgeListGraph_eq_graphOfEdgeList 3 k3Edges

theorem Cycle5GraphSpec_eq : Cycle5GraphSpec = cycle5Graph :=
  EdgeListGraph_eq_graphOfEdgeList 5 cycle5Edges

theorem MoserSpindleSpec_eq : MoserSpindleSpec = MoserSpindle :=
  EdgeListGraph_eq_graphOfEdgeList 7 moserEdges

theorem GolombG10Spec_eq : GolombG10Spec = GolombG10 :=
  EdgeListGraph_eq_graphOfEdgeList 10 golombEdges

theorem GeomM2Spec_eq : GeomM2Spec = GeomM2_10 :=
  EdgeListGraph_eq_graphOfEdgeList 10 geomM2Edges

theorem MRVZG27Spec_eq : MRVZG27Spec = MRVZG27 :=
  EdgeListGraph_eq_graphOfEdgeList 27 mrvzG27Edges

theorem G8StarSpec_eq : G8StarSpec = G8Star :=
  EdgeListGraph_eq_graphOfEdgeList 8 g8StarEdges

theorem G9StarSpec_eq : G9StarSpec = G9Star :=
  EdgeListGraph_eq_graphOfEdgeList 9 g9StarEdges

theorem G26Spec_eq : G26Spec = G26 :=
  AdjListGraph_eq_graphOfAdjList 26 g26Nbrs g26Nbrs_symm g26Nbrs_irr

theorem G23Spec_eq : G23Spec = G23 :=
  AdjListGraph_eq_graphOfAdjList 23 g23Nbrs g23Nbrs_symm g23Nbrs_irr

theorem G_FU57_combSpec_eq : G_FU57_combSpec = G_FU57_comb :=
  AdjListGraph_eq_graphOfAdjList 57 fu57CombNbrs fu57CombNbrs_symm fu57CombNbrs_irr

theorem G_FU57_parSpec_eq : G_FU57_parSpec = G_FU57_par :=
  AdjListGraph_eq_graphOfAdjList 57 fu57ParNbrs fu57ParNbrs_symm fu57ParNbrs_irr

theorem G_FU57Spec_eq : G_FU57Spec = G_FU57 :=
  AdjListGraph_eq_graphOfAdjList 57 fu57FullNbrs fu57FullNbrs_symm fu57FullNbrs_irr

theorem G_FU57_outSpec_eq : G_FU57_outSpec = G_FU57_out :=
  AdjListGraph_eq_graphOfAdjList 57 fu57OutNbrs fu57OutNbrs_symm fu57OutNbrs_irr

theorem G_AS29_69Spec_eq : G_AS29_69Spec = G_AS29_69 :=
  AdjListGraph_eq_graphOfAdjList 69 g69Nbrs g69Nbrs_symm g69Nbrs_irr

theorem SCombTorusMod3Spec_eq : SCombTorusMod3Spec = SCombTorusMod3 :=
  AdjListGraph_eq_graphOfAdjList 90 torusMod3Nbrs torusMod3Nbrs_symm torusMod3Nbrs_irr

theorem UDPrimeGraph_3_eq : UDPrimeGraph 3 = UD3 := by
  ext u v
  change (u ≠ v ∧ (zmodSqNorm 3 (u - v) = 1 ∨ zmodSqNorm 3 (v - u) = 1)) ↔ norm3 (u - v) = 1
  constructor
  · rintro ⟨_, h | h⟩
    · exact h
    · have hneg : v - u = -(u - v) := by abel
      change norm3 (v - u) = 1 at h
      rwa [hneg, norm3_neg] at h
  · intro h
    refine ⟨?_, Or.inl h⟩
    rintro rfl
    exact UD3.loopless.irrefl u h

theorem UDPrimeGraph_7_eq : UDPrimeGraph 7 = UD7 := by
  ext u v
  change (u ≠ v ∧ (zmodSqNorm 7 (u - v) = 1 ∨ zmodSqNorm 7 (v - u) = 1)) ↔ norm7 (u - v) = 1
  constructor
  · rintro ⟨_, h | h⟩
    · exact h
    · have hneg : v - u = -(u - v) := by abel
      change norm7 (v - u) = 1 at h
      rwa [hneg, norm7_neg] at h
  · intro h
    refine ⟨?_, Or.inl h⟩
    rintro rfl
    exact UD7.loopless.irrefl u h

theorem UDPrimeGraph_11_eq : UDPrimeGraph 11 = UD11 := by
  ext u v
  change (u ≠ v ∧ (zmodSqNorm 11 (u - v) = 1 ∨ zmodSqNorm 11 (v - u) = 1)) ↔ norm11 (u - v) = 1
  constructor
  · rintro ⟨_, h | h⟩
    · exact h
    · have hneg : v - u = -(u - v) := by abel
      change norm11 (v - u) = 1 at h
      rwa [hneg, norm11_neg] at h
  · intro h
    refine ⟨?_, Or.inl h⟩
    rintro rfl
    exact UD11.loopless.irrefl u h

theorem UDPrimeGraph_19_eq : UDPrimeGraph 19 = UD19 := by
  ext u v
  change (u ≠ v ∧ (zmodSqNorm 19 (u - v) = 1 ∨ zmodSqNorm 19 (v - u) = 1)) ↔ norm19 (u - v) = 1
  constructor
  · rintro ⟨_, h | h⟩
    · exact h
    · have hneg : v - u = -(u - v) := by abel
      change norm19 (v - u) = 1 at h
      rwa [hneg, norm19_neg] at h
  · intro h
    refine ⟨?_, Or.inl h⟩
    rintro rfl
    exact UD19.loopless.irrefl u h

theorem UDPrimeGraph_23_eq : UDPrimeGraph 23 = UD23 := by
  ext u v
  change (u ≠ v ∧ (zmodSqNorm 23 (u - v) = 1 ∨ zmodSqNorm 23 (v - u) = 1)) ↔ norm23 (u - v) = 1
  constructor
  · rintro ⟨_, h | h⟩
    · exact h
    · have hneg : v - u = -(u - v) := by abel
      change norm23 (v - u) = 1 at h
      rwa [hneg, norm23_neg] at h
  · intro h
    refine ⟨?_, Or.inl h⟩
    rintro rfl
    exact UD23.loopless.irrefl u h

theorem UDPrimeGraph_31_eq : UDPrimeGraph 31 = UD31 := by
  ext u v
  change (u ≠ v ∧ (zmodSqNorm 31 (u - v) = 1 ∨ zmodSqNorm 31 (v - u) = 1)) ↔ norm31 (u - v) = 1
  constructor
  · rintro ⟨_, h | h⟩
    · exact h
    · have hneg : v - u = -(u - v) := by abel
      change norm31 (v - u) = 1 at h
      rwa [hneg, norm31_neg] at h
  · intro h
    refine ⟨?_, Or.inl h⟩
    rintro rfl
    exact UD31.loopless.irrefl u h

theorem MultiSpindleSpec_eq (m : ℕ) : MultiSpindleSpec m = MultiSpindle m := by
  ext u v
  change (u ≠ v ∧ (multiSpindleAdj m u v ∨ multiSpindleAdj m v u)) ↔ (MultiSpindle m).Adj u v
  constructor
  · rintro ⟨_, h | h⟩
    · exact h
    · have h' : (MultiSpindle m).Adj v u := h
      exact h'.symm
  · intro h
    exact ⟨(MultiSpindle m).ne_of_adj h, Or.inl h⟩

theorem SCombSpec_eq {n k : ℕ} (core : Fin n → ℤ × ℤ) (caps : Fin k → Fin n × Fin n) :
    SCombSpec core caps = SCombGraph core caps := by
  ext u v
  change (u ≠ v ∧ (scombAdj core caps u v ∨ scombAdj core caps v u)) ↔
    (SCombGraph core caps).Adj u v
  constructor
  · rintro ⟨_, h | h⟩
    · exact h
    · have h' : (SCombGraph core caps).Adj v u := h
      exact h'.symm
  · intro h
    exact ⟨(SCombGraph core caps).ne_of_adj h, Or.inl h⟩

def toQuadExtPair (D : ℤ) (p : (ℚ × ℚ) × (ℚ × ℚ)) : QuadExt D × QuadExt D :=
  (⟨p.1.1, p.1.2⟩, ⟨p.2.1, p.2.2⟩)

def ofQuadExtPair {D : ℤ} (p : QuadExt D × QuadExt D) : (ℚ × ℚ) × (ℚ × ℚ) :=
  ((p.1.a, p.1.b), (p.2.a, p.2.b))

theorem toQuadExtPair_injective (D : ℤ) : Function.Injective (toQuadExtPair D) := by
  intro p q h
  rcases p with ⟨⟨p11, p12⟩, ⟨p21, p22⟩⟩
  rcases q with ⟨⟨q11, q12⟩, ⟨q21, q22⟩⟩
  simp only [toQuadExtPair, Prod.mk.injEq, QuadExt.mk.injEq] at h
  rcases h with ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩
  rfl

theorem ofQuadExtPair_injective (D : ℤ) : Function.Injective (@ofQuadExtPair D) := by
  intro p q h
  rcases p with ⟨⟨p11, p12⟩, ⟨p21, p22⟩⟩
  rcases q with ⟨⟨q11, q12⟩, ⟨q21, q22⟩⟩
  simp only [ofQuadExtPair, Prod.mk.injEq] at h
  rcases h with ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩
  rfl

theorem quadSqDist_eq_one_iff (D : ℤ) (p q : (ℚ × ℚ) × (ℚ × ℚ)) :
    quadSqDist D p q = (1, 0) ↔ sqDist (toQuadExtPair D p) (toQuadExtPair D q) = 1 := by
  rcases p with ⟨⟨p11, p12⟩, ⟨p21, p22⟩⟩
  rcases q with ⟨⟨q11, q12⟩, ⟨q21, q22⟩⟩
  simp only [quadSqDist, sqDist, sq, toQuadExtPair, Prod.mk.injEq, QuadExt.ext_iff,
    QuadExt.add_a, QuadExt.add_b, QuadExt.mul_a, QuadExt.mul_b,
    QuadExt.sub_a, QuadExt.sub_b, QuadExt.one_a, QuadExt.one_b]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨by linear_combination h1, by linear_combination h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨by linear_combination h1, by linear_combination h2⟩

def toBiquadKPair (p : (ℚ × ℚ × ℚ × ℚ) × (ℚ × ℚ × ℚ × ℚ)) : BiquadK × BiquadK :=
  (⟨p.1.1, p.1.2.1, p.1.2.2.1, p.1.2.2.2⟩, ⟨p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2⟩)

theorem biquadSqDist_eq_one_iff (p q : (ℚ × ℚ × ℚ × ℚ) × (ℚ × ℚ × ℚ × ℚ)) :
    biquadSqDist p q = (1, 0, 0, 0) ↔ sqDist (toBiquadKPair p) (toBiquadKPair q) = 1 := by
  rcases p with ⟨⟨pa, pb, pc, pd⟩, ⟨px, py, pz, pw⟩⟩
  rcases q with ⟨⟨qa, qb, qc, qd⟩, ⟨qx, qy, qz, qw⟩⟩
  simp only [biquadSqDist, biquadAdd, biquadSq, biquadSub, sqDist, sq, toBiquadKPair,
    Prod.mk.injEq, BiquadK.ext_iff,
    BiquadK.add_a, BiquadK.add_b, BiquadK.add_c, BiquadK.add_d,
    BiquadK.mul_a, BiquadK.mul_b, BiquadK.mul_c, BiquadK.mul_d,
    BiquadK.sub_a, BiquadK.sub_b, BiquadK.sub_c, BiquadK.sub_d,
    BiquadK.one_a, BiquadK.one_b, BiquadK.one_c, BiquadK.one_d]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨by linear_combination h1, by linear_combination h2,
           by linear_combination h3, by linear_combination h4⟩
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨by linear_combination h1, by linear_combination h2,
           by linear_combination h3, by linear_combination h4⟩

theorem quadExt_toReal_mem_InQuadField {D : ℤ} (hD : 0 ≤ (D : ℝ)) (x : QuadExt D) :
    InQuadField D (QuadExt.toReal hD x) :=
  ⟨x.a, x.b, rfl⟩

theorem biquadK_toReal_mem_InBiquadField (x : BiquadK) :
    InBiquadField (BiquadK.toReal x) :=
  ⟨x.a, x.b, x.c, x.d, rfl⟩

end Bridges

/-! ## Compared Main Theorems (Palomar Specification Surface) -/

/-- Global 2-coloring of the quadratic plane `ℚ(√33)²`. -/
theorem q_sqrt33_plane_two_colorable_spec :
    ∃ c : ((ℚ × ℚ) × (ℚ × ℚ)) → Fin 2,
      ∀ p q : (ℚ × ℚ) × (ℚ × ℚ), quadSqDist 33 p q = (1, 0) → c p ≠ c q := by
  obtain ⟨c, hc⟩ := q_sqrt33_plane_two_colorable
  exact ⟨fun p => c (toQuadExtPair 33 p), fun p q h =>
    hc (toQuadExtPair 33 p) (toQuadExtPair 33 q) ((quadSqDist_eq_one_iff 33 p q).mp h)⟩

/-- Global 3-coloring of the quadratic plane `ℚ(√3)²`. -/
theorem q_sqrt3_plane_three_colorable_spec :
    ∃ c : ((ℚ × ℚ) × (ℚ × ℚ)) → Fin 3,
      ∀ p q : (ℚ × ℚ) × (ℚ × ℚ), quadSqDist 3 p q = (1, 0) → c p ≠ c q := by
  obtain ⟨c, hc⟩ := q_sqrt3_plane_three_colorable
  exact ⟨fun p => c (toQuadExtPair 3 p), fun p q h =>
    hc (toQuadExtPair 3 p) (toQuadExtPair 3 q) ((quadSqDist_eq_one_iff 3 p q).mp h)⟩

/-- Global 4-coloring of the biquadratic plane `K² = ℚ(√3, √11)²`. -/
theorem k_plane_four_colorable_spec :
    ∃ c : ((ℚ × ℚ × ℚ × ℚ) × (ℚ × ℚ × ℚ × ℚ)) → Fin 4,
      ∀ p q : (ℚ × ℚ × ℚ × ℚ) × (ℚ × ℚ × ℚ × ℚ), biquadSqDist p q = (1, 0, 0, 0) → c p ≠ c q := by
  obtain ⟨c, hc⟩ := k_plane_four_colorable
  exact ⟨fun p => c (toBiquadKPair p), fun p q h =>
    hc (toBiquadKPair p) (toBiquadKPair q) ((biquadSqDist_eq_one_iff p q).mp h)⟩

/-- Induced planar unit-distance embedding of the 27-vertex, 49-edge Moser-lattice graph `G₂₇` in `K² ⊂ ℝ²`. -/
theorem mrvzG27_induced_in_biquad_real :
    ∃ pts : Fin 27 → ℝ × ℝ,
      (∀ v : Fin 27, InBiquadField (pts v).1 ∧ InBiquadField (pts v).2) ∧
      IsInducedUnitDistanceEmbedding MRVZG27Spec pts := by
  rw [MRVZG27Spec_eq]
  refine ⟨_, ?_, mrvzG27_in_real⟩
  exact fun v =>
    ⟨biquadK_toReal_mem_InBiquadField ((ptsG27_Z12 v).1.toBiquadK 12),
     biquadK_toReal_mem_InBiquadField ((ptsG27_Z12 v).2.toBiquadK 12)⟩

/-- Ordinary chromatic and fractional chromatic numbers of the 27-vertex graph `G₂₇`: `χ = χ_f = 3`. -/
theorem mrvzG27_three_colorable_and_chi_f_three :
    (∃ c : Fin 27 → Fin 3, ∀ u v : Fin 27, MRVZG27Spec.Adj u v → c u ≠ c v) ∧
    HasFractionalChromaticNumber MRVZG27Spec 3 := by
  rw [MRVZG27Spec_eq]
  exact ⟨⟨mrvzG27ColorVec, mrvzG27_three_coloring_valid⟩, mrvzG27_chi_f_exact⟩

/-- `UD(𝔽₇²)` (`49` vertices) is 8-regular, vertex-transitive, and triangle-free. -/
theorem ud7_regular_and_vertex_transitive :
    (∀ u : ZMod 7 × ZMod 7, ∃ S : Finset (ZMod 7 × ZMod 7),
      S.card = 8 ∧ ∀ v, v ∈ S ↔ (UDPrimeGraph 7).Adj u v) ∧
    (∀ u v : ZMod 7 × ZMod 7, ∃ φ : UDPrimeGraph 7 ≃g UDPrimeGraph 7, φ u = v) ∧
    (∀ u v w : ZMod 7 × ZMod 7,
      (UDPrimeGraph 7).Adj u v → (UDPrimeGraph 7).Adj v w → ¬ (UDPrimeGraph 7).Adj u w) := by
  rw [UDPrimeGraph_7_eq]
  exact ⟨fun u => ⟨UD7.neighborFinset u, ud7_regular u, fun v => by rw [SimpleGraph.mem_neighborFinset]⟩,
    ud7_vertex_transitive, ud7_triangle_free⟩

/-- Every independent set of `UD(𝔽₇²)` has cardinality at most `14`. -/
theorem ud7_alpha_le_14_spec (I : Finset (ZMod 7 × ZMod 7)) (hI : IsIndepSet (UDPrimeGraph 7) I) :
    I.card ≤ 14 := by
  rw [UDPrimeGraph_7_eq] at hI
  exact ud7_alpha_le_14 I hI

/-- Exact fractional chromatic number `χ_f(UD(𝔽₇²)) = 7 / 2`. -/
theorem ud7_chi_f_exact_spec : HasFractionalChromaticNumber (UDPrimeGraph 7) (7 / 2) := by
  rw [UDPrimeGraph_7_eq]
  exact ud7_chi_f_exact

/-- Global split-heptadic map from the coefficient plane over `ℚ[X]/(X² - d)` (formal squared
distance `quadSqDist d = (1, 0)`) into `UD(𝔽₇²)` whenever `7 ∣ t² - d` and `7 ∤ t` (which
permits arbitrary integer `d`, including square and negative `d`; for positive nonsquare `d`,
this interprets as the real quadratic plane `ℚ(√d)²`). -/
theorem q_sqrt_d_plane_hom_ud7_spec (d t : ℤ) (hdiv : (7 : ℤ) ∣ t ^ 2 - d) (hndiv : ¬ (7 : ℤ) ∣ t) :
    ∃ Φ : ((ℚ × ℚ) × (ℚ × ℚ)) → (ZMod 7 × ZMod 7),
      ∀ p q : (ℚ × ℚ) × (ℚ × ℚ), quadSqDist d p q = (1, 0) → (UDPrimeGraph 7).Adj (Φ p) (Φ q) := by
  rw [UDPrimeGraph_7_eq]
  obtain ⟨Φ, hΦ⟩ := q_sqrt_d_plane_hom_ud7 d t hdiv hndiv
  exact ⟨fun p => Φ (toQuadExtPair d p), fun p q h =>
    hΦ (toQuadExtPair d p) (toQuadExtPair d q) ((quadSqDist_eq_one_iff d p q).mp h)⟩

/-- Every finite graph with an injective `quadSqDist d` edge-preserving placement in the
coefficient plane over `ℚ[X]/(X² - d)` (`7 ∣ t² - d`, `7 ∤ t`; interpreted as the real
quadratic plane `ℚ(√d)²` when `d` is positive and nonsquare) admits a fractional coloring of
weight `7 / 2`. -/
theorem q_sqrt_d_udg_chi_f_le_seven_halves_spec {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (d t : ℤ) (hdiv : (7 : ℤ) ∣ t ^ 2 - d) (hndiv : ¬ (7 : ℤ) ∣ t)
    (pts : V → (ℚ × ℚ) × (ℚ × ℚ)) (hinj : Function.Injective pts)
    (hedge : ∀ ⦃u v : V⦄, G.Adj u v → quadSqDist d (pts u) (pts v) = (1, 0)) :
    ∃ fc : FractionalColoring G, fc.totalWeight = 7 / 2 :=
  q_sqrt_d_udg_chi_f_le_seven_halves d t hdiv hndiv (fun v => toQuadExtPair d (pts v))
    ⟨(toQuadExtPair_injective d).comp hinj,
     fun {_ _} h => (quadSqDist_eq_one_iff d _ _).mp (hedge h)⟩

/-- Every finite unit-distance graph in `ℚ(√11)²` admits a fractional coloring of weight `7 / 2`. -/
theorem q_sqrt11_udg_chi_f_le_seven_halves_spec {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (pts : V → (ℚ × ℚ) × (ℚ × ℚ)) (hinj : Function.Injective pts)
    (hedge : ∀ ⦃u v : V⦄, G.Adj u v → quadSqDist 11 (pts u) (pts v) = (1, 0)) :
    ∃ fc : FractionalColoring G, fc.totalWeight = 7 / 2 :=
  q_sqrt11_udg_chi_f_le_seven_halves (fun v => toQuadExtPair 11 (pts v))
    ⟨(toQuadExtPair_injective 11).comp hinj,
     fun {_ _} h => (quadSqDist_eq_one_iff 11 _ _).mp (hedge h)⟩

/-- `UD(ℚ(√11)²)` is unconditionally triangle-free (odd girth at least `5`). -/
theorem no_unit_triangle_in_Q_sqrt11_spec (p q r : (ℚ × ℚ) × (ℚ × ℚ))
    (hpq : quadSqDist 11 p q = (1, 0)) (hpr : quadSqDist 11 p r = (1, 0)) :
    quadSqDist 11 q r ≠ (1, 0) :=
  fun hqr => no_unit_triangle_in_Q_sqrt11 (toQuadExtPair 11 p) (toQuadExtPair 11 q)
    (toQuadExtPair 11 r) ((quadSqDist_eq_one_iff 11 p q).mp hpq)
    ((quadSqDist_eq_one_iff 11 p r).mp hpr) ((quadSqDist_eq_one_iff 11 q r).mp hqr)

/-- Explicit denominator-10 induced unit 5-cycle `C₅` in `ℚ(√11)² ⊂ ℝ²` (odd girth equal to `5`). -/
theorem unit_C5_in_Q_sqrt11_and_real :
    (∃ pts : Fin 5 → (ℚ × ℚ) × (ℚ × ℚ),
      Function.Injective pts ∧
      ∀ ⦃u v : Fin 5⦄, u ≠ v →
        (Cycle5GraphSpec.Adj u v ↔ quadSqDist 11 (pts u) (pts v) = (1, 0))) ∧
    (∃ pts : Fin 5 → ℝ × ℝ,
      (∀ v : Fin 5, InQuadField 11 (pts v).1 ∧ InQuadField 11 (pts v).2) ∧
      IsInducedUnitDistanceEmbedding Cycle5GraphSpec pts) := by
  rw [Cycle5GraphSpec_eq]
  refine ⟨⟨fun v => ofQuadExtPair (ptsC5_Q11 v),
    (ofQuadExtPair_injective 11).comp unit_C5_in_Q_sqrt11.1,
    fun {u v} huv => (unit_C5_in_Q_sqrt11.2 huv).trans
      (quadSqDist_eq_one_iff 11 (ofQuadExtPair (ptsC5_Q11 u)) (ofQuadExtPair (ptsC5_Q11 v))).symm⟩, ?_⟩
  refine ⟨_, ?_, unit_C5_in_real⟩
  exact fun v =>
    ⟨quadExt_toReal_mem_InQuadField (D := 11) (by norm_num) (ptsC5_Q11 v).1,
     quadExt_toReal_mem_InQuadField (D := 11) (by norm_num) (ptsC5_Q11 v).2⟩

/-- Exact fractional chromatic number `χ_f(C₅) = 5 / 2` (a lower bound for the supremum over finite unit-distance subgraphs of `ℚ(√11)²`). -/
theorem cycle5_chi_f_exact_spec : HasFractionalChromaticNumber Cycle5GraphSpec (5 / 2) := by
  rw [Cycle5GraphSpec_eq]
  exact cycle5_chi_f_exact

/-- `UD(𝔽₃²)` (`9` vertices) is 4-regular, vertex-transitive, and has exact `χ_f(UD(𝔽₃²)) = 3`. -/
theorem ud3_chi_f_exact_spec :
    (∀ u : ZMod 3 × ZMod 3, ∃ S : Finset (ZMod 3 × ZMod 3),
      S.card = 4 ∧ ∀ v, v ∈ S ↔ (UDPrimeGraph 3).Adj u v) ∧
    (∀ u v : ZMod 3 × ZMod 3, ∃ φ : UDPrimeGraph 3 ≃g UDPrimeGraph 3, φ u = v) ∧
    HasFractionalChromaticNumber (UDPrimeGraph 3) 3 := by
  rw [UDPrimeGraph_3_eq]
  exact ⟨fun u => ⟨UD3.neighborFinset u, ud3_regular u, fun v => by rw [SimpleGraph.mem_neighborFinset]⟩,
    ud3_vertex_transitive, ud3_chi_f_exact⟩

/-- `UD(𝔽₁₁²)` (`121` vertices): 12-regular, vertex-transitive, pure-integer `SO₂(𝔽₁₁)` Cauchy–Schwarz
bound `α ≤ 34` (`χ_f ≥ 121 / 34 > 7 / 2`), and explicit 28-vertex independent set witness. -/
theorem ud11_alpha_le_34_and_witness_28 :
    (∀ u : ZMod 11 × ZMod 11, ∃ S : Finset (ZMod 11 × ZMod 11),
      S.card = 12 ∧ ∀ v, v ∈ S ↔ (UDPrimeGraph 11).Adj u v) ∧
    (∀ u v : ZMod 11 × ZMod 11, ∃ φ : UDPrimeGraph 11 ≃g UDPrimeGraph 11, φ u = v) ∧
    (∀ I : Finset (ZMod 11 × ZMod 11), IsIndepSet (UDPrimeGraph 11) I → I.card ≤ 34) ∧
    (∀ fc : FractionalColoring (UDPrimeGraph 11), (121 : ℚ) / 34 ≤ fc.totalWeight) ∧
    ((7 : ℚ) / 2 < 121 / 34) ∧
    (∃ I : Finset (ZMod 11 × ZMod 11), IsIndepSet (UDPrimeGraph 11) I ∧ I.card = 28) := by
  rw [UDPrimeGraph_11_eq]
  exact ⟨fun u => ⟨UD11.neighborFinset u, ud11_regular u, fun v => by rw [SimpleGraph.mem_neighborFinset]⟩,
    ud11_vertex_transitive, ud11_alpha_le_34, ud11_chi_f_ge_121_34,
    ud11_exceeds_seven_halves, ⟨ud11Witness28, ud11_witness_28_indep⟩⟩

/-- `UD(𝔽₁₉²)` (`361` vertices) is 20-regular and vertex-transitive. -/
theorem ud19_regular_and_vertex_transitive :
    (∀ u : ZMod 19 × ZMod 19, ∃ S : Finset (ZMod 19 × ZMod 19),
      S.card = 20 ∧ ∀ v, v ∈ S ↔ (UDPrimeGraph 19).Adj u v) ∧
    (∀ u v : ZMod 19 × ZMod 19, ∃ φ : UDPrimeGraph 19 ≃g UDPrimeGraph 19, φ u = v) := by
  rw [UDPrimeGraph_19_eq]
  exact ⟨fun u => ⟨UD19.neighborFinset u, ud19_regular u, fun v => by rw [SimpleGraph.mem_neighborFinset]⟩,
    ud19_vertex_transitive⟩

/-- Pure-integer `SO₂(𝔽₁₉)` Cauchy–Schwarz bound: `α(UD(𝔽₁₉²)) ≤ 99`. -/
theorem ud19_alpha_le_99_spec (I : Finset (ZMod 19 × ZMod 19)) (hI : IsIndepSet (UDPrimeGraph 19) I) :
    I.card ≤ 99 := by
  rw [UDPrimeGraph_19_eq] at hI
  exact ud19_alpha_le_99 I hI

/-- Every fractional coloring of `UD(𝔽₁₉²)` has total weight at least `361 / 99 > 7 / 2`. -/
theorem ud19_chi_f_ge_361_99_spec (fc : FractionalColoring (UDPrimeGraph 19)) :
    (361 : ℚ) / 99 ≤ fc.totalWeight ∧ (7 : ℚ) / 2 < 361 / 99 := by
  revert fc
  rw [UDPrimeGraph_19_eq]
  intro fc
  exact ⟨ud19_chi_f_ge_361_99 fc, ud19_exceeds_seven_halves⟩

/-- `UD(𝔽₂₃²)` (`529` vertices): 24-regular, vertex-transitive, pure-integer `SO₂(𝔽₂₃)` Cauchy–Schwarz
bound `α ≤ 131`, and `χ_f ≥ 529 / 131 > 4`. -/
theorem ud23_alpha_le_131_and_gt_four :
    (∀ u : ZMod 23 × ZMod 23, ∃ S : Finset (ZMod 23 × ZMod 23),
      S.card = 24 ∧ ∀ v, v ∈ S ↔ (UDPrimeGraph 23).Adj u v) ∧
    (∀ u v : ZMod 23 × ZMod 23, ∃ φ : UDPrimeGraph 23 ≃g UDPrimeGraph 23, φ u = v) ∧
    (∀ I : Finset (ZMod 23 × ZMod 23), IsIndepSet (UDPrimeGraph 23) I → I.card ≤ 131) ∧
    (∀ fc : FractionalColoring (UDPrimeGraph 23), (529 : ℚ) / 131 ≤ fc.totalWeight) ∧
    ((4 : ℚ) < 529 / 131) := by
  rw [UDPrimeGraph_23_eq]
  exact ⟨fun u => ⟨UD23.neighborFinset u, ud23_regular u, fun v => by rw [SimpleGraph.mem_neighborFinset]⟩,
    ud23_vertex_transitive, ud23_alpha_le_131, ud23_chi_f_ge_529_131, ud23_exceeds_four⟩

/-- `UD(𝔽₃₁²)` (`961` vertices): 32-regular, vertex-transitive, pure-integer `SO₂(𝔽₃₁)` Cauchy–Schwarz
bound `α ≤ 240`, and `χ_f ≥ 961 / 240 > 4`. -/
theorem ud31_alpha_le_240_and_gt_four :
    (∀ u : ZMod 31 × ZMod 31, ∃ S : Finset (ZMod 31 × ZMod 31),
      S.card = 32 ∧ ∀ v, v ∈ S ↔ (UDPrimeGraph 31).Adj u v) ∧
    (∀ u v : ZMod 31 × ZMod 31, ∃ φ : UDPrimeGraph 31 ≃g UDPrimeGraph 31, φ u = v) ∧
    (∀ I : Finset (ZMod 31 × ZMod 31), IsIndepSet (UDPrimeGraph 31) I → I.card ≤ 240) ∧
    (∀ fc : FractionalColoring (UDPrimeGraph 31), (961 : ℚ) / 240 ≤ fc.totalWeight) ∧
    ((4 : ℚ) < 961 / 240) := by
  rw [UDPrimeGraph_31_eq]
  exact ⟨fun u => ⟨UD31.neighborFinset u, ud31_regular u, fun v => by rw [SimpleGraph.mem_neighborFinset]⟩,
    ud31_vertex_transitive, ud31_alpha_le_240, ud31_chi_f_ge_961_240, ud31_exceeds_four⟩

/-- The 8-vertex, 16-edge obstruction `G₈*` has exact `χ_f(G₈*) = 4` and admits no planar UDG embedding in `ℝ²`. -/
theorem g8Star_chi_f_exact_and_non_udg :
    HasFractionalChromaticNumber G8StarSpec 4 ∧
    ¬ ∃ pts : Fin 8 → ℝ × ℝ, IsUnitDistanceEmbedding G8StarSpec pts := by
  rw [G8StarSpec_eq]
  exact ⟨g8Star_chi_f_exact, not_udg_G8Star⟩

/-- The 9-vertex, 18-edge obstruction `G₉*` has exact `χ_f(G₉*) = 11 / 3` and admits no planar UDG embedding in `ℝ²`. -/
theorem g9Star_chi_f_exact_and_non_udg :
    HasFractionalChromaticNumber G9StarSpec (11 / 3) ∧
    ¬ ∃ pts : Fin 9 → ℝ × ℝ, IsUnitDistanceEmbedding G9StarSpec pts := by
  rw [G9StarSpec_eq]
  exact ⟨g9Star_chi_f_exact, not_udg_G9Star⟩

/-- **Theorem 2.3 (Two-Circle Color-Class Size Obstruction):**
For any finite 4-colorable **induced** planar unit-distance graph `G ⊂ ℝ × ℝ`, any proper
4-coloring `c : G.Coloring (Fin 4)`, and any dual `FractionalClique G` `dq`, either
`dq.totalWeight < 4`, or `dq.totalWeight = 4` and every color class
`C_i = {v ∈ V | 0 < dq.y v ∧ c v = i}` of its positive-weight support satisfies `3 ≤ C_i.card`
(hence `12 ≤ |V(H)|`). -/
theorem two_circle_color_class_obstruction_spec {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {pts : V → ℝ × ℝ}
    (hUDG : IsInducedUnitDistanceEmbedding G pts)
    (c : G.Coloring (Fin 4))
    (dq : FractionalClique G) :
    dq.totalWeight < 4 ∨
      (dq.totalWeight = 4 ∧
        ∀ i : Fin 4, 3 ≤ (Finset.univ.filter fun v : V => 0 < dq.y v ∧ c v = i).card) := by
  have hle : dq.totalWeight ≤ 4 := by
    have hwd := fractional_weak_duality (FractionalColoring.ofColoring c) dq
    rw [FractionalColoring.ofColoring_totalWeight] at hwd
    simpa using hwd
  rcases lt_or_eq_of_le hle with hlt | heq
  · exact Or.inl hlt
  · exact Or.inr ⟨heq, two_circle_color_class_obstruction hUDG c dq heq⟩

/-- Classical planar UDG benchmarks `K₃` (`3`), Moser spindle `M₇` (`7/2`), and Golomb `G₁₀` (`10/3`, `α ≥ 4`)
with exact induced embeddings in `ℚ(√3, √11)² ⊂ ℝ²`. -/
theorem benchmarks_k3_moser_golomb :
    ((∃ pts : Fin 3 → ℝ × ℝ,
        (∀ v : Fin 3, InQuadField 3 (pts v).1 ∧ InQuadField 3 (pts v).2) ∧
        IsInducedUnitDistanceEmbedding K3GraphSpec pts) ∧
      HasFractionalChromaticNumber K3GraphSpec 3) ∧
    ((∃ pts : Fin 7 → ℝ × ℝ,
        (∀ v : Fin 7, InBiquadField (pts v).1 ∧ InBiquadField (pts v).2) ∧
        IsInducedUnitDistanceEmbedding MoserSpindleSpec pts) ∧
      HasFractionalChromaticNumber MoserSpindleSpec (7 / 2)) ∧
    ((∃ pts : Fin 10 → ℝ × ℝ,
        (∀ v : Fin 10, InBiquadField (pts v).1 ∧ InBiquadField (pts v).2) ∧
        IsInducedUnitDistanceEmbedding GolombG10Spec pts) ∧
      (∃ I : Finset (Fin 10), IsIndepSet GolombG10Spec I ∧ I.card = 4) ∧
      HasFractionalChromaticNumber GolombG10Spec (10 / 3)) := by
  rw [K3GraphSpec_eq, MoserSpindleSpec_eq, GolombG10Spec_eq]
  refine ⟨⟨⟨_, ?_, unit_K3_in_real⟩, k3_chi_f_exact⟩,
    ⟨⟨_, ?_, moser_in_real⟩, moser_chi_f_exact⟩,
    ⟨⟨_, ?_, golomb_in_real⟩, ⟨{2, 4, 6, 7}, golomb_indep_four, by decide⟩, golomb_chi_f_exact⟩⟩
  · exact fun v =>
      ⟨quadExt_toReal_mem_InQuadField (D := 3) (by norm_num) (ptsK3_Q3 v).1,
       quadExt_toReal_mem_InQuadField (D := 3) (by norm_num) (ptsK3_Q3 v).2⟩
  · exact fun v =>
      ⟨biquadK_toReal_mem_InBiquadField ((ptsM7_Z12 v).1.toBiquadK 12),
       biquadK_toReal_mem_InBiquadField ((ptsM7_Z12 v).2.toBiquadK 12)⟩
  · exact fun v =>
      ⟨biquadK_toReal_mem_InBiquadField ((ptsG10_Z12 v).1.toBiquadK 12),
       biquadK_toReal_mem_InBiquadField ((ptsG10_Z12 v).2.toBiquadK 12)⟩

/-- Compact 26-vertex, 68-edge induced planar UDG `G₂₆` in `K² ⊂ ℝ²` with exact `χ_f(G₂₆) = 39 / 11`. -/
theorem g26_induced_and_chi_f_exact :
    (∃ pts : Fin 26 → ℝ × ℝ,
      (∀ v : Fin 26, InBiquadField (pts v).1 ∧ InBiquadField (pts v).2) ∧
      IsInducedUnitDistanceEmbedding G26Spec pts) ∧
    HasFractionalChromaticNumber G26Spec (39 / 11) := by
  rw [G26Spec_eq]
  refine ⟨⟨_, ?_, g26_in_real⟩, g26_chi_f_exact⟩
  exact fun v =>
    ⟨biquadK_toReal_mem_InBiquadField ((ptsG26_Z12 v).1.toBiquadK 12),
     biquadK_toReal_mem_InBiquadField ((ptsG26_Z12 v).2.toBiquadK 12)⟩

/-- Compact 23-vertex, 60-edge induced planar UDG `G₂₃` in `K² ⊂ ℝ²` with exact `χ_f(G₂₃) = 25 / 7`
(narrowing the minimum planar UDG order `n*` with `χ_f > 7 / 2` to `n* ≤ 23`). -/
theorem g23_induced_and_chi_f_exact :
    (∃ pts : Fin 23 → ℝ × ℝ,
      (∀ v : Fin 23, InBiquadField (pts v).1 ∧ InBiquadField (pts v).2) ∧
      IsInducedUnitDistanceEmbedding G23Spec pts) ∧
    HasFractionalChromaticNumber G23Spec (25 / 7) := by
  rw [G23Spec_eq]
  refine ⟨⟨_, ?_, g23_in_real⟩, g23_chi_f_exact⟩
  exact fun v =>
    ⟨biquadK_toReal_mem_InBiquadField ((ptsG23_Z12 v).1.toBiquadK 12),
     biquadK_toReal_mem_InBiquadField ((ptsG23_Z12 v).2.toBiquadK 12)⟩

/-- Fisher–Ullman Layer 1 (`G_{comb, 114}`, 57 vertices, 114 edges): exact `χ_f = 7 / 2`. -/
theorem fu57_comb_chi_f_exact_spec : HasFractionalChromaticNumber G_FU57_combSpec (7 / 2) := by
  rw [G_FU57_combSpec_eq]
  exact fu57_comb_chi_f_exact

/-- Fisher–Ullman Layer 2 (`G_{par, 177}`, 57 vertices, 177 edges): exact `χ_f = 32 / 9`. -/
theorem fu57_par_chi_f_exact_spec : HasFractionalChromaticNumber G_FU57_parSpec (32 / 9) := by
  rw [G_FU57_parSpec_eq]
  exact fu57_par_chi_f_exact

/-- Exact 3-layer subgraph hierarchy `G_{comb, 114} ≤ G_{par, 177} ≤ G_{FU, 57}`. -/
theorem fu57_layer_subgraphs_spec : G_FU57_combSpec ≤ G_FU57_parSpec ∧ G_FU57_parSpec ≤ G_FU57Spec := by
  rw [G_FU57_combSpec_eq, G_FU57_parSpec_eq, G_FU57Spec_eq]
  exact fu57_layer_subgraphs

/-- Inward-hinge 57-vertex, 198-edge induced planar UDG `G_{FU, 57}` in `K² ⊂ ℝ²` with exact `χ_f = 311 / 86`. -/
theorem fu57_full_induced_and_chi_f_exact :
    (∃ pts : Fin 57 → ℝ × ℝ,
      (∀ v : Fin 57, InBiquadField (pts v).1 ∧ InBiquadField (pts v).2) ∧
      IsInducedUnitDistanceEmbedding G_FU57Spec pts) ∧
    HasFractionalChromaticNumber G_FU57Spec (311 / 86) := by
  rw [G_FU57Spec_eq]
  refine ⟨⟨_, ?_, fu57_in_real⟩, fu57_full_chi_f_exact⟩
  exact fun v =>
    ⟨biquadK_toReal_mem_InBiquadField ((ptsFU57_in_Z12 v).1.toBiquadK 12),
     biquadK_toReal_mem_InBiquadField ((ptsFU57_in_Z12 v).2.toBiquadK 12)⟩

/-- Outward-hinge 57-vertex, 198-edge induced planar UDG sibling `G_{FU, 57}^{out}` in `K² ⊂ ℝ²`
with exact `χ_f = 32 / 9` (chirality dichotomy vs inward `311 / 86`). -/
theorem fu57_out_induced_and_chi_f_exact :
    (∃ pts : Fin 57 → ℝ × ℝ,
      (∀ v : Fin 57, InBiquadField (pts v).1 ∧ InBiquadField (pts v).2) ∧
      IsInducedUnitDistanceEmbedding G_FU57_outSpec pts) ∧
    HasFractionalChromaticNumber G_FU57_outSpec (32 / 9) := by
  rw [G_FU57_outSpec_eq]
  refine ⟨⟨_, ?_, fu57_out_real⟩, fu57_out_chi_f_exact⟩
  exact fun v =>
    ⟨biquadK_toReal_mem_InBiquadField ((ptsFU57_out_Z12 v).1.toBiquadK 12),
     biquadK_toReal_mem_InBiquadField ((ptsFU57_out_Z12 v).2.toBiquadK 12)⟩

/-- Compact 69-vertex, 246-edge inward complex `G_{AS29,69}` induced in `K² ⊂ ℝ²` with exact `χ_f = 202 / 55`. -/
theorem g69_induced_and_chi_f_exact :
    (∃ pts : Fin 69 → ℝ × ℝ,
      (∀ v : Fin 69, InBiquadField (pts v).1 ∧ InBiquadField (pts v).2) ∧
      IsInducedUnitDistanceEmbedding G_AS29_69Spec pts) ∧
    HasFractionalChromaticNumber G_AS29_69Spec (202 / 55) := by
  rw [G_AS29_69Spec_eq]
  refine ⟨⟨_, ?_, g69_in_real⟩, g69_chi_f_exact⟩
  exact fun v =>
    ⟨biquadK_toReal_mem_InBiquadField ((ptsG69_Z12 v).1.toBiquadK 12),
     biquadK_toReal_mem_InBiquadField ((ptsG69_Z12 v).2.toBiquadK 12)⟩

/-- Exact strict rational ordering and 3-layer ablation gains for eight selected bounds from `7/2` to `15/4`, including the lower bound `361/99` for `UD(𝔽₁₉²)`. -/
theorem fractional_hierarchy_and_gains_extended :
    (7 : ℚ) / 2 < 39 / 11 ∧
    (39 : ℚ) / 11 < 32 / 9 ∧
    (32 : ℚ) / 9 < 25 / 7 ∧
    (25 : ℚ) / 7 < 311 / 86 ∧
    (311 : ℚ) / 86 < 361 / 99 ∧
    (361 : ℚ) / 99 < 202 / 55 ∧
    (202 : ℚ) / 55 < 15 / 4 ∧
    (311 : ℚ) / 86 - 32 / 9 = 47 / 774 ∧
    (311 : ℚ) / 86 - 7 / 2 = 5 / 43 := by
  norm_num

/-- Multi-spindle single-diamond collapse: `χ_f(M^(m)) = 7 / 2` for every `m ≥ 1`. -/
theorem multiSpindle_chi_f_exact_spec (m : ℕ) (hm : 1 ≤ m) :
    HasFractionalChromaticNumber (MultiSpindleSpec m) (7 / 2) := by
  rw [MultiSpindleSpec_eq]
  exact multiSpindle_chi_f_exact m hm

/-- Induced geometric realization `M^(2)₁₀` (10 vertices, 17 edges) in `K² ⊂ ℝ²` with exact `χ_f = 7 / 2`
and explicit graph isomorphism to `M^(2)`. -/
theorem geomM2_induced_and_chi_f_exact :
    (∃ pts : Fin 10 → ℝ × ℝ,
      (∀ v : Fin 10, InBiquadField (pts v).1 ∧ InBiquadField (pts v).2) ∧
      IsInducedUnitDistanceEmbedding GeomM2Spec pts) ∧
    Nonempty (GeomM2Spec ≃g MultiSpindleSpec 2) ∧
    HasFractionalChromaticNumber GeomM2Spec (7 / 2) := by
  rw [GeomM2Spec_eq, MultiSpindleSpec_eq 2]
  refine ⟨⟨_, ?_, geomM2_in_real⟩, ⟨geomM2IsoMultiSpindle2⟩, geomM2_chi_f_exact⟩
  exact fun v =>
    ⟨biquadK_toReal_mem_InBiquadField ((ptsM2_Z12 v).1.toBiquadK 12),
     biquadK_toReal_mem_InBiquadField ((ptsM2_Z12 v).2.toBiquadK 12)⟩

/-- Planar lattice combinatorial spindle collapse: for every finite `H ⊆ T = ℤ[1, ω₁]` and any finite family of
diamond cap attachments, `𝒮_comb(H)` admits a fractional coloring of total weight `7 / 2` via a `(7 : 2)`-coloring. -/
theorem scomb_triangular_lattice_le_seven_halves_spec {n k : ℕ}
    (core : Fin n → ℤ × ℤ) (caps : Fin k → Fin n × Fin n)
    (hcaps : ∀ j : Fin k, isTriDiamondStep (core (caps j).2 - core (caps j).1)) :
    ∃ fc : FractionalColoring (SCombSpec core caps), fc.totalWeight = 7 / 2 := by
  rw [SCombSpec_eq]
  exact scomb_triangular_lattice_le_seven_halves core caps hcaps

/-- Exact `χ_f(𝒮_comb(H)) = 7 / 2` whenever every cap joins a diamond-step pair and at least one
capped pair together with two core vertices in `H ⊆ T = ℤ[1, ω₁]` realizes all five unit edges of a
diamond. -/
theorem scomb_triangular_lattice_exact_of_diamond_spec {n k : ℕ}
    (core : Fin n → ℤ × ℤ) (caps : Fin k → Fin n × Fin n)
    (hcaps : ∀ j : Fin k, isTriDiamondStep (core (caps j).2 - core (caps j).1))
    (j₀ : Fin k) (b c : Fin n)
    (hab : isTriUnitStep (core (caps j₀).1 - core b))
    (hac : isTriUnitStep (core (caps j₀).1 - core c))
    (hbc : isTriUnitStep (core b - core c))
    (hbd : isTriUnitStep (core b - core (caps j₀).2))
    (hcd : isTriUnitStep (core c - core (caps j₀).2)) :
    HasFractionalChromaticNumber (SCombSpec core caps) (7 / 2) := by
  rw [SCombSpec_eq]
  exact scomb_triangular_lattice_exact_of_diamond core caps hcaps j₀ b c hab hac hbc hbd hcd

/-- Fully capped mod-3 periodic quotient torus `𝒮_comb(T / 3T)` (`90` vertices, `189` edges): exact `χ_f = 15 / 4`. -/
theorem scomb_torus_mod3_chi_f_exact_spec :
    HasFractionalChromaticNumber SCombTorusMod3Spec (15 / 4) := by
  rw [SCombTorusMod3Spec_eq]
  exact scomb_torus_mod3_chi_f_exact

end HadwigerNelson
