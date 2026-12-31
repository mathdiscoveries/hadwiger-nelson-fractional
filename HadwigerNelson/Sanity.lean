/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import HadwigerNelson.Basic
public import HadwigerNelson.FiniteFieldUD19
public import HadwigerNelson.AlgebraicUnitGraphs
public import HadwigerNelson.FractionalCertificates
public import HadwigerNelson.ExtremalBarriers
public import HadwigerNelson.FiniteFieldPrimes
public import HadwigerNelson.CompactExtensions
public import HadwigerNelson.SpindleTreeTorus
public import HadwigerNelson.PalomarDefs
public import HadwigerNelson.PalomarBridge
public import HadwigerNelson.BarrierClosures
public import HadwigerNelson.UD11Exact
public import HadwigerNelson.E1Census

public import Mathlib.Tactic.NormNum

set_option autoImplicit false

/-!
# Sanity Tests for All Compared Statements and Definitions

Kernel-checked sanity suite (every test is a named `theorem`, zero `example`, zero `sorry`,
zero `native_decide`, standard axioms only):

* **Hypothesis-satisfiability witnesses (`39` binder-bearing compared theorems):** one canonical
  `∃ b₁, …, ∃ bₙ, True` theorem each (`K4Free`/`K23Free`/`W5Free` unfolded). `receipt.json` requires
  and matches `36` (`nonvacuous_witnesses`), and lists the other `3` theorems as `inapplicable`.
* **Definition & planted-mutant tests (`75` public definitions/structures/abbrevs):**
  at least one affirmative theorem and one negative (`¬ …` or `≠`) mutant-rejection theorem
  exercising every definition, structure, and concrete graph specification in `Challenge.lean`.

Generated and checked by AI systems.
-/

@[expose] public section

namespace HadwigerNelson.Sanity

open HadwigerNelson
open Finset

/-! ## 1. Hypothesis-Satisfiability Witnesses (All 39 Binder-Bearing Compared Theorems) -/

theorem fractional_weak_duality_nonvacuous :
    ∃ (V : Type), ∃ (_ : Fintype V), ∃ (_ : DecidableEq V), ∃ (G : SimpleGraph V),
      ∃ (_ : FractionalColoring G), ∃ (_ : FractionalClique G), True :=
  ⟨Fin 1, inferInstance, inferInstance, ⊥,
    ⟨1, fun _ => {0}, fun _ => 1, fun _ => by norm_num,
      by intro _ _ _ _ _ h; exact h, fun v => by fin_cases v; simp⟩,
    ⟨fun _ => 0, fun _ => le_refl 0, fun _ _ => by simp⟩, trivial⟩

theorem hasFractionalChromaticNumber_of_primal_dual_nonvacuous :
    ∃ (V : Type), ∃ (_ : Fintype V), ∃ (_ : DecidableEq V), ∃ (G : SimpleGraph V),
      ∃ (q : ℚ), ∃ (fc : FractionalColoring G), ∃ (_ : fc.totalWeight = q),
      ∃ (dq : FractionalClique G), ∃ (_ : dq.totalWeight = q), True :=
  ⟨Fin 1, inferInstance, inferInstance, ⊥, 1,
    ⟨1, fun _ => {0}, fun _ => 1, fun _ => by norm_num,
      by intro _ _ _ _ _ h; exact h, fun v => by fin_cases v; simp⟩,
    by simp [FractionalColoring.totalWeight],
    ⟨fun _ => 1, fun _ => by norm_num, fun I _ => by
      have h : I.card ≤ 1 := (Finset.card_le_univ I).trans_eq (Fintype.card_fin 1)
      rw [Finset.sum_const, nsmul_eq_mul, mul_one]
      exact_mod_cast h⟩,
    by simp [FractionalClique.totalWeight], trivial⟩

theorem hasFractionalChromaticNumber_unique_nonvacuous :
    ∃ (V : Type), ∃ (_ : DecidableEq V), ∃ (G : SimpleGraph V), ∃ (q₁ : ℚ), ∃ (q₂ : ℚ),
      ∃ (_ : HasFractionalChromaticNumber G q₁),
      ∃ (_ : HasFractionalChromaticNumber G q₂), True :=
  ⟨Fin 3, inferInstance, K3GraphSpec, 3, 3,
    benchmarks_k3_moser_golomb.1.2, benchmarks_k3_moser_golomb.1.2, trivial⟩

theorem degree_two_deletion_invariance_nonvacuous :
    ∃ (V : Type), ∃ (_ : DecidableEq V), ∃ (_ : Fintype V), ∃ (G : SimpleGraph V),
      ∃ (_ : DecidableRel G.Adj), ∃ (v₀ : V), ∃ (_ : G.degree v₀ ≤ 2),
      ∃ (_ : FractionalColoring (G.induce {v : V | v ≠ v₀})), True :=
  ⟨Fin 1, inferInstance, inferInstance, (⊥ : SimpleGraph (Fin 1)), inferInstance, 0,
    by
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      exact (Finset.card_le_univ _).trans (by rw [Fintype.card_fin]; decide),
    ⟨0, Fin.elim0, Fin.elim0, fun i => i.elim0, fun i => i.elim0,
      fun ⟨v, hv⟩ => absurd (Subsingleton.elim v 0) hv⟩, trivial⟩

theorem exists_coset_shift_map_nonvacuous :
    ∃ (A : Type), ∃ (H : Type), ∃ (_ : AddCommGroup A), ∃ (_ : AddCommGroup H),
      ∃ (S : AddSubgroup A), ∃ (_ : S →+ H), True :=
  ⟨ℤ, ℤ, inferInstance, inferInstance, ⊥, 0, trivial⟩

theorem ud7_alpha_le_14_spec_nonvacuous :
    ∃ (I : Finset (ZMod 7 × ZMod 7)), ∃ (_ : IsIndepSet (UDPrimeGraph 7) I), True :=
  ⟨{(0, 0)}, by
    intro u hu v hv
    simp only [Finset.mem_singleton] at hu hv; subst hu; subst hv
    exact (UDPrimeGraph 7).loopless.irrefl _, trivial⟩

theorem q_sqrt_d_plane_hom_ud7_spec_nonvacuous :
    ∃ (d : ℤ), ∃ (t : ℤ), ∃ (_ : (7 : ℤ) ∣ t ^ 2 - d), ∃ (_ : ¬ (7 : ℤ) ∣ t), True :=
  ⟨11, 2, by decide, by decide, trivial⟩

theorem q_sqrt_d_udg_chi_f_le_seven_halves_spec_nonvacuous :
    ∃ (V : Type), ∃ (_ : Fintype V), ∃ (_ : DecidableEq V), ∃ (G : SimpleGraph V),
      ∃ (d : ℤ), ∃ (t : ℤ), ∃ (_ : (7 : ℤ) ∣ t ^ 2 - d), ∃ (_ : ¬ (7 : ℤ) ∣ t),
      ∃ (pts : V → (ℚ × ℚ) × (ℚ × ℚ)), ∃ (_ : Function.Injective pts),
      ∃ (_ : ∀ ⦃u v : V⦄, G.Adj u v → quadSqDist d (pts u) (pts v) = (1, 0)), True :=
  ⟨Fin 1, inferInstance, inferInstance, ⊥, 11, 2, by decide, by decide,
    fun _ => ((0, 0), (0, 0)), fun _ _ _ => Subsingleton.elim _ _,
    fun {_ _} h => False.elim h, trivial⟩

theorem q_sqrt11_udg_chi_f_le_seven_halves_spec_nonvacuous :
    ∃ (V : Type), ∃ (_ : Fintype V), ∃ (_ : DecidableEq V), ∃ (G : SimpleGraph V),
      ∃ (pts : V → (ℚ × ℚ) × (ℚ × ℚ)), ∃ (_ : Function.Injective pts),
      ∃ (_ : ∀ ⦃u v : V⦄, G.Adj u v → quadSqDist 11 (pts u) (pts v) = (1, 0)), True :=
  ⟨Fin 1, inferInstance, inferInstance, ⊥,
    fun _ => ((0, 0), (0, 0)), fun _ _ _ => Subsingleton.elim _ _,
    fun {_ _} h => False.elim h, trivial⟩

theorem no_unit_triangle_in_Q_sqrt11_spec_nonvacuous :
    ∃ (p : (ℚ × ℚ) × (ℚ × ℚ)), ∃ (q : (ℚ × ℚ) × (ℚ × ℚ)), ∃ (r : (ℚ × ℚ) × (ℚ × ℚ)),
      ∃ (_ : quadSqDist 11 p q = (1, 0)), ∃ (_ : quadSqDist 11 p r = (1, 0)), True :=
  ⟨((0, 0), (0, 0)), ((1, 0), (0, 0)), ((0, 0), (1, 0)),
    by simp only [quadSqDist, Prod.mk.injEq]; norm_num,
    by simp only [quadSqDist, Prod.mk.injEq]; norm_num, trivial⟩

theorem ud19_alpha_le_99_spec_nonvacuous :
    ∃ (I : Finset (ZMod 19 × ZMod 19)), ∃ (_ : IsIndepSet (UDPrimeGraph 19) I), True :=
  ⟨{(0, 0)}, by
    intro u hu v hv
    simp only [Finset.mem_singleton] at hu hv; subst hu; subst hv
    exact (UDPrimeGraph 19).loopless.irrefl _, trivial⟩

theorem ud19_chi_f_ge_361_99_spec_nonvacuous :
    ∃ (_ : FractionalColoring (UDPrimeGraph 19)), True := by
  let e := Fintype.equivFin (ZMod 19 × ZMod 19)
  let c : (UDPrimeGraph 19).Coloring (Fin (Fintype.card (ZMod 19 × ZMod 19))) :=
    SimpleGraph.Coloring.mk e fun {u v} h heq =>
      (UDPrimeGraph 19).ne_of_adj h (e.injective heq)
  exact ⟨FractionalColoring.ofColoring c, trivial⟩

theorem weil_hoffman_int_threshold_nonvacuous :
    ∃ (p : ℕ), ∃ (_ : 34 ≤ p), True :=
  ⟨37, by decide, trivial⟩

theorem weil_hoffman_exceeds_four_nonvacuous :
    ∃ (p : ℕ), ∃ (_ : 34 ≤ p), True :=
  ⟨37, by decide, trivial⟩

theorem udg_k4_free_nonvacuous :
    ∃ (V : Type), ∃ (G : SimpleGraph V), ∃ (pts : V → ℝ × ℝ),
      ∃ (_ : IsUnitDistanceEmbedding G pts),
      ∃ (_ : V), ∃ (_ : V), ∃ (_ : V), ∃ (_ : V), True :=
  ⟨Fin 4, ⊥, fun i => ((i.val : ℝ), 0),
    ⟨fun i j h => Fin.ext (by
      have h1 : (i.val : ℝ) = (j.val : ℝ) := congrArg Prod.fst h
      exact_mod_cast h1),
     fun {_ _} h => False.elim h⟩,
    0, 1, 2, 3, trivial⟩

theorem udg_k23_free_nonvacuous :
    ∃ (V : Type), ∃ (G : SimpleGraph V), ∃ (pts : V → ℝ × ℝ),
      ∃ (_ : IsUnitDistanceEmbedding G pts),
      ∃ (p : V), ∃ (q : V), ∃ (r₁ : V), ∃ (r₂ : V), ∃ (r₃ : V),
      ∃ (_ : p ≠ q), ∃ (_ : r₁ ≠ r₂), ∃ (_ : r₁ ≠ r₃), ∃ (_ : r₂ ≠ r₃), True :=
  ⟨Fin 5, ⊥, fun i => ((i.val : ℝ), 0),
    ⟨fun i j h => Fin.ext (by
      have h1 : (i.val : ℝ) = (j.val : ℝ) := congrArg Prod.fst h
      exact_mod_cast h1),
     fun {_ _} h => False.elim h⟩,
    0, 1, 2, 3, 4, by decide, by decide, by decide, by decide, trivial⟩

theorem udg_w5_free_nonvacuous :
    ∃ (V : Type), ∃ (G : SimpleGraph V), ∃ (pts : V → ℝ × ℝ),
      ∃ (_ : IsUnitDistanceEmbedding G pts),
      ∃ (_ : V), ∃ (rim : Fin 5 → V), ∃ (_ : Function.Injective rim), True :=
  ⟨Fin 5, ⊥, fun i => ((i.val : ℝ), 0),
    ⟨fun i j h => Fin.ext (by
      have h1 : (i.val : ℝ) = (j.val : ℝ) := congrArg Prod.fst h
      exact_mod_cast h1),
     fun {_ _} h => False.elim h⟩,
    0, id, Function.injective_id, trivial⟩

theorem unit_circle_bipartite_nonvacuous :
    ∃ (_ : ℝ × ℝ), True :=
  ⟨(0, 0), trivial⟩

theorem triLattice_three_colorable_nonvacuous :
    ∃ (_ : ℝ × ℝ), ∃ (e₁ : ℝ × ℝ), ∃ (e₂ : ℝ × ℝ),
      ∃ (_ : e₁.1 ^ 2 + e₁.2 ^ 2 = 1),
      ∃ (_ : e₂.1 ^ 2 + e₂.2 ^ 2 = 1),
      ∃ (_ : (e₁.1 - e₂.1) ^ 2 + (e₁.2 - e₂.2) ^ 2 = 1), True := by
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  refine ⟨(0, 0), (1, 0), (1 / 2, Real.sqrt 3 / 2), by dsimp; norm_num, ?_, ?_, trivial⟩
  · dsimp; linear_combination (1 / 4 : ℝ) * h3
  · dsimp; linear_combination (1 / 4 : ℝ) * h3

theorem planar_udg_chi_f_le_three_of_le_six_nonvacuous :
    ∃ (V : Type), ∃ (_ : Fintype V), ∃ (_ : DecidableEq V), ∃ (G : SimpleGraph V),
      ∃ (_ : DecidableRel G.Adj), ∃ (pts : V → ℝ × ℝ),
      ∃ (_ : IsUnitDistanceEmbedding G pts), ∃ (_ : Fintype.card V ≤ 6), True :=
  ⟨Fin 1, inferInstance, inferInstance, ⊥, inferInstance, fun _ => (0, 0),
    ⟨fun _ _ _ => Subsingleton.elim _ _, fun {_ _} h => False.elim h⟩,
    by rw [Fintype.card_fin]; decide, trivial⟩

theorem planar_udg_chi_f_le_seven_halves_of_seven_nonvacuous :
    ∃ (V : Type), ∃ (_ : Fintype V), ∃ (_ : DecidableEq V), ∃ (G : SimpleGraph V),
      ∃ (_ : DecidableRel G.Adj), ∃ (pts : V → ℝ × ℝ),
      ∃ (_ : IsUnitDistanceEmbedding G pts), ∃ (_ : Fintype.card V = 7), True :=
  ⟨Fin 7, inferInstance, inferInstance, ⊥, inferInstance, fun i => ((i.val : ℝ), 0),
    ⟨fun i j h => Fin.ext (by
      have h1 : (i.val : ℝ) = (j.val : ℝ) := congrArg Prod.fst h
      exact_mod_cast h1),
     fun {_ _} h => False.elim h⟩,
    Fintype.card_fin 7, trivial⟩

theorem two_circle_color_class_obstruction_spec_nonvacuous :
    ∃ (V : Type), ∃ (_ : Fintype V), ∃ (_ : DecidableEq V), ∃ (G : SimpleGraph V),
      ∃ (pts : V → ℝ × ℝ), ∃ (_ : IsInducedUnitDistanceEmbedding G pts),
      ∃ (_ : G.Coloring (Fin 4)), ∃ (_ : FractionalClique G), True :=
  ⟨Fin 1, inferInstance, inferInstance, ⊥, fun _ => (0, 0),
    ⟨fun _ _ _ => Subsingleton.elim _ _,
     fun {u v} hne => absurd (Subsingleton.elim u v) hne⟩,
    SimpleGraph.Coloring.mk (fun _ => 0) (fun {_ _} h => False.elim h),
    ⟨fun _ => 0, fun _ => le_refl 0, fun _ _ => by simp⟩, trivial⟩

theorem two_circle_n_le_11_strict_lt_four_nonvacuous :
    ∃ (V : Type), ∃ (_ : Fintype V), ∃ (_ : DecidableEq V), ∃ (G : SimpleGraph V),
      ∃ (pts : V → ℝ × ℝ), ∃ (_ : IsUnitDistanceEmbedding G pts),
      ∃ (_ : Fintype.card V ≤ 11),
      ∃ (_ : (SimpleGraph.fromRel (fun u v => u ≠ v ∧ sqDist (pts u) (pts v) = 1)).Coloring (Fin 4)),
      ∃ (_ : FractionalClique G), True :=
  ⟨Fin 1, inferInstance, inferInstance, ⊥, fun _ => (0, 0),
    ⟨fun _ _ _ => Subsingleton.elim _ _, fun {_ _} h => False.elim h⟩,
    by rw [Fintype.card_fin]; decide,
    SimpleGraph.Coloring.mk (fun _ => 0) (fun {u v} h => absurd (Subsingleton.elim u v) h.1),
    ⟨fun _ => 0, fun _ => le_refl 0, fun _ _ => by simp⟩, trivial⟩

theorem multiSpindle_chi_f_exact_spec_nonvacuous :
    ∃ (m : ℕ), ∃ (_ : 1 ≤ m), True :=
  ⟨1, le_refl 1, trivial⟩

theorem scomb_triangular_lattice_le_seven_halves_spec_nonvacuous :
    ∃ (n : ℕ), ∃ (k : ℕ), ∃ (core : Fin n → ℤ × ℤ), ∃ (caps : Fin k → Fin n × Fin n),
      ∃ (_ : ∀ j : Fin k, isTriDiamondStep (core (caps j).2 - core (caps j).1)), True :=
  ⟨2, 1, fun i => match i.val with | 0 => (0, 0) | _ => (1, 1), fun _ => (0, 1),
    fun _ => by simp only [isTriDiamondStep, Prod.fst_sub, Prod.snd_sub]; decide, trivial⟩

theorem scomb_triangular_lattice_exact_of_diamond_spec_nonvacuous :
    ∃ (n : ℕ), ∃ (k : ℕ), ∃ (core : Fin n → ℤ × ℤ), ∃ (caps : Fin k → Fin n × Fin n),
      ∃ (_ : ∀ j : Fin k, isTriDiamondStep (core (caps j).2 - core (caps j).1)),
      ∃ (j₀ : Fin k), ∃ (b : Fin n), ∃ (c : Fin n),
      ∃ (_ : isTriUnitStep (core (caps j₀).1 - core b)),
      ∃ (_ : isTriUnitStep (core (caps j₀).1 - core c)),
      ∃ (_ : isTriUnitStep (core b - core c)),
      ∃ (_ : isTriUnitStep (core b - core (caps j₀).2)),
      ∃ (_ : isTriUnitStep (core c - core (caps j₀).2)), True :=
  ⟨4, 1, fun i => match i.val with | 0 => (0, 0) | 1 => (1, 0) | 2 => (0, 1) | _ => (1, 1),
    fun _ => (0, 3),
    fun _ => by simp only [isTriDiamondStep, Prod.fst_sub, Prod.snd_sub]; decide,
    0, 1, 2,
    by simp only [isTriUnitStep, Prod.fst_sub, Prod.snd_sub]; decide,
    by simp only [isTriUnitStep, Prod.fst_sub, Prod.snd_sub]; decide,
    by simp only [isTriUnitStep, Prod.fst_sub, Prod.snd_sub]; decide,
    by simp only [isTriUnitStep, Prod.fst_sub, Prod.snd_sub]; decide,
    by simp only [isTriUnitStep, Prod.fst_sub, Prod.snd_sub]; decide, trivial⟩

theorem spindle_cap_extension_invariant_nonvacuous :
    ∃ (V : Type), ∃ (_ : Fintype V), ∃ (_ : DecidableEq V), ∃ (G : SimpleGraph V),
      ∃ (col : V → Finset (Fin 7)), ∃ (_ : HasSevenTwoColoring G col),
      ∃ (k : ℕ), ∃ (caps : Fin k → V × V),
      ∃ (_ : ∀ j : Fin k, (col (caps j).1 ∩ col (caps j).2).card = 1), True :=
  ⟨Fin 2, inferInstance, inferInstance, ⊥,
    fun v => if v = 0 then ({0, 1} : Finset (Fin 7)) else {0, 2},
    ⟨fun v => by fin_cases v <;> decide, fun {_ _} h => False.elim h⟩,
    1, fun _ => (0, 1), fun _ => by dsimp; decide, trivial⟩

theorem triLattice_base_sevenTwo_invariant_nonvacuous :
    ∃ (n : ℕ), ∃ (_ : Fin n → ℤ × ℤ), True :=
  ⟨1, fun _ => (0, 0), trivial⟩

theorem scomb_torus_div6_le_seven_halves_nonvacuous :
    ∃ (m : ℕ), ∃ (k : ℕ), ∃ (_ : 6 ∣ m),
      ∃ (caps : Fin k → (Fin m × Fin m) × (Fin m × Fin m)),
      ∃ (_ : ∀ j : Fin k, isTorusDiamondStep m (caps j).1 (caps j).2), True :=
  ⟨6, 1, dvd_refl 6, fun _ => ((0, 0), (1, 1)),
    fun _ => Or.inl ⟨by dsimp, by dsimp⟩, trivial⟩

theorem torus_odd_grid_avoids_unit_and_diamond_nonvacuous :
    ∃ (m : ℕ), ∃ (p : Fin m × Fin m), ∃ (q : Fin m × Fin m),
      ∃ (_ : p.1.val % 2 = 0), ∃ (_ : p.1.val + 1 < m),
      ∃ (_ : p.2.val % 2 = 0), ∃ (_ : p.2.val + 1 < m),
      ∃ (_ : q.1.val % 2 = 0), ∃ (_ : q.1.val + 1 < m),
      ∃ (_ : q.2.val % 2 = 0), ∃ (_ : q.2.val + 1 < m), True :=
  ⟨3, (0, 0), (0, 0), rfl, by decide, rfl, by decide, rfl, by decide, rfl, by decide, trivial⟩

theorem torus_odd_mult3_ub_bounds_nonvacuous :
    ∃ (m : ℕ), ∃ (_ : 9 ≤ m), True :=
  ⟨9, le_refl 9, trivial⟩

theorem clique_cutset_bfold_gluing_nonvacuous :
    ∃ (V : Type), ∃ (_ : Fintype V), ∃ (_ : DecidableEq V), ∃ (G : SimpleGraph V),
      ∃ (k : ℕ), ∃ (b : ℕ), ∃ (_ : 0 < b), ∃ (V₁ : Finset V), ∃ (V₂ : Finset V),
      ∃ (_ : ∀ v : V, v ∈ V₁ ∨ v ∈ V₂),
      ∃ (_ : ∀ u ∈ V₁, ∀ v ∈ V₂, G.Adj u v → u ∈ V₂ ∨ v ∈ V₁),
      ∃ (_ : ∀ u ∈ V₁ ∩ V₂, ∀ v ∈ V₁ ∩ V₂, u ≠ v → G.Adj u v),
      ∃ (col₁ : V → Finset (Fin k)), ∃ (_ : ∀ v ∈ V₁, (col₁ v).card = b),
      ∃ (_ : ∀ u ∈ V₁, ∀ v ∈ V₁, G.Adj u v → Disjoint (col₁ u) (col₁ v)),
      ∃ (col₂ : V → Finset (Fin k)), ∃ (_ : ∀ v ∈ V₂, (col₂ v).card = b),
      ∃ (_ : ∀ u ∈ V₂, ∀ v ∈ V₂, G.Adj u v → Disjoint (col₂ u) (col₂ v)), True :=
  ⟨Fin 1, inferInstance, inferInstance, ⊥, 1, 1, by decide,
    Finset.univ, Finset.univ,
    fun _ => Or.inl (Finset.mem_univ _),
    fun _ _ _ _ h => False.elim h,
    fun u _ v _ hne => absurd (Subsingleton.elim u v) hne,
    fun _ => ({0} : Finset (Fin 1)), fun _ _ => by dsimp; decide, fun _ _ _ _ h => False.elim h,
    fun _ => ({0} : Finset (Fin 1)), fun _ _ => by dsimp; decide, fun _ _ _ _ h => False.elim h, trivial⟩

theorem scomb_torus_odd_mult3_ub_nonvacuous :
    ∃ (m : ℕ), ∃ (k : ℕ), ∃ (_ : 3 ∣ m), ∃ (_ : m % 2 = 1),
      ∃ (caps : Fin k → (Fin m × Fin m) × (Fin m × Fin m)),
      ∃ (_ : ∀ j : Fin k, isTorusDiamondStep m (caps j).1 (caps j).2), True :=
  ⟨9, 1, ⟨3, rfl⟩, rfl, fun _ => ((0, 0), (1, 1)), fun _ => Or.inl ⟨rfl, rfl⟩, trivial⟩

theorem scomb_torus_ge_seven_halves_of_cap_nonvacuous :
    ∃ (m : ℕ), ∃ (k : ℕ), ∃ (_ : 3 ≤ m),
      ∃ (caps : Fin k → (Fin m × Fin m) × (Fin m × Fin m)),
      ∃ (j₀ : Fin k), ∃ (_ : isTorusDiamondStep m (caps j₀).1 (caps j₀).2),
      ∃ (_ : FractionalColoring (SCombTorusGraph m k caps)), True := by
  obtain ⟨fc, _⟩ := scomb_torus_div6_le_seven_halves (m := 6) (k := 1) (dvd_refl 6)
    (fun _ => ((0, 0), (1, 1))) (fun _ => Or.inl ⟨rfl, rfl⟩)
  exact ⟨6, 1, by decide, fun _ => ((0, 0), (1, 1)), 0, Or.inl ⟨rfl, rfl⟩, fc, trivial⟩

theorem mod49_quot_blowup_classification_nonvacuous :
    ∃ (d : Option (ZMod 7)),
      ∃ (_ : d = some 2 ∨ d = some 3 ∨ d = some 4 ∨ d = some 5), True :=
  ⟨some 2, Or.inl rfl, trivial⟩

theorem mod49_quot_exceptional_iso_q10_nonvacuous :
    ∃ (d : Option (ZMod 7)),
      ∃ (_ : d = none ∨ d = some 0 ∨ d = some 1 ∨ d = some 6), True :=
  ⟨none, Or.inl rfl, trivial⟩

theorem torus_mod5_alpha_and_scomb_chi_f_exact_nonvacuous :
    ∃ (k : ℕ), ∃ (caps : Fin k → (Fin 5 × Fin 5) × (Fin 5 × Fin 5)),
      ∃ (_ : ∀ j : Fin k, isTorusDiamondStep 5 (caps j).1 (caps j).2), True :=
  ⟨1, fun _ => ((0, 0), (1, 1)), fun _ => Or.inl ⟨rfl, rfl⟩, trivial⟩

theorem mod49_quot_all_alpha_98_and_chi_f_exact_nonvacuous :
    ∃ (_ : Option (ZMod 7)), True :=
  ⟨none, trivial⟩

theorem planar_udg_chi_f_le_seven_halves_of_le_nine_nonvacuous :
    ∃ (V : Type), ∃ (_ : Fintype V), ∃ (_ : DecidableEq V), ∃ (G : SimpleGraph V),
      ∃ (_ : DecidableRel G.Adj), ∃ (pts : V → ℝ × ℝ),
      ∃ (_ : IsUnitDistanceEmbedding G pts), ∃ (_ : Fintype.card V ≤ 9), True :=
  ⟨Fin 1, inferInstance, inferInstance, ⊥, inferInstance, fun _ => (0, 0),
    ⟨fun _ _ _ => Subsingleton.elim _ _, fun {_ _} h => False.elim h⟩,
    by rw [Fintype.card_fin]; decide, trivial⟩

/-! ## 2. Affirmative and Negative (Planted-Mutant) Definition Tests (Core & Structural) -/

theorem isIndepSet_singleton_aff : IsIndepSet K3GraphSpec {0} := by
  intro u hu v hv
  simp only [Finset.mem_singleton] at hu hv; subst hu; subst hv
  exact K3GraphSpec.loopless.irrefl _

theorem isIndepSet_edge_neg : ¬ IsIndepSet K3GraphSpec {0, 1} :=
  fun h => h (show (0 : Fin 3) ∈ ({0, 1} : Finset (Fin 3)) by simp)
    (show (1 : Fin 3) ∈ ({0, 1} : Finset (Fin 3)) by simp) ⟨by decide, Or.inl (by decide)⟩

theorem fractionalColoring_totalWeight_aff :
    ∃ fc : FractionalColoring (⊥ : SimpleGraph (Fin 1)), fc.totalWeight = 1 :=
  ⟨⟨1, fun _ => {0}, fun _ => 1, fun _ => by norm_num,
    by intro _ _ _ _ _ h; exact h, fun v => by fin_cases v; simp⟩,
   by simp [FractionalColoring.totalWeight]⟩

theorem fractionalColoring_totalWeight_neg :
    ¬ ∃ fc : FractionalColoring K3GraphSpec, fc.totalWeight = 2 := by
  rintro ⟨fc, hfc⟩
  have hlb := benchmarks_k3_moser_golomb.1.2.2 fc
  linarith

theorem fractionalClique_totalWeight_aff :
    ∃ dq : FractionalClique (⊥ : SimpleGraph (Fin 1)), dq.totalWeight = 1 :=
  ⟨⟨fun _ => 1, fun _ => by norm_num, fun I _ => by
    have h : I.card ≤ 1 := (Finset.card_le_univ I).trans_eq (Fintype.card_fin 1)
    rw [Finset.sum_const, nsmul_eq_mul, mul_one]
    exact_mod_cast h⟩,
   by simp [FractionalClique.totalWeight]⟩

theorem fractionalClique_totalWeight_neg :
    ¬ ∃ dq : FractionalClique (⊥ : SimpleGraph (Fin 1)), dq.totalWeight = 2 := by
  rintro ⟨dq, hdq⟩
  have hle : dq.totalWeight ≤ 1 := dq.indep_le Finset.univ (by intro _ _ _ _ h; exact h)
  linarith

theorem hasFractionalChromaticNumber_aff : HasFractionalChromaticNumber K3GraphSpec 3 :=
  benchmarks_k3_moser_golomb.1.2

theorem hasFractionalChromaticNumber_neg : ¬ HasFractionalChromaticNumber K3GraphSpec 2 := by
  intro h
  have heq := hasFractionalChromaticNumber_unique benchmarks_k3_moser_golomb.1.2 h
  norm_num at heq

theorem sqDist_aff : sqDist ((0 : ℚ), (0 : ℚ)) (1, 0) = 1 := by dsimp [sqDist]; norm_num

theorem sqDist_neg : sqDist ((0 : ℚ), (0 : ℚ)) (1, 1) ≠ 1 := by dsimp [sqDist]; norm_num

theorem isUnitDistanceEmbedding_aff :
    IsUnitDistanceEmbedding (⊥ : SimpleGraph (Fin 1)) (fun _ => ((0 : ℝ), (0 : ℝ))) :=
  ⟨fun _ _ _ => Subsingleton.elim _ _, fun {_ _} h => False.elim h⟩

theorem isUnitDistanceEmbedding_neg :
    ¬ IsUnitDistanceEmbedding K3GraphSpec (fun _ => ((0 : ℝ), (0 : ℝ))) := by
  intro h
  have h01 : (0 : Fin 3) = 1 := h.1 rfl
  exact absurd h01 (by decide)

theorem isInducedUnitDistanceEmbedding_aff :
    IsInducedUnitDistanceEmbedding (⊥ : SimpleGraph (Fin 1)) (fun _ => ((0 : ℝ), (0 : ℝ))) :=
  ⟨fun _ _ _ => Subsingleton.elim _ _, fun {u v} hne => absurd (Subsingleton.elim u v) hne⟩

theorem isInducedUnitDistanceEmbedding_neg :
    ¬ IsInducedUnitDistanceEmbedding (⊥ : SimpleGraph (Fin 2)) (fun i => ((i.val : ℝ), 0)) := by
  intro h
  have hadj := (h.2 (show (0 : Fin 2) ≠ 1 by decide)).mpr (by
    change (((0 : ℕ) : ℝ) - ((1 : ℕ) : ℝ)) ^ 2 + (0 - 0) ^ 2 = 1; norm_num)
  exact hadj

theorem edgeListAdjBool_aff : edgeListAdjBool [(0, 1)] 0 1 = true := by decide

theorem edgeListAdjBool_neg : edgeListAdjBool [(0, 1)] 0 2 ≠ true := by decide

theorem adjListBool_aff : adjListBool (fun u => if u = 0 then [1] else []) 0 1 = true := by decide

theorem adjListBool_neg : adjListBool (fun u => if u = 0 then [1] else []) 0 2 ≠ true := by decide

theorem k4Free_aff : K4Free (⊥ : SimpleGraph (Fin 4)) := fun _ _ _ _ h => h.1

theorem k4Free_neg : ¬ K4Free (⊤ : SimpleGraph (Fin 4)) :=
  fun h => h 0 1 2 3 ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩

theorem k23Free_aff : K23Free (⊥ : SimpleGraph (Fin 5)) :=
  fun _ _ _ _ _ _ _ _ _ h => h.1

theorem k23Free_neg : ¬ K23Free (⊤ : SimpleGraph (Fin 5)) :=
  fun h => h 0 1 2 3 4 (by decide) (by decide) (by decide) (by decide)
    ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩

theorem w5Free_aff : W5Free (⊥ : SimpleGraph (Fin 6)) := fun _ _ _ h => h.1 0

theorem w5Free_neg : ¬ W5Free (⊤ : SimpleGraph (Fin 6)) := by
  intro h
  refine h 0 (fun i => ⟨i.val + 1, by omega⟩) (fun i j hij => Fin.ext (by
    have := congrArg Fin.val hij; dsimp at this; omega)) ⟨by decide, by decide⟩

theorem multiSpindleVert_aff : Fintype.card (MultiSpindleVert 2) = 10 := by
  simp only [MultiSpindleVert, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]

theorem multiSpindleVert_neg : Fintype.card (MultiSpindleVert 2) ≠ 9 := by
  simp only [MultiSpindleVert, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]; decide

theorem multiSpindleAdj_aff : multiSpindleAdj 1 (.inl 0) (.inl 1) :=
  ⟨by decide, by decide⟩

theorem multiSpindleAdj_neg : ¬ multiSpindleAdj 1 (.inl 0) (.inl 3) :=
  fun h => h.2 (Or.inl ⟨rfl, rfl⟩)

theorem isTriUnitStep_aff : isTriUnitStep (1, 0) := by simp only [isTriUnitStep]; decide

theorem isTriUnitStep_neg : ¬ isTriUnitStep (1, 1) := by simp only [isTriUnitStep]; decide

theorem isTriDiamondStep_aff : isTriDiamondStep (1, 1) := by simp only [isTriDiamondStep]; decide

theorem isTriDiamondStep_neg : ¬ isTriDiamondStep (1, 0) := by simp only [isTriDiamondStep]; decide

theorem scombVert_aff : Fintype.card (SCombVert 4 2) = 10 := by
  simp only [SCombVert, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]

theorem scombVert_neg : Fintype.card (SCombVert 4 2) ≠ 11 := by
  simp only [SCombVert, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]; decide

theorem scombAdj_aff :
    scombAdj (fun i : Fin 2 => if i = 0 then (0, 0) else (1, 0))
      (Fin.elim0 : Fin 0 → Fin 2 × Fin 2) (.inl 0) (.inl 1) := by
  simp only [scombAdj, isTriUnitStep, Prod.fst_sub, Prod.snd_sub]; decide

theorem scombAdj_neg :
    ¬ scombAdj (fun i : Fin 2 => if i = 0 then (0, 0) else (1, 1))
      (Fin.elim0 : Fin 0 → Fin 2 × Fin 2) (.inl 0) (.inl 1) := by
  simp only [scombAdj, isTriUnitStep, Prod.fst_sub, Prod.snd_sub]; decide

theorem spindleExtendAdj_aff :
    spindleExtendAdj (⊥ : SimpleGraph (Fin 2)) (fun _ : Fin 1 => ((0 : Fin 2), (1 : Fin 2)))
      (.inl 0) (.inr (0, 0)) :=
  Or.inl ⟨rfl, Or.inl rfl⟩

theorem spindleExtendAdj_neg :
    ¬ spindleExtendAdj (⊥ : SimpleGraph (Fin 2)) (fun _ : Fin 1 => ((0 : Fin 2), (1 : Fin 2)))
      (.inl 0) (.inl 1) :=
  id

theorem spindleExtend_aff :
    (SpindleExtend (⊥ : SimpleGraph (Fin 2)) (fun _ : Fin 1 => ((0 : Fin 2), (1 : Fin 2)))).Adj
      (.inl 0) (.inr (0, 0)) :=
  ⟨by decide, Or.inl (Or.inl ⟨rfl, Or.inl rfl⟩)⟩

theorem spindleExtend_neg :
    ¬ (SpindleExtend (⊥ : SimpleGraph (Fin 2)) (fun _ : Fin 1 => ((0 : Fin 2), (1 : Fin 2)))).Adj
      (.inl 0) (.inl 1) := by
  intro h; rcases h.2 with h1 | h1 <;> exact h1

theorem hasSevenTwoColoring_aff :
    HasSevenTwoColoring (⊥ : SimpleGraph (Fin 1)) (fun _ => {0, 1}) :=
  ⟨fun _ => by dsimp; decide, fun {_ _} h => False.elim h⟩

theorem hasSevenTwoColoring_neg :
    ¬ HasSevenTwoColoring (⊥ : SimpleGraph (Fin 1)) (fun _ => {0}) := by
  intro h; have hc := h.1 0; revert hc; decide

theorem triLatticeCoreGraph_aff :
    (TriLatticeCoreGraph (fun i : Fin 2 => if i = 0 then (0, 0) else (1, 0))).Adj 0 1 :=
  ⟨by decide, Or.inl (by simp only [isTriUnitStep, Prod.fst_sub, Prod.snd_sub]; decide)⟩

theorem triLatticeCoreGraph_neg :
    ¬ (TriLatticeCoreGraph (fun i : Fin 2 => if i = 0 then (0, 0) else (1, 1))).Adj 0 1 := by
  intro h; rcases h.2 with h1 | h1 <;> (simp only [isTriUnitStep, Prod.fst_sub, Prod.snd_sub] at h1; revert h1; decide)

theorem isTorusUnitStep_aff : isTorusUnitStep 6 (0, 0) (1, 0) :=
  Or.inl ⟨by decide, rfl⟩

theorem isTorusUnitStep_neg : ¬ isTorusUnitStep 6 (0, 0) (1, 1) := by
  rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩) <;>
    revert h1 h2 <;> decide

theorem isTorusDiamondStep_aff : isTorusDiamondStep 6 (0, 0) (1, 1) :=
  Or.inl ⟨by decide, by decide⟩

theorem isTorusDiamondStep_neg : ¬ isTorusDiamondStep 6 (0, 0) (1, 0) := by
  rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩) <;>
    revert h1 h2 <;> decide

theorem scombTorusGraph_aff :
    (SCombTorusGraph 6 0 Fin.elim0).Adj (.inl (0, 0)) (.inl (1, 0)) :=
  ⟨by decide, Or.inl ⟨by decide, Or.inl (Or.inl ⟨by decide, rfl⟩)⟩⟩

theorem scombTorusGraph_neg :
    ¬ (SCombTorusGraph 6 0 Fin.elim0).Adj (.inl (0, 0)) (.inl (1, 1)) := by
  intro h
  rcases h.2 with h1 | h1
  · rcases h1.2 with hs | hs
    · exact isTorusUnitStep_neg hs
    · rcases hs with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ <;>
        revert a b <;> decide
  · rcases h1.2 with hs | hs
    · rcases hs with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ <;>
        revert a b <;> decide
    · exact isTorusUnitStep_neg hs

theorem zmodSqNorm_aff : zmodSqNorm 7 (1, 0) = 1 := by decide

theorem zmodSqNorm_neg : zmodSqNorm 7 (1, 1) ≠ 1 := by decide

theorem udPrimeGraph_aff : (UDPrimeGraph 7).Adj (0, 0) (1, 0) :=
  ⟨by decide, Or.inl (by simp only [zmodSqNorm, Prod.fst_sub, Prod.snd_sub]; decide)⟩

theorem udPrimeGraph_neg : ¬ (UDPrimeGraph 7).Adj (0, 0) (1, 1) := by
  intro h; rcases h.2 with h1 | h1 <;> (simp only [zmodSqNorm, Prod.fst_sub, Prod.snd_sub] at h1; revert h1; decide)

theorem quadSqDist_aff : quadSqDist 11 ((0, 0), (0, 0)) ((1, 0), (0, 0)) = (1, 0) := by
  simp only [quadSqDist, Prod.mk.injEq]; norm_num

theorem quadSqDist_neg : quadSqDist 11 ((0, 0), (0, 0)) ((0, 1), (0, 0)) ≠ (1, 0) := by
  intro h; simp only [quadSqDist, Prod.mk.injEq] at h; norm_num at h

theorem biquadSq_aff : biquadSq (0, 1, 0, 0) = (3, 0, 0, 0) := by
  simp only [biquadSq, Prod.mk.injEq]; norm_num

theorem biquadSq_neg : biquadSq (0, 1, 0, 0) ≠ (1, 0, 0, 0) := by
  intro h; simp only [biquadSq, Prod.mk.injEq] at h; norm_num at h

theorem biquadSub_aff : biquadSub (3, 1, 0, 0) (1, 1, 0, 0) = (2, 0, 0, 0) := by
  simp only [biquadSub, Prod.mk.injEq]; norm_num

theorem biquadSub_neg : biquadSub (3, 1, 0, 0) (1, 1, 0, 0) ≠ (0, 0, 0, 0) := by
  intro h; simp only [biquadSub, Prod.mk.injEq] at h; norm_num at h

theorem biquadAdd_aff : biquadAdd (1, 0, 0, 0) (2, 0, 0, 0) = (3, 0, 0, 0) := by
  simp only [biquadAdd, Prod.mk.injEq]; norm_num

theorem biquadAdd_neg : biquadAdd (1, 0, 0, 0) (2, 0, 0, 0) ≠ (0, 0, 0, 0) := by
  intro h; simp only [biquadAdd, Prod.mk.injEq] at h; norm_num at h

theorem biquadSqDist_aff :
    biquadSqDist ((0, 0, 0, 0), (0, 0, 0, 0)) ((1, 0, 0, 0), (0, 0, 0, 0)) = (1, 0, 0, 0) := by
  simp only [biquadSqDist, biquadAdd, biquadSq, biquadSub, Prod.mk.injEq]; norm_num

theorem biquadSqDist_neg :
    biquadSqDist ((0, 0, 0, 0), (0, 0, 0, 0)) ((0, 1, 0, 0), (0, 0, 0, 0)) ≠ (1, 0, 0, 0) := by
  intro h; simp only [biquadSqDist, biquadAdd, biquadSq, biquadSub, Prod.mk.injEq] at h; norm_num at h

theorem inQuadField_aff : InQuadField 11 (1 : ℝ) := ⟨1, 0, by norm_num⟩

theorem inQuadField_neg : ¬ InQuadField 11 (Real.sqrt 2) := by
  have hodd : ∀ (k : ℕ), k % 2 = 1 → ∀ q : ℚ, (k : ℚ) * q ^ 2 ≠ 2 := by
    intro k hk q hq
    have hnat : ∀ b a : ℕ, b ≠ 0 → a ^ 2 ≠ (2 * k) * b ^ 2 := by
      intro b
      induction b using Nat.strong_induction_on with
      | h b ih =>
        intro a hb heq
        have hp2 : Nat.Prime 2 := Nat.prime_two
        have h2a2 : 2 ∣ a ^ 2 := ⟨k * b ^ 2, by rw [heq, mul_assoc]⟩
        obtain ⟨m, rfl⟩ := hp2.dvd_of_dvd_pow h2a2
        have h2 : 2 * m ^ 2 = k * b ^ 2 := by
          have h4 : 2 * (2 * m ^ 2) = 2 * (k * b ^ 2) := by
            calc 2 * (2 * m ^ 2) = (2 * m) ^ 2 := by ring
              _ = 2 * k * b ^ 2 := heq
              _ = 2 * (k * b ^ 2) := by ring
          exact Nat.eq_of_mul_eq_mul_left (by decide) h4
        have h2kb2 : 2 ∣ k * b ^ 2 := ⟨m ^ 2, h2.symm⟩
        have h2b : 2 ∣ b := by
          rcases hp2.dvd_mul.mp h2kb2 with h2k | hb2
          · obtain ⟨r, rfl⟩ := h2k; omega
          · exact hp2.dvd_of_dvd_pow hb2
        obtain ⟨n, rfl⟩ := h2b
        have hn0 : n ≠ 0 := fun hn => hb (by simp [hn])
        have hnext : m ^ 2 = 2 * k * n ^ 2 := by
          have h4 : 2 * m ^ 2 = 2 * (2 * k * n ^ 2) := by rw [h2]; ring
          exact Nat.eq_of_mul_eq_mul_left (by decide) h4
        exact ih n (by omega) m hn0 hnext
    have hsq : ((k : ℚ) * q) ^ 2 = ((2 * k : ℕ) : ℚ) := by
      push_cast
      calc ((k : ℚ) * q) ^ 2 = (k : ℚ) * ((k : ℚ) * q ^ 2) := by ring
        _ = (k : ℚ) * 2 := by rw [hq]
        _ = 2 * (k : ℚ) := by ring
    exact rat_sq_ne_of_nat (2 * k) hnat ((k : ℚ) * q) hsq
  rintro ⟨a, b, hx⟩
  let x : QuadExt 11 := ⟨a, b⟩
  have hto : QuadExt.toReal (D := 11) (by norm_num) x = Real.sqrt 2 := hx.symm
  have hsq : QuadExt.toReal (D := 11) (by norm_num) (x * x) =
      QuadExt.toReal (D := 11) (by norm_num) (⟨2, 0⟩ : QuadExt 11) := by
    rw [map_mul, hto]
    simp only [QuadExt.toReal, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
      Rat.cast_ofNat, Rat.cast_zero, zero_mul, add_zero]
    rw [← sq, Real.sq_sqrt (by norm_num)]
  have heq := QuadExt.toReal_injective (D := 11) (by norm_num)
    (fun q => by simpa using rat_sq_ne_11 q) hsq
  have ha : a ^ 2 + 11 * b ^ 2 = 2 := by
    have := congrArg QuadExt.a heq
    simp only [QuadExt.mul_a, x] at this; push_cast at this; linear_combination this
  have hb : a * b = 0 := by
    have := congrArg QuadExt.b heq
    simp only [QuadExt.mul_b, x] at this; linear_combination this / 2
  rcases mul_eq_zero.mp hb with ha0 | hb0
  · exact hodd 11 (by decide) b (by subst ha0; push_cast; linear_combination ha)
  · exact hodd 1 (by decide) a (by subst hb0; push_cast; linear_combination ha)

theorem inBiquadField_aff : InBiquadField (1 : ℝ) := ⟨1, 0, 0, 0, by norm_num⟩

theorem inBiquadField_neg : ¬ InBiquadField (Real.sqrt 2) := by
  have hodd : ∀ (k : ℕ), k % 2 = 1 → ∀ q : ℚ, (k : ℚ) * q ^ 2 ≠ 2 := by
    intro k hk q hq
    have hnat : ∀ b a : ℕ, b ≠ 0 → a ^ 2 ≠ (2 * k) * b ^ 2 := by
      intro b
      induction b using Nat.strong_induction_on with
      | h b ih =>
        intro a hb heq
        have hp2 : Nat.Prime 2 := Nat.prime_two
        have h2a2 : 2 ∣ a ^ 2 := ⟨k * b ^ 2, by rw [heq, mul_assoc]⟩
        obtain ⟨m, rfl⟩ := hp2.dvd_of_dvd_pow h2a2
        have h2 : 2 * m ^ 2 = k * b ^ 2 := by
          have h4 : 2 * (2 * m ^ 2) = 2 * (k * b ^ 2) := by
            calc 2 * (2 * m ^ 2) = (2 * m) ^ 2 := by ring
              _ = 2 * k * b ^ 2 := heq
              _ = 2 * (k * b ^ 2) := by ring
          exact Nat.eq_of_mul_eq_mul_left (by decide) h4
        have h2kb2 : 2 ∣ k * b ^ 2 := ⟨m ^ 2, h2.symm⟩
        have h2b : 2 ∣ b := by
          rcases hp2.dvd_mul.mp h2kb2 with h2k | hb2
          · obtain ⟨r, rfl⟩ := h2k; omega
          · exact hp2.dvd_of_dvd_pow hb2
        obtain ⟨n, rfl⟩ := h2b
        have hn0 : n ≠ 0 := fun hn => hb (by simp [hn])
        have hnext : m ^ 2 = 2 * k * n ^ 2 := by
          have h4 : 2 * m ^ 2 = 2 * (2 * k * n ^ 2) := by rw [h2]; ring
          exact Nat.eq_of_mul_eq_mul_left (by decide) h4
        exact ih n (by omega) m hn0 hnext
    have hsq : ((k : ℚ) * q) ^ 2 = ((2 * k : ℕ) : ℚ) := by
      push_cast
      calc ((k : ℚ) * q) ^ 2 = (k : ℚ) * ((k : ℚ) * q ^ 2) := by ring
        _ = (k : ℚ) * 2 := by rw [hq]
        _ = 2 * (k : ℚ) := by ring
    exact rat_sq_ne_of_nat (2 * k) hnat ((k : ℚ) * q) hsq
  rintro ⟨a, b, c, d, hx⟩
  let x : BiquadK := ⟨a, b, c, d⟩
  have hto : BiquadK.toReal x = Real.sqrt 2 := hx.symm
  have hsq : BiquadK.toReal (x * x) = BiquadK.toReal (⟨2, 0, 0, 0⟩ : BiquadK) := by
    rw [map_mul, hto]
    simp only [BiquadK.toReal, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
      Rat.cast_ofNat, Rat.cast_zero, zero_mul, add_zero]
    rw [← sq, Real.sq_sqrt (by norm_num)]
  have heq := BiquadK.toReal_injective hsq
  have h1 : a ^ 2 + 3 * b ^ 2 + 11 * c ^ 2 + 33 * d ^ 2 = 2 := by
    have := congrArg BiquadK.a heq; simp only [BiquadK.mul_a, x] at this; linear_combination this
  have h2 : a * b + 11 * (c * d) = 0 := by
    have := congrArg BiquadK.b heq; simp only [BiquadK.mul_b, x] at this; linear_combination this / 2
  have h3 : a * c + 3 * (b * d) = 0 := by
    have := congrArg BiquadK.c heq; simp only [BiquadK.mul_c, x] at this; linear_combination this / 2
  have h4 : a * d + b * c = 0 := by
    have := congrArg BiquadK.d heq; simp only [BiquadK.mul_d, x] at this; linear_combination this / 2
  by_cases hd : d = 0
  · subst hd
    have hab : a * b = 0 := by linear_combination h2
    have hac : a * c = 0 := by linear_combination h3
    have hbc : b * c = 0 := by linear_combination h4
    by_cases ha : a = 0
    · subst ha
      rcases mul_eq_zero.mp hbc with hb0 | hc0
      · exact hodd 11 (by decide) c (by subst hb0; push_cast; linear_combination h1)
      · exact hodd 3 (by decide) b (by subst hc0; push_cast; linear_combination h1)
    · have hb0 : b = 0 := (mul_eq_zero.mp hab).resolve_left ha
      have hc0 : c = 0 := (mul_eq_zero.mp hac).resolve_left ha
      exact hodd 1 (by decide) a (by subst hb0; subst hc0; push_cast; linear_combination h1)
  · have h_ac_eq : (a ^ 2 - 11 * c ^ 2) * d = 0 := by
      calc (a ^ 2 - 11 * c ^ 2) * d = a * (a * d + b * c) - c * (a * b + 11 * (c * d)) := by ring
        _ = 0 := by rw [h4, h2]; ring
    have h_bc_eq : (3 * b ^ 2 - 11 * c ^ 2) * d = 0 := by
      calc (3 * b ^ 2 - 11 * c ^ 2) * d = b * (a * c + 3 * (b * d)) - c * (a * b + 11 * (c * d)) := by ring
        _ = 0 := by rw [h3, h2]; ring
    have ha2 : a ^ 2 = 11 * c ^ 2 := by
      have := (mul_eq_zero.mp h_ac_eq).resolve_right hd; linarith
    have hb2 : 3 * b ^ 2 = 11 * c ^ 2 := by
      have := (mul_eq_zero.mp h_bc_eq).resolve_right hd; linarith
    by_cases hb : b = 0
    · subst hb
      have hc0 : c = 0 := sq_eq_zero_iff.mp (by linear_combination -hb2 / 11)
      have ha0 : a = 0 := sq_eq_zero_iff.mp (by rw [hc0] at ha2; linear_combination ha2)
      exact hodd 33 (by decide) d (by subst hc0; subst ha0; push_cast; linear_combination h1)
    · have h3sq : (a / b) ^ 2 = 3 := by
        rw [div_pow, div_eq_iff (pow_ne_zero 2 hb)]; linarith
      exact rat_sq_ne_3 (a / b) h3sq

theorem edgeListGraph_aff : (EdgeListGraph 3 [(0, 1)]).Adj 0 1 :=
  ⟨by decide, Or.inl (by decide)⟩

theorem edgeListGraph_neg : ¬ (EdgeListGraph 3 [(0, 1)]).Adj 0 2 := by
  intro h; rcases h.2 with h1 | h1 <;> revert h1 <;> decide

theorem adjListGraph_aff :
    (AdjListGraph 3 (fun u => if u = 0 then [1] else if u = 1 then [0] else [])).Adj 0 1 :=
  ⟨by decide, Or.inl (by decide)⟩

theorem adjListGraph_neg :
    ¬ (AdjListGraph 3 (fun u => if u = 0 then [1] else if u = 1 then [0] else [])).Adj 0 2 := by
  intro h; rcases h.2 with h1 | h1 <;> revert h1 <;> decide

theorem multiSpindleSpec_aff : (MultiSpindleSpec 1).Adj (.inl 0) (.inl 1) :=
  ⟨by decide, Or.inl ⟨by decide, by decide⟩⟩

theorem multiSpindleSpec_neg : ¬ (MultiSpindleSpec 1).Adj (.inl 0) (.inl 3) := by
  intro h
  rcases h.2 with h1 | h1
  · exact h1.2 (Or.inl ⟨rfl, rfl⟩)
  · exact h1.2 (Or.inr ⟨rfl, rfl⟩)

theorem scombSpec_aff :
    (SCombSpec (fun i : Fin 2 => if i = 0 then (0, 0) else (1, 0))
      (Fin.elim0 : Fin 0 → Fin 2 × Fin 2)).Adj (.inl 0) (.inl 1) :=
  ⟨by decide, Or.inl (by simp only [scombAdj, isTriUnitStep, Prod.fst_sub, Prod.snd_sub]; decide)⟩

theorem scombSpec_neg :
    ¬ (SCombSpec (fun i : Fin 2 => if i = 0 then (0, 0) else (1, 1))
      (Fin.elim0 : Fin 0 → Fin 2 × Fin 2)).Adj (.inl 0) (.inl 1) := by
  intro h; rcases h.2 with h1 | h1 <;> (simp only [scombAdj, isTriUnitStep, Prod.fst_sub, Prod.snd_sub] at h1; revert h1; decide)

/-! ## 3. Concrete Graph Data and Graph Specification Tests (All 16 Graphs) -/

theorem k3Edges_len_aff : k3Edges.length = 3 := by decide
theorem k3Edges_len_neg : k3Edges.length ≠ 4 := by decide
theorem K3GraphSpec_adj_aff : K3GraphSpec.Adj 0 1 := ⟨by decide, Or.inl (by decide)⟩
theorem K3GraphSpec_adj_neg : ¬ K3GraphSpec.Adj 0 0 := K3GraphSpec.loopless.irrefl 0

theorem cycle5Edges_len_aff : cycle5Edges.length = 5 := by decide
theorem cycle5Edges_len_neg : cycle5Edges.length ≠ 6 := by decide
theorem Cycle5GraphSpec_adj_aff : Cycle5GraphSpec.Adj 0 1 := ⟨by decide, Or.inl (by decide)⟩
theorem Cycle5GraphSpec_adj_neg : ¬ Cycle5GraphSpec.Adj 0 2 := by
  intro h; rcases h.2 with h1 | h1 <;> revert h1 <;> decide

theorem moserEdges_len_aff : moserEdges.length = 11 := by decide
theorem moserEdges_len_neg : moserEdges.length ≠ 12 := by decide
theorem MoserSpindleSpec_adj_aff : MoserSpindleSpec.Adj 0 1 := ⟨by decide, Or.inl (by decide)⟩
theorem MoserSpindleSpec_adj_neg : ¬ MoserSpindleSpec.Adj 0 3 := by
  intro h; rcases h.2 with h1 | h1 <;> revert h1 <;> decide

theorem golombEdges_len_aff : golombEdges.length = 18 := by decide
theorem golombEdges_len_neg : golombEdges.length ≠ 19 := by decide
theorem GolombG10Spec_adj_aff : GolombG10Spec.Adj 0 1 := ⟨by decide, Or.inl (by decide)⟩
theorem GolombG10Spec_adj_neg : ¬ GolombG10Spec.Adj 0 7 := by
  intro h; rcases h.2 with h1 | h1 <;> revert h1 <;> decide

theorem geomM2Edges_len_aff : geomM2Edges.length = 17 := by decide
theorem geomM2Edges_len_neg : geomM2Edges.length ≠ 18 := by decide
theorem GeomM2Spec_adj_aff : GeomM2Spec.Adj 0 1 := ⟨by decide, Or.inl (by decide)⟩
theorem GeomM2Spec_adj_neg : ¬ GeomM2Spec.Adj 0 3 := by
  intro h; rcases h.2 with h1 | h1 <;> revert h1 <;> decide

theorem mrvzG27Edges_len_aff : mrvzG27Edges.length = 49 := by decide
theorem mrvzG27Edges_len_neg : mrvzG27Edges.length ≠ 50 := by decide
theorem MRVZG27Spec_adj_aff : MRVZG27Spec.Adj 0 6 := ⟨by decide, Or.inl (by decide)⟩
theorem MRVZG27Spec_adj_neg : ¬ MRVZG27Spec.Adj 0 1 := by
  intro h; rcases h.2 with h1 | h1 <;> revert h1 <;> decide

theorem g8StarEdges_len_aff : g8StarEdges.length = 16 := by decide
theorem g8StarEdges_len_neg : g8StarEdges.length ≠ 17 := by decide
theorem G8StarSpec_adj_aff : G8StarSpec.Adj 0 2 := ⟨by decide, Or.inl (by decide)⟩
theorem G8StarSpec_adj_neg : ¬ G8StarSpec.Adj 0 1 := by
  intro h; rcases h.2 with h1 | h1 <;> revert h1 <;> decide

theorem g9StarEdges_len_aff : g9StarEdges.length = 18 := by decide
theorem g9StarEdges_len_neg : g9StarEdges.length ≠ 19 := by decide
theorem G9StarSpec_adj_aff : G9StarSpec.Adj 0 3 := ⟨by decide, Or.inl (by decide)⟩
theorem G9StarSpec_adj_neg : ¬ G9StarSpec.Adj 0 1 := by
  intro h; rcases h.2 with h1 | h1 <;> revert h1 <;> decide

theorem g26Nbrs_deg0_aff : (g26Nbrs 0).length = 4 := by decide
theorem g26Nbrs_deg0_neg : (g26Nbrs 0).length ≠ 5 := by decide
theorem G26Spec_adj_aff : G26Spec.Adj 0 1 := ⟨by decide, Or.inl (by decide)⟩
theorem G26Spec_adj_neg : ¬ G26Spec.Adj 0 2 := by
  intro h; rcases h.2 with h1 | h1 <;> revert h1 <;> decide

theorem g23Nbrs_deg0_aff : (g23Nbrs 0).length = 4 := by decide
theorem g23Nbrs_deg0_neg : (g23Nbrs 0).length ≠ 5 := by decide
theorem G23Spec_adj_aff : G23Spec.Adj 0 16 := ⟨by decide, Or.inl (by decide)⟩
theorem G23Spec_adj_neg : ¬ G23Spec.Adj 0 1 := by
  intro h; rcases h.2 with h1 | h1 <;> revert h1 <;> decide

theorem fu57CombNbrs_deg0_aff : (fu57CombNbrs 0).length = 6 := by decide
theorem fu57CombNbrs_deg0_neg : (fu57CombNbrs 0).length ≠ 7 := by decide
theorem G_FU57_combSpec_adj_aff : G_FU57_combSpec.Adj 0 1 := ⟨by decide, Or.inl (by decide)⟩
theorem G_FU57_combSpec_adj_neg : ¬ G_FU57_combSpec.Adj 0 4 := by
  intro h; rcases h.2 with h1 | h1 <;> revert h1 <;> decide

theorem fu57ParNbrs_deg0_aff : (fu57ParNbrs 0).length = 6 := by decide
theorem fu57ParNbrs_deg0_neg : (fu57ParNbrs 0).length ≠ 7 := by decide
theorem G_FU57_parSpec_adj_aff : G_FU57_parSpec.Adj 0 1 := ⟨by decide, Or.inl (by decide)⟩
theorem G_FU57_parSpec_adj_neg : ¬ G_FU57_parSpec.Adj 0 4 := by
  intro h; rcases h.2 with h1 | h1 <;> revert h1 <;> decide

theorem fu57FullNbrs_deg0_aff : (fu57FullNbrs 0).length = 6 := by decide
theorem fu57FullNbrs_deg0_neg : (fu57FullNbrs 0).length ≠ 7 := by decide
theorem G_FU57Spec_adj_aff : G_FU57Spec.Adj 0 1 := ⟨by decide, Or.inl (by decide)⟩
theorem G_FU57Spec_adj_neg : ¬ G_FU57Spec.Adj 0 4 := by
  intro h; rcases h.2 with h1 | h1 <;> revert h1 <;> decide

theorem fu57OutNbrs_deg0_aff : (fu57OutNbrs 0).length = 6 := by decide
theorem fu57OutNbrs_deg0_neg : (fu57OutNbrs 0).length ≠ 7 := by decide
theorem G_FU57_outSpec_adj_aff : G_FU57_outSpec.Adj 0 1 := ⟨by decide, Or.inl (by decide)⟩
theorem G_FU57_outSpec_adj_neg : ¬ G_FU57_outSpec.Adj 0 4 := by
  intro h; rcases h.2 with h1 | h1 <;> revert h1 <;> decide

theorem g69Nbrs_deg0_aff : (g69Nbrs 0).length = 3 := by decide
theorem g69Nbrs_deg0_neg : (g69Nbrs 0).length ≠ 4 := by decide
theorem G_AS29_69Spec_adj_aff : G_AS29_69Spec.Adj 0 2 := ⟨by decide, Or.inl (by decide)⟩
theorem G_AS29_69Spec_adj_neg : ¬ G_AS29_69Spec.Adj 0 1 := by
  intro h; rcases h.2 with h1 | h1 <;> revert h1 <;> decide

theorem torusMod3Nbrs_deg0_aff : (torusMod3Nbrs 0).length = 15 := by decide
theorem torusMod3Nbrs_deg0_neg : (torusMod3Nbrs 0).length ≠ 16 := by decide
theorem SCombTorusMod3Spec_adj_aff : SCombTorusMod3Spec.Adj 0 1 := ⟨by decide, Or.inl (by decide)⟩
theorem SCombTorusMod3Spec_adj_neg : ¬ SCombTorusMod3Spec.Adj 0 4 := by
  intro h; rcases h.2 with h1 | h1 <;> revert h1 <;> decide

theorem mod49QuotProj_aff : mod49QuotProj none (7, 3) = (3, 0) := by decide
theorem mod49QuotProj_neg : mod49QuotProj (some 1) (2, 1) ≠ (0, 1) := by decide
theorem mod49QuotToMod7_aff : mod49QuotToMod7 (some 2) (1, 3) = (0, 3) := by decide
theorem mod49QuotToMod7_neg : mod49QuotToMod7 none (1, 2) ≠ (1, 2) := by decide
theorem mod49QuotGraph_aff : (Mod49QuotGraph none).Adj (1, 0) (0, 0) :=
  ⟨by decide, Or.inl ⟨(0, 1), by decide, by decide⟩⟩
theorem mod49QuotGraph_neg : ¬ (Mod49QuotGraph none).Adj (8, 0) (0, 0) := by
  rw [mod49QuotGraph_adj_iff, q10AdjZero_iff]
  decide

end HadwigerNelson.Sanity
