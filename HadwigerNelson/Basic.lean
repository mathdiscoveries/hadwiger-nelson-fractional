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

public import Mathlib.Algebra.BigOperators.Field

/-!
# Foundations for `HadwigerNelson` (Fractional Hadwiger–Nelson Problem)

Core pure-kernel definitions and unconditional general theorems over Mathlib `SimpleGraph`:

1. **Independent sets & independence number**: `IsIndepSet`, `alpha`, monotonicity, and
   pullback along graph homomorphisms.
2. **Fractional coloring & fractional clique (LP duality)**: `FractionalColoring`,
   `FractionalClique`, unconditional weak LP duality (`fractional_weak_duality`), exact
   characterization `HasFractionalChromaticNumber`, `(k : b)`-fold colorings, proper
   colorings, weighted/uniform dual bounds, and **Lemma 2.2**
   (`degree_two_deletion_invariance`: deleting a vertex of degree `≤ 2` preserves
   `χ_f ≤ max 3 (χ_f (G - v))`).
3. **Subgroup-coset lifting**. When every unit displacement lies in the subgroup, `exists_coset_shift_map`
   gives a coloring if each image is nonzero, or a graph homomorphism if each image is a target step.
4. **Unit-distance embeddings**: `sqDist`, `IsUnitDistanceEmbedding`,
   `IsInducedUnitDistanceEmbedding`, and exact transport along injective ring homomorphisms
   (lifting algebraic realizations over quadratic/biquadratic number fields to `ℝ × ℝ`).
5. **Pure-kernel primal & dual LP certificate checkers**: `checkPrimalCert` and
   `IndepBoundTree` (branch-and-bound with weighted singleton/edge/triangle/`C_5` leaves
   and optional rational denominator scaling), unconditionally proved sound in the kernel.
-/

@[expose] public section

namespace HadwigerNelson

open Finset

theorem sum_fin_get {α β : Type*} [AddCommMonoid α] (L : List β) (f : β → α) :
    ∑ i : Fin L.length, f (L.get i) = (L.map f).sum := by
  induction L with
  | nil => simp
  | cons a tl ih =>
    rw [List.map_cons, List.sum_cons, ← ih]
    exact Fin.sum_univ_succ fun i : Fin (tl.length + 1) => f ((a :: tl).get i)

theorem list_map_sum_le {β : Type*} (L : List β) (f g : β → ℚ) (h : ∀ x ∈ L, f x ≤ g x) :
    (L.map f).sum ≤ (L.map g).sum := by
  induction L with
  | nil => simp
  | cons a tl ih =>
    simp only [List.map_cons, List.sum_cons]
    have h1 := h a (by simp)
    have h2 := ih (fun x hx => h x (by simp [hx]))
    linarith

/-! ## 1. Independent Sets and Independence Number -/

section IndependentSets

variable {V W : Type*}

/-- A finite subset `I : Finset V` is independent in `G` if no two vertices in `I` are adjacent. -/
def IsIndepSet (G : SimpleGraph V) (I : Finset V) : Prop :=
  ∀ ⦃u⦄, u ∈ I → ∀ ⦃v⦄, v ∈ I → ¬ G.Adj u v

instance instDecidableIsIndepSet (G : SimpleGraph V) [DecidableRel G.Adj] (I : Finset V) :
    Decidable (IsIndepSet G I) :=
  inferInstanceAs (Decidable (∀ u ∈ I, ∀ v ∈ I, ¬ G.Adj u v))

theorem IsIndepSet.empty (G : SimpleGraph V) : IsIndepSet G ∅ := by
  intro u hu; exact absurd hu (notMem_empty u)

theorem IsIndepSet.singleton (G : SimpleGraph V) (v : V) : IsIndepSet G {v} := by
  intro u hu w hw
  rw [mem_singleton.mp hu, mem_singleton.mp hw]
  exact G.loopless.irrefl v

theorem IsIndepSet.subset {G : SimpleGraph V} {I J : Finset V}
    (hJ : IsIndepSet G J) (hIJ : I ⊆ J) : IsIndepSet G I :=
  fun _ hu _ hv => hJ (hIJ hu) (hIJ hv)

theorem IsIndepSet.mono {G₁ G₂ : SimpleGraph V} (hle : G₁ ≤ G₂) {I : Finset V}
    (hI : IsIndepSet G₂ I) : IsIndepSet G₁ I :=
  fun _ hu _ hv h => hI hu hv (hle h)

theorem IsIndepSet.preimage {G : SimpleGraph V} {H : SimpleGraph W}
    [Fintype V] [DecidableEq W] (f : G →g H) {I : Finset W} (hI : IsIndepSet H I) :
    IsIndepSet G (Finset.univ.filter fun v => f v ∈ I) := by
  intro u hu v hv hadj
  rw [mem_filter] at hu hv
  exact hI hu.2 hv.2 (f.map_rel hadj)

/-- Independence number `α(G)` of a finite simple graph `G`. -/
def alpha [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] : ℕ :=
  (Finset.univ.filter fun I : Finset V => IsIndepSet G I).sup Finset.card

theorem card_le_alpha [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {I : Finset V} (hI : IsIndepSet G I) : I.card ≤ alpha G := by
  unfold alpha
  exact Finset.le_sup (f := Finset.card) (mem_filter.mpr ⟨mem_univ I, hI⟩)

theorem exists_isIndepSet_card_eq_alpha [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∃ I : Finset V, IsIndepSet G I ∧ I.card = alpha G := by
  have hne : (Finset.univ.filter fun I : Finset V => IsIndepSet G I).Nonempty :=
    ⟨∅, mem_filter.mpr ⟨mem_univ ∅, IsIndepSet.empty G⟩⟩
  obtain ⟨I, hImem, hImax⟩ := Finset.exists_mem_eq_sup _ hne Finset.card
  exact ⟨I, (mem_filter.mp hImem).2, hImax.symm⟩

end IndependentSets

/-! ## 2. Fractional Colorings, Fractional Cliques, and Weak LP Duality -/

section FractionalColoring

variable {V W : Type*}

/-- A rational primal fractional coloring of `G`: a finite family of finite independent sets with
nonnegative rational weights covering every vertex with total weight at least `1`. -/
structure FractionalColoring [DecidableEq V] (G : SimpleGraph V) where
  numSets : ℕ
  sets : Fin numSets → Finset V
  weight : Fin numSets → ℚ
  nonneg : ∀ i, 0 ≤ weight i
  indep : ∀ i, IsIndepSet G (sets i)
  covers : ∀ v : V, 1 ≤ ∑ i : Fin numSets, if v ∈ sets i then weight i else 0

/-- Total rational weight of a fractional coloring. -/
def FractionalColoring.totalWeight [DecidableEq V] {G : SimpleGraph V}
    (fc : FractionalColoring G) : ℚ :=
  ∑ i : Fin fc.numSets, fc.weight i

theorem FractionalColoring.totalWeight_nonneg [DecidableEq V] {G : SimpleGraph V}
    (fc : FractionalColoring G) : 0 ≤ fc.totalWeight :=
  Finset.sum_nonneg fun i _ => fc.nonneg i

/-- A rational dual fractional clique (dual vertex weighting) of `G`: nonnegative vertex
weights `y : V → ℚ` summing to at most `1` on every independent set. -/
structure FractionalClique (G : SimpleGraph V) where
  y : V → ℚ
  nonneg : ∀ v, 0 ≤ y v
  indep_le : ∀ I : Finset V, IsIndepSet G I → ∑ v ∈ I, y v ≤ 1

/-- Total rational weight of a fractional clique (dual LP objective). -/
def FractionalClique.totalWeight [Fintype V] {G : SimpleGraph V} (dq : FractionalClique G) : ℚ :=
  ∑ v : V, dq.y v

/-- **Unconditional Weak LP Duality** for the fractional chromatic number over `ℚ`:
for every finite simple graph `G`, every dual fractional clique weight is at most every
primal fractional coloring weight. -/
theorem fractional_weak_duality [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (fc : FractionalColoring G) (dq : FractionalClique G) :
    dq.totalWeight ≤ fc.totalWeight := by
  calc dq.totalWeight
      = ∑ v : V, dq.y v * 1 := by simp [FractionalClique.totalWeight]
    _ ≤ ∑ v : V, dq.y v * (∑ i : Fin fc.numSets, if v ∈ fc.sets i then fc.weight i else 0) :=
        Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (fc.covers v) (dq.nonneg v)
    _ = ∑ v : V, ∑ i : Fin fc.numSets,
          if v ∈ fc.sets i then dq.y v * fc.weight i else 0 := by
        refine Finset.sum_congr rfl fun v _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        split_ifs <;> ring
    _ = ∑ i : Fin fc.numSets, ∑ v : V,
          if v ∈ fc.sets i then dq.y v * fc.weight i else 0 := Finset.sum_comm
    _ = ∑ i : Fin fc.numSets, (∑ v ∈ fc.sets i, dq.y v) * fc.weight i := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_mul, Finset.sum_ite_mem, Finset.univ_inter]
    _ ≤ ∑ i : Fin fc.numSets, 1 * fc.weight i :=
        Finset.sum_le_sum fun i _ =>
          mul_le_mul_of_nonneg_right (dq.indep_le (fc.sets i) (fc.indep i)) (fc.nonneg i)
    _ = fc.totalWeight := by simp [FractionalColoring.totalWeight]

/-- Exact fractional chromatic number predicate: `G` admits a fractional coloring of weight `q`
and every fractional coloring of `G` has weight at least `q`. -/
def HasFractionalChromaticNumber [DecidableEq V] (G : SimpleGraph V) (q : ℚ) : Prop :=
  (∃ fc : FractionalColoring G, fc.totalWeight = q) ∧
  (∀ fc : FractionalColoring G, q ≤ fc.totalWeight)

theorem hasFractionalChromaticNumber_of_primal_dual [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {q : ℚ}
    (fc : FractionalColoring G) (hfc : fc.totalWeight = q)
    (dq : FractionalClique G) (hdq : dq.totalWeight = q) :
    HasFractionalChromaticNumber G q :=
  ⟨⟨fc, hfc⟩, fun fc' => hdq ▸ fractional_weak_duality fc' dq⟩

theorem hasFractionalChromaticNumber_unique [DecidableEq V] {G : SimpleGraph V} {q₁ q₂ : ℚ}
    (h₁ : HasFractionalChromaticNumber G q₁) (h₂ : HasFractionalChromaticNumber G q₂) :
    q₁ = q₂ := by
  obtain ⟨⟨fc₁, rfl⟩, hlb₁⟩ := h₁
  obtain ⟨⟨fc₂, rfl⟩, hlb₂⟩ := h₂
  exact le_antisymm (hlb₁ fc₂) (hlb₂ fc₁)

/-- Pullback of a fractional coloring along a graph homomorphism `f : G →g H`. -/
def FractionalColoring.ofGraphHom [Fintype V] [DecidableEq V] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G →g H) (fc : FractionalColoring H) : FractionalColoring G where
  numSets := fc.numSets
  sets i := Finset.univ.filter fun v => f v ∈ fc.sets i
  weight := fc.weight
  nonneg := fc.nonneg
  indep i := IsIndepSet.preimage f (fc.indep i)
  covers v := by
    have h := fc.covers (f v)
    have heq :
        (∑ i : Fin fc.numSets,
          if v ∈ Finset.univ.filter (fun u => f u ∈ fc.sets i) then fc.weight i else 0) =
        ∑ i : Fin fc.numSets, if f v ∈ fc.sets i then fc.weight i else 0 := by
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [mem_filter]
    rw [heq]
    exact h

theorem FractionalColoring.ofGraphHom_totalWeight [Fintype V] [DecidableEq V] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G →g H) (fc : FractionalColoring H) :
    (fc.ofGraphHom f).totalWeight = fc.totalWeight := rfl

/-- Monotonicity of fractional colorings under subgraph inclusion `G₁ ≤ G₂`. -/
def FractionalColoring.mono [DecidableEq V] {G₁ G₂ : SimpleGraph V} (hle : G₁ ≤ G₂)
    (fc : FractionalColoring G₂) : FractionalColoring G₁ where
  numSets := fc.numSets
  sets := fc.sets
  weight := fc.weight
  nonneg := fc.nonneg
  indep i := (fc.indep i).mono hle
  covers := fc.covers

theorem FractionalColoring.mono_totalWeight [DecidableEq V] {G₁ G₂ : SimpleGraph V} (hle : G₁ ≤ G₂)
    (fc : FractionalColoring G₂) :
    (fc.mono hle).totalWeight = fc.totalWeight := rfl

/-- Monotonicity of dual fractional cliques under supergraph inclusion `G₁ ≤ G₂`. -/
def FractionalClique.mono {G₁ G₂ : SimpleGraph V} (hle : G₁ ≤ G₂)
    (dq : FractionalClique G₁) : FractionalClique G₂ where
  y := dq.y
  nonneg := dq.nonneg
  indep_le I hI := dq.indep_le I (hI.mono hle)

theorem FractionalClique.mono_totalWeight [Fintype V] {G₁ G₂ : SimpleGraph V} (hle : G₁ ≤ G₂)
    (dq : FractionalClique G₁) :
    (dq.mono hle).totalWeight = dq.totalWeight := rfl

/-- Scaling a dual fractional clique by a rational factor `c ∈ [0, 1]`. -/
def FractionalClique.scale {G : SimpleGraph V} (dq : FractionalClique G)
    (c : ℚ) (hc0 : 0 ≤ c) (hc1 : c ≤ 1) : FractionalClique G where
  y v := c * dq.y v
  nonneg v := mul_nonneg hc0 (dq.nonneg v)
  indep_le I hI := by
    rw [← Finset.mul_sum]
    calc c * ∑ v ∈ I, dq.y v ≤ c * 1 := mul_le_mul_of_nonneg_left (dq.indep_le I hI) hc0
      _ = c := mul_one c
      _ ≤ 1 := hc1

theorem FractionalClique.scale_totalWeight [Fintype V] {G : SimpleGraph V}
    (dq : FractionalClique G) (c : ℚ) (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    (dq.scale c hc0 hc1).totalWeight = c * dq.totalWeight := by
  simp [FractionalClique.totalWeight, FractionalClique.scale, Finset.mul_sum]

/-- A proper `k`-coloring of a finite graph `G` yields a fractional coloring of total weight `k`. -/
def FractionalColoring.ofColoring [Fintype V] [DecidableEq V] {G : SimpleGraph V} {k : ℕ}
    (c : G.Coloring (Fin k)) : FractionalColoring G where
  numSets := k
  sets i := Finset.univ.filter fun v => c v = i
  weight _ := 1
  nonneg _ := zero_le_one
  indep i := by
    intro u hu v hv hadj
    rw [mem_filter] at hu hv
    exact c.valid hadj (hu.2.trans hv.2.symm)
  covers v := by
    have hsum :
        (∑ i : Fin k, if v ∈ Finset.univ.filter (fun u => c u = i) then (1 : ℚ) else 0) = 1 := by
      simp
    linarith

theorem FractionalColoring.ofColoring_totalWeight [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {k : ℕ} (c : G.Coloring (Fin k)) :
    (FractionalColoring.ofColoring c).totalWeight = (k : ℚ) := by
  dsimp [FractionalColoring.totalWeight, FractionalColoring.ofColoring]
  simp

/-- On a finite graph with `b > 0`, assigning at least `b` colors from `Fin k` to each vertex
with disjoint sets on adjacent vertices yields a fractional coloring of weight `k / b`. -/
def FractionalColoring.ofBfoldColoring [Fintype V] [DecidableEq V] {G : SimpleGraph V} {k b : ℕ}
    (hb : 0 < b) (col : V → Finset (Fin k))
    (hcard : ∀ v, b ≤ (col v).card)
    (hdisj : ∀ ⦃u v⦄, G.Adj u v → Disjoint (col u) (col v)) :
    FractionalColoring G where
  numSets := k
  sets i := Finset.univ.filter fun v => i ∈ col v
  weight _ := (1 : ℚ) / (b : ℚ)
  nonneg _ := by positivity
  indep i := by
    intro u hu v hv hadj
    rw [mem_filter] at hu hv
    exact Finset.disjoint_left.mp (hdisj hadj) hu.2 hv.2
  covers v := by
    have hbpos : (0 : ℚ) < (b : ℚ) := by exact_mod_cast hb
    have hcard_q : (b : ℚ) ≤ ((col v).card : ℚ) := by exact_mod_cast hcard v
    have hsum :
        (∑ i : Fin k, if v ∈ Finset.univ.filter (fun u => i ∈ col u) then (1 : ℚ) / (b : ℚ) else 0)
          = ((col v).card : ℚ) / (b : ℚ) := by
      have h1 :
          (∑ i : Fin k, if v ∈ Finset.univ.filter (fun u => i ∈ col u) then (1 : ℚ) / (b : ℚ) else 0)
            = ∑ i : Fin k, if i ∈ col v then (1 : ℚ) / (b : ℚ) else 0 := by
        refine Finset.sum_congr rfl fun i _ => ?_
        simp
      rw [h1, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
      ring
    rw [hsum, le_div_iff₀ hbpos]
    linarith

theorem FractionalColoring.ofBfoldColoring_totalWeight [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {k b : ℕ}
    (hb : 0 < b) (col : V → Finset (Fin k))
    (hcard : ∀ v, b ≤ (col v).card)
    (hdisj : ∀ ⦃u v⦄, G.Adj u v → Disjoint (col u) (col v)) :
    (FractionalColoring.ofBfoldColoring hb col hcard hdisj).totalWeight = (k : ℚ) / (b : ℚ) := by
  dsimp [FractionalColoring.totalWeight, FractionalColoring.ofBfoldColoring]
  simp [div_eq_mul_inv]

/-- Divide nonnegative rational weights by a positive `αw` bounding their sum on every finite
independent set. For finite `V` the resulting fractional clique has weight `(∑ v, w v) / αw`. -/
def FractionalClique.ofWeightedAlpha {G : SimpleGraph V}
    (w : V → ℚ) (hw : ∀ v, 0 ≤ w v) (αw : ℚ) (hα : 0 < αw)
    (hbound : ∀ I : Finset V, IsIndepSet G I → ∑ v ∈ I, w v ≤ αw) :
    FractionalClique G where
  y v := w v / αw
  nonneg v := div_nonneg (hw v) hα.le
  indep_le I hI := by
    rw [← Finset.sum_div, div_le_one hα]
    exact hbound I hI

theorem FractionalClique.ofWeightedAlpha_totalWeight [Fintype V] {G : SimpleGraph V}
    (w : V → ℚ) (hw : ∀ v, 0 ≤ w v) (αw : ℚ) (hα : 0 < αw)
    (hbound : ∀ I : Finset V, IsIndepSet G I → ∑ v ∈ I, w v ≤ αw) :
    (FractionalClique.ofWeightedAlpha w hw αw hα hbound).totalWeight = (∑ v : V, w v) / αw := by
  simp [FractionalClique.totalWeight, FractionalClique.ofWeightedAlpha, Finset.sum_div]

/-- Uniform dual certificate: if every independent set of `G` has cardinality `≤ α` (`α > 0`),
then `G` has a `FractionalClique` of weight `|V| / α`. -/
def FractionalClique.ofUniformAlpha {G : SimpleGraph V}
    (α : ℕ) (hα : 0 < α)
    (hbound : ∀ I : Finset V, IsIndepSet G I → I.card ≤ α) :
    FractionalClique G :=
  FractionalClique.ofWeightedAlpha (fun _ => 1) (fun _ => zero_le_one) (α : ℚ)
    (by exact_mod_cast hα) (fun I hI => by
      simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
      exact_mod_cast hbound I hI)

theorem FractionalClique.ofUniformAlpha_totalWeight [Fintype V] {G : SimpleGraph V}
    (α : ℕ) (hα : 0 < α)
    (hbound : ∀ I : Finset V, IsIndepSet G I → I.card ≤ α) :
    (FractionalClique.ofUniformAlpha α hα hbound).totalWeight = (Fintype.card V : ℚ) / (α : ℚ) := by
  simp [FractionalClique.ofUniformAlpha, FractionalClique.ofWeightedAlpha_totalWeight]

end FractionalColoring

/-! ## 3. Lemma 2.2: Degree-2 Deletion Invariance Above 3 -/

section DegreeTwoDeletion

variable {V : Type*} [DecidableEq V]

/-- Trim a list of sets with nonnegative rational weights on a single vertex `u` with budget `rem ≥ 0` so that the
total weight covering `u` drops to `min rem (original cover of u)`, leaving total weight,
subset independence, and coverage of all vertices `x ≠ u` completely unchanged. -/
def trimListVertex (u : V) : List (Finset V × ℚ) → ℚ → List (Finset V × ℚ)
  | [], _ => []
  | (S, w) :: rest, rem =>
    if u ∈ S then
      if w ≤ rem then
        (S, w) :: trimListVertex u rest (rem - w)
      else if 0 < rem then
        (S, rem) :: (S.erase u, w - rem) :: trimListVertex u rest 0
      else
        (S.erase u, w) :: trimListVertex u rest 0
    else
      (S, w) :: trimListVertex u rest rem

def listTotalWeight (L : List (Finset V × ℚ)) : ℚ :=
  (L.map Prod.snd).sum

def listCover (L : List (Finset V × ℚ)) (x : V) : ℚ :=
  (L.map fun p => if x ∈ p.1 then p.2 else 0).sum

theorem trimListVertex_nonneg (u : V) (L : List (Finset V × ℚ)) (rem : ℚ)
    (hrem : 0 ≤ rem) (hL : ∀ p ∈ L, 0 ≤ p.2) :
    ∀ p ∈ trimListVertex u L rem, 0 ≤ p.2 := by
  induction L generalizing rem with
  | nil => intro p hp; simp [trimListVertex] at hp
  | cons hd tl ih =>
    rcases hd with ⟨S, w⟩
    have hw : 0 ≤ w := hL (S, w) (by simp)
    have htl : ∀ p ∈ tl, 0 ≤ p.2 := fun p hp => hL p (by simp [hp])
    simp only [trimListVertex]
    split_ifs with hu hle hpos
    · intro p hp
      rcases List.mem_cons.mp hp with rfl | hp'
      · exact hw
      · exact ih (rem - w) (by linarith) htl p hp'
    · intro p hp
      rcases List.mem_cons.mp hp with rfl | hp'
      · exact hrem
      · rcases List.mem_cons.mp hp' with rfl | hp''
        · linarith
        · exact ih 0 le_rfl htl p hp''
    · intro p hp
      rcases List.mem_cons.mp hp with rfl | hp'
      · exact hw
      · exact ih 0 le_rfl htl p hp'
    · intro p hp
      rcases List.mem_cons.mp hp with rfl | hp'
      · exact hw
      · exact ih rem hrem htl p hp'

theorem trimListVertex_indep (G : SimpleGraph V) (u : V) (L : List (Finset V × ℚ)) (rem : ℚ)
    (hL : ∀ p ∈ L, IsIndepSet G p.1) :
    ∀ p ∈ trimListVertex u L rem, IsIndepSet G p.1 := by
  induction L generalizing rem with
  | nil => intro p hp; simp [trimListVertex] at hp
  | cons hd tl ih =>
    rcases hd with ⟨S, w⟩
    have hS : IsIndepSet G S := hL (S, w) (by simp)
    have htl : ∀ p ∈ tl, IsIndepSet G p.1 := fun p hp => hL p (by simp [hp])
    simp only [trimListVertex]
    split_ifs with hu hle hpos
    · intro p hp
      rcases List.mem_cons.mp hp with rfl | hp'
      · exact hS
      · exact ih (rem - w) htl p hp'
    · intro p hp
      rcases List.mem_cons.mp hp with rfl | hp'
      · exact hS
      · rcases List.mem_cons.mp hp' with rfl | hp''
        · exact hS.subset (Finset.erase_subset u S)
        · exact ih 0 htl p hp''
    · intro p hp
      rcases List.mem_cons.mp hp with rfl | hp'
      · exact hS.subset (Finset.erase_subset u S)
      · exact ih 0 htl p hp'
    · intro p hp
      rcases List.mem_cons.mp hp with rfl | hp'
      · exact hS
      · exact ih rem htl p hp'

theorem trimListVertex_totalWeight (u : V) (L : List (Finset V × ℚ)) (rem : ℚ) :
    listTotalWeight (trimListVertex u L rem) = listTotalWeight L := by
  induction L generalizing rem with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨S, w⟩
    simp only [trimListVertex, listTotalWeight, List.map_cons, List.sum_cons]
    split_ifs
    · rw [List.map_cons, List.sum_cons]; dsimp only; rw [← listTotalWeight, ih]; rfl
    · rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons]; dsimp only
      rw [← listTotalWeight, ih]; unfold listTotalWeight; ring
    · rw [List.map_cons, List.sum_cons]; dsimp only; rw [← listTotalWeight, ih]; rfl
    · rw [List.map_cons, List.sum_cons]; dsimp only; rw [← listTotalWeight, ih]; rfl

theorem trimListVertex_cover_ne (u x : V) (hx : x ≠ u) (L : List (Finset V × ℚ)) (rem : ℚ) :
    listCover (trimListVertex u L rem) x = listCover L x := by
  induction L generalizing rem with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨S, w⟩
    have hmem : (x ∈ S.erase u) ↔ (x ∈ S) := by simp [Finset.mem_erase, hx]
    simp only [trimListVertex, listCover]
    split_ifs with hu hle hpos
    · simp only [List.map_cons, List.sum_cons]; rw [← listCover, ← listCover, ih]
    · simp only [List.map_cons, List.sum_cons, hmem]; rw [← listCover, ← listCover, ih]
      split_ifs <;> ring
    · simp only [List.map_cons, List.sum_cons, hmem]; rw [← listCover, ← listCover, ih]
    · simp only [List.map_cons, List.sum_cons]; rw [← listCover, ← listCover, ih]

theorem trimListVertex_cover_self (u : V) (L : List (Finset V × ℚ)) (rem : ℚ)
    (hrem : 0 ≤ rem) (hL : ∀ p ∈ L, 0 ≤ p.2) :
    listCover (trimListVertex u L rem) u = min rem (listCover L u) := by
  induction L generalizing rem with
  | nil =>
    simp [trimListVertex, listCover, hrem]
  | cons hd tl ih =>
    rcases hd with ⟨S, w⟩
    have hw : 0 ≤ w := hL (S, w) (by simp)
    have htl : ∀ p ∈ tl, 0 ≤ p.2 := fun p hp => hL p (by simp [hp])
    have htl_nonneg : 0 ≤ listCover tl u := by
      unfold listCover
      exact List.sum_nonneg (by
        intro q hq
        rw [List.mem_map] at hq
        obtain ⟨p, hp, rfl⟩ := hq
        split_ifs
        · exact htl p hp
        · exact le_rfl)
    simp only [trimListVertex]
    split_ifs with hu hle hpos
    · have hih := ih (rem - w) (by linarith) htl
      simp only [listCover, List.map_cons, List.sum_cons, hu, ↓reduceIte]
      rw [← listCover, ← listCover, hih]
      rcases le_total (rem - w) (listCover tl u) with h | h
      · rw [min_eq_left h, min_eq_left (by linarith)]; ring
      · rw [min_eq_right h, min_eq_right (by linarith)]
    · have hih := ih 0 le_rfl htl
      simp only [listCover, List.map_cons, List.sum_cons, hu, ↓reduceIte, Finset.notMem_erase,
        zero_add]
      rw [← listCover, ← listCover, hih, min_eq_left htl_nonneg, min_eq_left (by linarith)]
      ring
    · have hrem0 : rem = 0 := by linarith
      subst hrem0
      have hih := ih 0 le_rfl htl
      simp only [listCover, List.map_cons, List.sum_cons, hu, ↓reduceIte, Finset.notMem_erase,
        zero_add]
      rw [← listCover, ← listCover, hih, min_eq_left htl_nonneg, min_eq_left (by linarith)]
    · have hih := ih rem hrem htl
      simp only [listCover, List.map_cons, List.sum_cons, hu, ↓reduceIte, zero_add]
      rw [← listCover, ← listCover, hih]

theorem listCover_add_disjoint_ge {N : Finset V} (L : List (Finset V × ℚ))
    (hL : ∀ p ∈ L, 0 ≤ p.2) :
    listTotalWeight L ≤
      (L.map fun p => if Disjoint p.1 N then p.2 else 0).sum + ∑ u ∈ N, listCover L u := by
  induction L with
  | nil => simp [listTotalWeight, listCover]
  | cons hd tl ih =>
    rcases hd with ⟨S, w⟩
    have hw : 0 ≤ w := hL (S, w) (by simp)
    have htl : ∀ p ∈ tl, 0 ≤ p.2 := fun p hp => hL p (by simp [hp])
    have hstep : w ≤ (if Disjoint S N then w else 0) + ∑ u ∈ N, if u ∈ S then w else 0 := by
      by_cases hd_disj : Disjoint S N
      · simp only [hd_disj, ↓reduceIte]
        have hsum_nonneg : 0 ≤ ∑ u ∈ N, if u ∈ S then w else 0 :=
          Finset.sum_nonneg fun u _ => by split_ifs <;> linarith
        linarith
      · simp only [hd_disj, ↓reduceIte, zero_add]
        rw [Finset.not_disjoint_iff] at hd_disj
        obtain ⟨u₀, hu₀S, hu₀N⟩ := hd_disj
        have hnonneg : ∀ u ∈ N, (0 : ℚ) ≤ if u ∈ S then w else 0 := fun u _ => by
          by_cases hu : u ∈ S <;> simp [hu, hw]
        have hle := Finset.single_le_sum hnonneg hu₀N
        simpa [hu₀S] using hle
    have hsum_split :
        ∑ u ∈ N, listCover ((S, w) :: tl) u =
          (∑ u ∈ N, if u ∈ S then w else 0) + ∑ u ∈ N, listCover tl u := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun u _ => ?_
      simp [listCover]
    have hih := ih htl
    simp only [listTotalWeight, List.map_cons, List.sum_cons] at hih ⊢
    rw [hsum_split]
    linarith

/-- **Lemma 2.2 (Degree-2 Deletion Invariance Above 3):**
Let `G` be a finite simple graph containing a vertex `v₀` with `deg_G(v₀) ≤ 2`.
If `G - v₀` (`G.induce {v | v ≠ v₀}`) admits a fractional coloring of weight `W`, then `G`
admits a fractional coloring of weight `max 3 W`. -/
theorem degree_two_deletion_invariance [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v₀ : V)
    (hdeg : G.degree v₀ ≤ 2)
    (fc : FractionalColoring (G.induce {v : V | v ≠ v₀})) :
    ∃ fc' : FractionalColoring G, fc'.totalWeight = max 3 fc.totalWeight := by
  let liftSet : Finset {v : V // v ≠ v₀} → Finset V :=
    fun I => I.map ⟨Subtype.val, Subtype.val_injective⟩
  let baseList : List (Finset V × ℚ) :=
    (∅, max 3 fc.totalWeight - fc.totalWeight) ::
      (List.finRange fc.numSets).map fun i => (liftSet (fc.sets i), fc.weight i)
  have hbase_nonneg : ∀ p ∈ baseList, 0 ≤ p.2 := by
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hp'
    · exact sub_nonneg.mpr (le_max_right 3 fc.totalWeight)
    · rw [List.mem_map] at hp'
      obtain ⟨i, _, rfl⟩ := hp'
      exact fc.nonneg i
  have hbase_indep : ∀ p ∈ baseList, IsIndepSet G p.1 := by
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hp'
    · exact IsIndepSet.empty G
    · rw [List.mem_map] at hp'
      obtain ⟨i, _, rfl⟩ := hp'
      intro u hu v hv hadj
      rw [Finset.mem_map] at hu hv
      obtain ⟨u', hu', rfl⟩ := hu
      obtain ⟨v', hv', rfl⟩ := hv
      exact fc.indep i hu' hv' hadj
  have hbase_tot : listTotalWeight baseList = max 3 fc.totalWeight := by
    simp only [baseList, listTotalWeight, List.map_cons, List.sum_cons, List.map_map]
    have hsum : (List.map (Prod.snd ∘ fun i => (liftSet (fc.sets i), fc.weight i))
        (List.finRange fc.numSets)).sum = fc.totalWeight := by
      simp only [Function.comp_def]
      rw [← Fin.sum_univ_def]
      rfl
    rw [hsum]
    ring
  have hbase_cover : ∀ x : V, x ≠ v₀ → 1 ≤ listCover baseList x := by
    intro x hx
    simp only [baseList, listCover, List.map_cons, List.sum_cons, Finset.notMem_empty,
      ↓reduceIte, zero_add, List.map_map]
    have hcov := fc.covers ⟨x, hx⟩
    have heq :
        (List.map ((fun p : Finset V × ℚ => if x ∈ p.1 then p.2 else 0) ∘
          fun i => (liftSet (fc.sets i), fc.weight i)) (List.finRange fc.numSets)).sum
        = ∑ i : Fin fc.numSets, if (⟨x, hx⟩ : {v : V // v ≠ v₀}) ∈ fc.sets i then fc.weight i else 0 := by
      rw [Fin.sum_univ_def]
      congr 1
      refine List.map_congr_left fun i _ => ?_
      simp only [Function.comp_def, liftSet, Finset.mem_map, Function.Embedding.coeFn_mk]
      have hiff : (∃ a ∈ fc.sets i, a.val = x) ↔ (⟨x, hx⟩ : {v : V // v ≠ v₀}) ∈ fc.sets i := by
        constructor
        · rintro ⟨⟨a, ha⟩, hmem, rfl⟩; exact hmem
        · intro hmem; exact ⟨⟨x, hx⟩, hmem, rfl⟩
      exact if_congr hiff rfl rfl
    rw [heq]
    exact hcov
  let N : Finset V := G.neighborFinset v₀
  have hN_card : N.card ≤ 2 := by simpa [N, SimpleGraph.card_neighborFinset_eq_degree] using hdeg
  have hN_ne : ∀ u ∈ N, u ≠ v₀ := fun u hu h =>
    G.loopless.irrefl v₀ (h ▸ (SimpleGraph.mem_neighborFinset G v₀ u).mp hu)
  have htrim_all : ∃ L : List (Finset V × ℚ),
      (∀ p ∈ L, 0 ≤ p.2) ∧
      (∀ p ∈ L, IsIndepSet G p.1) ∧
      listTotalWeight L = max 3 fc.totalWeight ∧
      (∀ x : V, x ≠ v₀ → 1 ≤ listCover L x) ∧
      (∀ u ∈ N, listCover L u = 1) := by
    suffices ∀ (S : Finset V), (∀ u ∈ S, u ≠ v₀) →
        ∃ L : List (Finset V × ℚ),
          (∀ p ∈ L, 0 ≤ p.2) ∧
          (∀ p ∈ L, IsIndepSet G p.1) ∧
          listTotalWeight L = max 3 fc.totalWeight ∧
          (∀ x : V, x ≠ v₀ → 1 ≤ listCover L x) ∧
          (∀ u ∈ S, listCover L u = 1) by
      exact this N hN_ne
    intro S
    induction S using Finset.induction_on with
    | empty =>
      intro _
      exact ⟨baseList, hbase_nonneg, hbase_indep, hbase_tot, hbase_cover, fun _ h => absurd h (notMem_empty _)⟩
    | @insert a s ha ih =>
      intro hne
      obtain ⟨L, hLn, hLi, hLt, hLc, hLs⟩ := ih (fun u hu => hne u (mem_insert_of_mem hu))
      refine ⟨trimListVertex a L 1,
        trimListVertex_nonneg a L 1 zero_le_one hLn,
        trimListVertex_indep G a L 1 hLi,
        (trimListVertex_totalWeight a L 1).trans hLt,
        ?_, ?_⟩
      · intro x hx
        by_cases hxa : x = a
        · subst hxa
          rw [trimListVertex_cover_self x L 1 zero_le_one hLn, min_eq_left (hLc x hx)]
        · rw [trimListVertex_cover_ne a x hxa L 1]
          exact hLc x hx
      · intro u hu
        rcases mem_insert.mp hu with rfl | hus
        · rw [trimListVertex_cover_self u L 1 zero_le_one hLn,
            min_eq_left (hLc u (hne u (mem_insert_self u s)))]
        · have hua : u ≠ a := fun h => ha (h ▸ hus)
          rw [trimListVertex_cover_ne a u hua L 1]
          exact hLs u hus
  obtain ⟨L, hLn, hLi, hLt, hLc, hLN⟩ := htrim_all
  let L' : List (Finset V × ℚ) := L.map fun p => (if Disjoint p.1 N then insert v₀ p.1 else p.1, p.2)
  have hv₀_cov : 1 ≤ (L.map fun p => if Disjoint p.1 N then p.2 else 0).sum := by
    have hsplit := listCover_add_disjoint_ge (N := N) L hLn
    have hsumN : ∑ u ∈ N, listCover L u = (N.card : ℚ) := by
      rw [Finset.sum_congr rfl (fun u hu => hLN u hu), Finset.sum_const, nsmul_eq_mul, mul_one]
    have hN_q : (N.card : ℚ) ≤ 2 := by exact_mod_cast hN_card
    have hmax3 : (3 : ℚ) ≤ max 3 fc.totalWeight := le_max_left 3 fc.totalWeight
    linarith
  let fc' : FractionalColoring G := {
    numSets := L'.length
    sets := fun i => (L'.get i).1
    weight := fun i => (L'.get i).2
    nonneg := fun i => by
      have hmem : L'.get i ∈ L' := List.get_mem L' i
      rw [List.mem_map] at hmem
      obtain ⟨p, hp, hpeq⟩ := hmem
      rw [← hpeq]
      exact hLn p hp
    indep := fun i => by
      have hmem : L'.get i ∈ L' := List.get_mem L' i
      rw [List.mem_map] at hmem
      obtain ⟨p, hp, hpeq⟩ := hmem
      rw [← hpeq]
      dsimp only
      split_ifs with hdisj
      · intro u hu v hv hadj
        rcases mem_insert.mp hu with rfl | hu'
        · rcases mem_insert.mp hv with rfl | hv'
          · exact G.loopless.irrefl _ hadj
          · exact Finset.disjoint_left.mp hdisj hv' ((SimpleGraph.mem_neighborFinset G u v).mpr hadj)
        · rcases mem_insert.mp hv with rfl | hv'
          · exact Finset.disjoint_left.mp hdisj hu' ((SimpleGraph.mem_neighborFinset G v u).mpr hadj.symm)
          · exact hLi p hp hu' hv' hadj
      · exact hLi p hp
    covers := fun x => by
      have hsum_eq :
          (∑ i : Fin L'.length, if x ∈ (L'.get i).1 then (L'.get i).2 else 0) = listCover L' x :=
        sum_fin_get L' (fun p => if x ∈ p.1 then p.2 else 0)
      rw [hsum_eq]
      by_cases hxv : x = v₀
      · subst hxv
        have hle : (L.map fun p => if Disjoint p.1 N then p.2 else 0).sum ≤ listCover L' x := by
          simp only [L', listCover, List.map_map]
          refine list_map_sum_le L _ _ fun p hp => ?_
          dsimp only [Function.comp_def]
          split_ifs with h1 h2
          · exact le_rfl
          · exact absurd (mem_insert_self x p.1) h2
          · exact hLn p hp
          · exact le_rfl
        linarith
      · have hcov_eq : listCover L' x = listCover L x := by
          simp only [L', listCover, List.map_map]
          congr 1
          refine List.map_congr_left fun p _ => ?_
          dsimp only [Function.comp_def]
          by_cases hdisj : Disjoint p.1 N
          · simp [hdisj, hxv]
          · simp [hdisj]
        rw [hcov_eq]
        exact hLc x hxv
  }
  refine ⟨fc', ?_⟩
  have htot : fc'.totalWeight = listTotalWeight L' :=
    sum_fin_get L' Prod.snd
  rw [htot]
  have hL'_tot : listTotalWeight L' = listTotalWeight L := by
    simp [L', listTotalWeight, List.map_map, Function.comp_def]
  rw [hL'_tot, hLt]

end DegreeTwoDeletion

/-! ## 4. Subgroup-Coset Homomorphism Lifting -/

section CosetLift

/-- Given an additive subgroup `S ≤ A` and an additive homomorphism `φ : S →+ H`, there exists
a global map `Φ : A → H` whose difference on any `S`-related pair `x - y ∈ S` equals `φ(x - y)`.
This yields a global coloring if every unit displacement lies in the subgroup and has nonzero
image, or a graph homomorphism if each such displacement maps to a target edge step. -/
theorem exists_coset_shift_map {A H : Type*} [AddCommGroup A] [AddCommGroup H]
    (S : AddSubgroup A) (φ : S →+ H) :
    ∃ Φ : A → H, ∀ (x y : A) (h : x - y ∈ S), Φ x - Φ y = φ ⟨x - y, h⟩ := by
  classical
  let q : A → A ⧸ S := QuotientAddGroup.mk
  have hrep : ∀ x : A, x - (q x).out ∈ S := by
    intro x
    have hmk : (q x : A ⧸ S) = QuotientAddGroup.mk (q x).out := (Quotient.out_eq (q x)).symm
    have hrel := QuotientAddGroup.eq.mp hmk
    have hneg := S.neg_mem hrel
    simpa [sub_eq_add_neg, add_comm] using hneg
  refine ⟨fun x => φ ⟨x - (q x).out, hrep x⟩, ?_⟩
  intro x y hxy
  have hq : q x = q y := by
    change QuotientAddGroup.mk x = QuotientAddGroup.mk y
    rw [QuotientAddGroup.eq]
    have hneg := S.neg_mem hxy
    simpa [sub_eq_add_neg, add_comm] using hneg
  rw [← map_sub]
  congr 1
  apply Subtype.ext
  change (x - (q x).out) - (y - (q y).out) = x - y
  rw [hq]
  abel

end CosetLift

/-! ## 5. Exact Unit-Distance Embeddings Over Commutative Rings -/

section UnitDistance

/-- Exact algebraic squared Euclidean distance `(p.1 - q.1)^2 + (p.2 - q.2)^2` over any `CommRing`. -/
def sqDist {K : Type*} [CommRing K] (p q : K × K) : K :=
  (p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2

theorem sqDist_comm {K : Type*} [CommRing K] (p q : K × K) : sqDist p q = sqDist q p := by
  unfold sqDist; ring

theorem sqDist_self {K : Type*} [CommRing K] (p : K × K) : sqDist p p = 0 := by
  unfold sqDist; ring

theorem sqDist_translate {K : Type*} [CommRing K] (p q t : K × K) :
    sqDist (p.1 + t.1, p.2 + t.2) (q.1 + t.1, q.2 + t.2) = sqDist p q := by
  unfold sqDist; ring

theorem sqDist_map {K L : Type*} [CommRing K] [CommRing L] (φ : K →+* L) (p q : K × K) :
    sqDist (φ p.1, φ p.2) (φ q.1, φ q.2) = φ (sqDist p q) := by
  simp [sqDist]

/-- A unit-distance embedding of `G` into `K × K`: injective vertex placement mapping every edge
of `G` to squared Euclidean distance `1`. -/
def IsUnitDistanceEmbedding {V K : Type*} [CommRing K]
    (G : SimpleGraph V) (pts : V → K × K) : Prop :=
  Function.Injective pts ∧ ∀ ⦃u v : V⦄, G.Adj u v → sqDist (pts u) (pts v) = 1

/-- An *induced* unit-distance embedding of `G` into `K × K`: injective placement where distinct
vertices are adjacent iff their squared Euclidean distance is `1`. -/
def IsInducedUnitDistanceEmbedding {V K : Type*} [CommRing K]
    (G : SimpleGraph V) (pts : V → K × K) : Prop :=
  Function.Injective pts ∧ ∀ ⦃u v : V⦄, u ≠ v → (G.Adj u v ↔ sqDist (pts u) (pts v) = 1)

theorem IsInducedUnitDistanceEmbedding.toUnitDistance {V K : Type*} [CommRing K]
    {G : SimpleGraph V} {pts : V → K × K}
    (h : IsInducedUnitDistanceEmbedding G pts) : IsUnitDistanceEmbedding G pts :=
  ⟨h.1, fun _ _ hadj => (h.2 (G.ne_of_adj hadj)).mp hadj⟩

theorem IsUnitDistanceEmbedding.map {V K L : Type*} [CommRing K] [CommRing L]
    {G : SimpleGraph V} {pts : V → K × K}
    (φ : K →+* L) (hφ : Function.Injective φ)
    (h : IsUnitDistanceEmbedding G pts) :
    IsUnitDistanceEmbedding G (fun v => (φ (pts v).1, φ (pts v).2)) := by
  refine ⟨?_, ?_⟩
  · intro u v huv
    apply h.1
    ext
    · exact hφ (congrArg Prod.fst huv)
    · exact hφ (congrArg Prod.snd huv)
  · intro u v hadj
    rw [sqDist_map, h.2 hadj, map_one]

theorem IsInducedUnitDistanceEmbedding.map {V K L : Type*} [CommRing K] [CommRing L]
    {G : SimpleGraph V} {pts : V → K × K}
    (φ : K →+* L) (hφ : Function.Injective φ)
    (h : IsInducedUnitDistanceEmbedding G pts) :
    IsInducedUnitDistanceEmbedding G (fun v => (φ (pts v).1, φ (pts v).2)) := by
  refine ⟨?_, ?_⟩
  · intro u v huv
    apply h.1
    ext
    · exact hφ (congrArg Prod.fst huv)
    · exact hφ (congrArg Prod.snd huv)
  · intro u v huv
    rw [sqDist_map, h.2 huv]
    constructor
    · intro hd; rw [hd, map_one]
    · intro hd; exact hφ (hd.trans (map_one φ).symm)

/-! ## 6. Concrete Finite Graph Builder from Edge Lists -/

/-- Boolean adjacency predicate from an undirected edge list `List (Nat × Nat)`. -/
def edgeListAdjBool (edges : List (Nat × Nat)) (u v : Nat) : Bool :=
  if u == v then false
  else edges.any fun e => (e.1 == u && e.2 == v) || (e.1 == v && e.2 == u)

theorem edgeListAdjBool_irrefl (edges : List (Nat × Nat)) (u : Nat) :
    edgeListAdjBool edges u u = false := by
  simp [edgeListAdjBool]

theorem edgeListAdjBool_symm (edges : List (Nat × Nat)) (u v : Nat) :
    edgeListAdjBool edges u v = edgeListAdjBool edges v u := by
  unfold edgeListAdjBool
  by_cases h : u = v
  · subst h; simp
  · have h1 : (u == v) = false := beq_false_of_ne h
    have h2 : (v == u) = false := beq_false_of_ne (Ne.symm h)
    rw [h1, h2]
    simp only [Bool.false_eq_true, ↓reduceIte]
    induction edges with
    | nil => rfl
    | cons e es ih =>
      simp only [List.any_cons, ih]
      congr 1
      cases e.1 == u <;> cases e.2 == v <;> cases e.1 == v <;> cases e.2 == u <;> rfl

/-- Construct a Mathlib `SimpleGraph (Fin n)` from an explicit list of undirected edges. -/
def graphOfEdgeList (n : ℕ) (edges : List (Nat × Nat)) : SimpleGraph (Fin n) where
  Adj u v := edgeListAdjBool edges u.val v.val = true
  symm := ⟨fun u v h => by rwa [edgeListAdjBool_symm]⟩
  loopless := ⟨fun u h => by rw [edgeListAdjBool_irrefl] at h; exact Bool.false_ne_true h⟩

instance instDecidableRelGraphOfEdgeList (n : ℕ) (edges : List (Nat × Nat)) :
    DecidableRel (graphOfEdgeList n edges).Adj :=
  fun u v => inferInstanceAs (Decidable (edgeListAdjBool edges u.val v.val = true))

end UnitDistance

/-! ## 7. Pure-Kernel Primal Fractional Coloring Certificate Checker -/

section PrimalCertificate

/-- Check that every element of a `List Nat` is `< n`. -/
def listAllBelow (n : ℕ) (L : List Nat) : Bool :=
  L.all fun u => decide (u < n)

def listIsIndepBool (adj : Nat → Nat → Bool) : List Nat → Bool
  | [] => true
  | u :: rest => (rest.all fun v => !adj u v) && listIsIndepBool adj rest

def listCoverSum (sets : List (List Nat × Nat)) (v : Nat) : Nat :=
  (sets.map fun p => if p.1.contains v then p.2 else 0).sum

def checkPrimalCert (n : ℕ) (adj : Nat → Nat → Bool)
    (denom : Nat) (sets : List (List Nat × Nat)) : Bool :=
  decide (0 < denom) &&
  (sets.all fun p => listAllBelow n p.1 && listIsIndepBool adj p.1) &&
  ((List.range n).all fun v => decide (denom ≤ listCoverSum sets v))

theorem listIsIndepBool_sound {n : ℕ} {G : SimpleGraph (Fin n)} (adj : Nat → Nat → Bool)
    (hadj : ∀ (u v : Fin n), adj u.val v.val = true ↔ G.Adj u v)
    (L : List Nat) (hL : listIsIndepBool adj L = true) :
    ∀ u v : Fin n, u.val ∈ L → v.val ∈ L → ¬ G.Adj u v := by
  induction L with
  | nil => intro _ _ hu; exact absurd hu List.not_mem_nil
  | cons a rest ih =>
    simp only [listIsIndepBool, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true'] at hL
    intro u v hu hv hG
    rcases List.mem_cons.mp hu with hua | hurest
    · rcases List.mem_cons.mp hv with hva | hvrest
      · exact G.loopless.irrefl u (by
          have : u = v := Fin.ext (hua.trans hva.symm)
          rwa [← this] at hG)
      · have hfalse := hL.1 v.val hvrest
        rw [← hua] at hfalse
        have htrue := (hadj u v).mpr hG
        rw [hfalse] at htrue
        exact Bool.false_ne_true htrue
    · rcases List.mem_cons.mp hv with hva | hvrest
      · have hfalse := hL.1 u.val hurest
        rw [← hva] at hfalse
        have htrue := (hadj v u).mpr hG.symm
        rw [hfalse] at htrue
        exact Bool.false_ne_true htrue
      · exact ih hL.2 u v hurest hvrest hG

/-- Turn a verified primal certificate with natural-number numerators and a positive natural denominator into an exact Mathlib
`FractionalColoring G` of total weight `(∑ p ∈ sets, p.2) / denom`. -/
def fractionalColoringOfCert {n : ℕ} {G : SimpleGraph (Fin n)} (adj : Nat → Nat → Bool)
    (hadj : ∀ (u v : Fin n), adj u.val v.val = true ↔ G.Adj u v)
    (denom : Nat) (sets : List (List Nat × Nat))
    (hcheck : checkPrimalCert n adj denom sets = true) :
    FractionalColoring G := by
  have hcheck' := hcheck
  simp only [checkPrimalCert, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hcheck'
  rcases hcheck' with ⟨⟨hden, hsets⟩, hcov⟩
  refine {
    numSets := sets.length
    sets := fun i => Finset.univ.filter fun v : Fin n => (sets.get i).1.contains v.val
    weight := fun i => ((sets.get i).2 : ℚ) / (denom : ℚ)
    nonneg := fun i => by positivity
    indep := fun i => by
      have hmem := hsets (sets.get i) (List.get_mem sets i)
      intro u hu v hv
      rw [mem_filter] at hu hv
      have hu' : u.val ∈ (sets.get i).1 := by simpa [List.elem_eq_mem] using hu.2
      have hv' : v.val ∈ (sets.get i).1 := by simpa [List.elem_eq_mem] using hv.2
      exact listIsIndepBool_sound adj hadj _ hmem.2 u v hu' hv'
    covers := fun v => by
      have hden_pos : (0 : ℚ) < (denom : ℚ) := by exact_mod_cast hden
      have hv_nat : denom ≤ listCoverSum sets v.val := hcov v.val (List.mem_range.mpr v.isLt)
      have hsum_eq :
          (∑ i : Fin sets.length,
            if v ∈ Finset.univ.filter (fun u : Fin n => (sets.get i).1.contains u.val)
            then ((sets.get i).2 : ℚ) / (denom : ℚ) else 0)
          = ((listCoverSum sets v.val : ℕ) : ℚ) / (denom : ℚ) := by
        rw [sum_fin_get sets (fun p =>
          if v ∈ Finset.univ.filter (fun u : Fin n => p.1.contains u.val)
          then (p.2 : ℚ) / (denom : ℚ) else 0), listCoverSum]
        have hstep : ∀ L : List (List Nat × Nat),
            (L.map fun p => if v ∈ Finset.univ.filter (fun u : Fin n => p.1.contains u.val)
              then (p.2 : ℚ) / (denom : ℚ) else 0).sum
            = (((L.map fun p => if p.1.contains v.val then p.2 else 0).sum : ℕ) : ℚ) / (denom : ℚ) := by
          intro L
          induction L with
          | nil => simp
          | cons hd tl ih =>
            rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, Nat.cast_add, add_div, ih]
            by_cases hc : v.val ∈ hd.1 <;> simp [hc]
        exact hstep sets
      rw [hsum_eq, le_div_iff₀ hden_pos, one_mul]
      exact_mod_cast hv_nat
  }

theorem fractionalColoringOfCert_totalWeight {n : ℕ} {G : SimpleGraph (Fin n)}
    (adj : Nat → Nat → Bool)
    (hadj : ∀ (u v : Fin n), adj u.val v.val = true ↔ G.Adj u v)
    (denom : Nat) (sets : List (List Nat × Nat))
    (hcheck : checkPrimalCert n adj denom sets = true) :
    (fractionalColoringOfCert adj hadj denom sets hcheck).totalWeight =
      (((sets.map Prod.snd).sum : ℕ) : ℚ) / (denom : ℚ) := by
  change ∑ i : Fin sets.length, ((sets.get i).2 : ℚ) / (denom : ℚ) = _
  rw [sum_fin_get sets (fun p : List Nat × Nat => (p.2 : ℚ) / (denom : ℚ))]
  clear hcheck
  induction sets with
  | nil => simp
  | cons hd tl ih =>
    rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, Nat.cast_add, add_div, ih]

end PrimalCertificate

/-! ## 8. Pure-Kernel Dual Weighted-Alpha Certificate Tree (`IndepBoundTree`) -/

section DualCertificate

/-- Weighted elementary subgraph upper bound item for independent sets:
- `singleton c u`: `w ≤ c` on `{u}`
- `edge c u v`: `w ≤ c` on `{u, v}` (requires `u ~ v`)
- `tri c u v w`: `w ≤ c` on `{u, v, w}` (requires `u ~ v`, `u ~ w`, `v ~ w`)
- `c5 c a b c' d e`: `w ≤ 2 * c` on a 5-cycle `a ~ b ~ c' ~ d ~ e ~ a` (requires 5 distinct vertices) -/
inductive CoverItem where
  | singleton (c u : Nat) : CoverItem
  | edge (c u v : Nat) : CoverItem
  | tri (c u v w : Nat) : CoverItem
  | c5 (c a b c' d e : Nat) : CoverItem

/-- Validity check of a `CoverItem` against a boolean adjacency oracle `adj`. -/
def CoverItem.valid (adj : Nat → Nat → Bool) : CoverItem → Bool
  | .singleton _ _ => true
  | .edge _ u v => adj u v
  | .tri _ u v w => adj u v && adj u w && adj v w
  | .c5 _ a b c d e =>
      (a != b) && (a != c) && (a != d) && (a != e) &&
      (b != c) && (b != d) && (b != e) &&
      (c != d) && (c != e) && (d != e) &&
      adj a b && adj b c && adj c d && adj d e && adj e a

/-- Upper bound contributed by a `CoverItem` to any independent set. -/
def CoverItem.bound : CoverItem → Nat
  | .singleton c _ => c
  | .edge c _ _ => c
  | .tri c _ _ _ => c
  | .c5 c _ _ _ _ _ => 2 * c

/-- Coverage weight contributed by a `CoverItem` to vertex `x`. -/
def CoverItem.cover (x : Nat) : CoverItem → Nat
  | .singleton c u => if x == u then c else 0
  | .edge c u v => if x == u || x == v then c else 0
  | .tri c u v w => if x == u || x == v || x == w then c else 0
  | .c5 c a b d e f => if x == a || x == b || x == d || x == e || x == f then c else 0

/-- Pure-kernel branch-and-bound proof tree certifying `∑_{v ∈ I} w(v) ≤ budget` for every
independent set `I` inside the active candidate set. -/
inductive IndepBoundTree where
  | cover (denom : Nat) (items : List CoverItem) : IndepBoundTree
  | branch (v : Nat) (withV : IndepBoundTree) (withoutV : IndepBoundTree) : IndepBoundTree

/-- Check a single `IndepBoundTree` node against `adj`, vertex weights `w`, active candidates `cand`,
and natural-number upper bound `budget`. -/
def checkIndepBound (adj : Nat → Nat → Bool) (w : Nat → Nat) :
    List Nat → Nat → IndepBoundTree → Bool
  | cand, budget, .cover denom items =>
      decide (0 < denom) &&
      items.all (CoverItem.valid adj) &&
      cand.all (fun v => decide (denom * w v ≤ (items.map (CoverItem.cover v)).sum)) &&
      decide ((items.map CoverItem.bound).sum < denom * (budget + 1))
  | cand, budget, .branch v withV withoutV =>
      decide (w v ≤ budget) &&
      checkIndepBound adj w (cand.filter fun u => u != v && !adj v u) (budget - w v) withV &&
      checkIndepBound adj w (cand.filter fun u => u != v) budget withoutV

theorem coverItem_sum_le_bound {n : ℕ} {G : SimpleGraph (Fin n)} (adj : Nat → Nat → Bool)
    (hadj : ∀ (u v : Fin n), adj u.val v.val = true ↔ G.Adj u v)
    (item : CoverItem) (hvalid : item.valid adj = true)
    (I : Finset (Fin n)) (hI : IsIndepSet G I) :
    ∑ x ∈ I, item.cover x.val ≤ item.bound := by
  have hAdjNat : ∀ (u v : Fin n), adj u.val v.val = true → ¬ (u ∈ I ∧ v ∈ I) := by
    intro u v h ⟨hu, hv⟩
    exact hI hu hv ((hadj u v).mp h)
  cases item with
  | singleton c u =>
    simp only [CoverItem.cover, CoverItem.bound]
    by_cases h : ∃ x ∈ I, x.val = u
    · obtain ⟨x₀, hx₀I, hx₀u⟩ := h
      have hsum : (∑ x ∈ I, if (x.val == u) = true then c else 0) = c := by
        rw [Finset.sum_eq_single x₀]
        · simp [hx₀u]
        · intro y _ hy
          have hne : y.val ≠ u := fun h => hy (Fin.ext (h.trans hx₀u.symm))
          simp [hne]
        · intro hnot; exact absurd hx₀I hnot
      rw [hsum]
    · push Not at h
      have hsum : (∑ x ∈ I, if (x.val == u) = true then c else 0) = 0 :=
        Finset.sum_eq_zero fun x hx => by simp [h x hx]
      omega
  | edge c u v =>
    simp only [CoverItem.valid] at hvalid
    simp only [CoverItem.cover, CoverItem.bound]
    have hcard : (I.filter fun x : Fin n => (x.val == u || x.val == v) = true).card ≤ 1 := by
      rw [Finset.card_le_one]
      intro x hx y hy
      rw [mem_filter] at hx hy
      simp only [Bool.or_eq_true, beq_iff_eq] at hx hy
      rcases hx.2 with hxu | hxv <;> rcases hy.2 with hyu | hyv
      · exact Fin.ext (hxu.trans hyu.symm)
      · exfalso; exact hAdjNat x y (by rwa [hxu, hyv]) ⟨hx.1, hy.1⟩
      · exfalso; exact hAdjNat y x (by rwa [hyu, hxv]) ⟨hy.1, hx.1⟩
      · exact Fin.ext (hxv.trans hyv.symm)
    rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
    exact Nat.le_trans (Nat.mul_le_mul_right c hcard) (by omega)
  | tri c u v w =>
    simp only [CoverItem.valid, Bool.and_eq_true] at hvalid
    rcases hvalid with ⟨⟨huv, huw⟩, hvw⟩
    simp only [CoverItem.cover, CoverItem.bound]
    have hcard : (I.filter fun x : Fin n => ((x.val == u || x.val == v) || x.val == w) = true).card ≤ 1 := by
      rw [Finset.card_le_one]
      intro x hx y hy
      rw [mem_filter] at hx hy
      simp only [Bool.or_eq_true, beq_iff_eq] at hx hy
      rcases hx.2 with (hxu | hxv) | hxw <;> rcases hy.2 with (hyu | hyv) | hyw
      · exact Fin.ext (hxu.trans hyu.symm)
      · exfalso; exact hAdjNat x y (by rwa [hxu, hyv]) ⟨hx.1, hy.1⟩
      · exfalso; exact hAdjNat x y (by rwa [hxu, hyw]) ⟨hx.1, hy.1⟩
      · exfalso; exact hAdjNat y x (by rwa [hyu, hxv]) ⟨hy.1, hx.1⟩
      · exact Fin.ext (hxv.trans hyv.symm)
      · exfalso; exact hAdjNat x y (by rwa [hxv, hyw]) ⟨hx.1, hy.1⟩
      · exfalso; exact hAdjNat y x (by rwa [hyu, hxw]) ⟨hy.1, hx.1⟩
      · exfalso; exact hAdjNat y x (by rwa [hyv, hxw]) ⟨hy.1, hx.1⟩
      · exact Fin.ext (hxw.trans hyw.symm)
    rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
    exact Nat.le_trans (Nat.mul_le_mul_right c hcard) (by omega)
  | c5 c a b d e f =>
    simp only [CoverItem.valid, Bool.and_eq_true, bne_iff_ne] at hvalid
    rcases hvalid with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hab, hac⟩, had⟩, hae⟩, hbc⟩, hbd⟩, hbe⟩, hcd⟩, hce⟩, hde⟩,
      eab⟩, ebc⟩, ecd⟩, ede⟩, eea⟩
    simp only [CoverItem.cover, CoverItem.bound]
    let S := I.filter fun x : Fin n =>
      ((((x.val == a || x.val == b) || x.val == d) || x.val == e) || x.val == f) = true
    have hcard : S.card ≤ 2 := by
      let idx : Fin n → Fin 5 := fun x =>
        if x.val = a then 0
        else if x.val = b then 1
        else if x.val = d then 2
        else if x.val = e then 3
        else 4
      have hidx_val : ∀ x ∈ S,
          (idx x = 0 → x.val = a) ∧ (idx x = 1 → x.val = b) ∧
          (idx x = 2 → x.val = d) ∧ (idx x = 3 → x.val = e) ∧ (idx x = 4 → x.val = f) := by
        intro x hx
        simp only [S, mem_filter, Bool.or_eq_true, beq_iff_eq] at hx
        refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · intro h; simp only [idx] at h; split_ifs at h <;> omega
        · intro h; simp only [idx] at h; split_ifs at h <;> omega
        · intro h; simp only [idx] at h; split_ifs at h <;> omega
        · intro h; simp only [idx] at h; split_ifs at h <;> omega
        · intro h; simp only [idx] at h; split_ifs at h <;>
            rcases hx.2 with (((h' | h') | h') | h') | h' <;> omega
      have hidx_inj : Set.InjOn idx (S : Set (Fin n)) := by
        intro x hx y hy hxy
        have hxv := hidx_val x (mem_coe.mp hx)
        have hyv := hidx_val y (mem_coe.mp hy)
        apply Fin.ext
        generalize hk : idx x = k
        have hky : idx y = k := hxy.symm.trans hk
        fin_cases k
        · exact (hxv.1 hk).trans (hyv.1 hky).symm
        · exact (hxv.2.1 hk).trans (hyv.2.1 hky).symm
        · exact (hxv.2.2.1 hk).trans (hyv.2.2.1 hky).symm
        · exact (hxv.2.2.2.1 hk).trans (hyv.2.2.2.1 hky).symm
        · exact (hxv.2.2.2.2 hk).trans (hyv.2.2.2.2 hky).symm
      let T : Finset (Fin 5) := S.image idx
      have hTcard : T.card = S.card := Finset.card_image_of_injOn hidx_inj
      have hno01 : ¬ ((0 : Fin 5) ∈ T ∧ (1 : Fin 5) ∈ T) := by
        rintro ⟨h0, h1⟩
        obtain ⟨x, hxS, hx0⟩ := Finset.mem_image.mp h0
        obtain ⟨y, hyS, hy1⟩ := Finset.mem_image.mp h1
        exact hAdjNat x y (by rw [(hidx_val x hxS).1 hx0, (hidx_val y hyS).2.1 hy1]; exact eab)
          ⟨(mem_filter.mp hxS).1, (mem_filter.mp hyS).1⟩
      have hno12 : ¬ ((1 : Fin 5) ∈ T ∧ (2 : Fin 5) ∈ T) := by
        rintro ⟨h1, h2⟩
        obtain ⟨x, hxS, hx1⟩ := Finset.mem_image.mp h1
        obtain ⟨y, hyS, hy2⟩ := Finset.mem_image.mp h2
        exact hAdjNat x y (by rw [(hidx_val x hxS).2.1 hx1, (hidx_val y hyS).2.2.1 hy2]; exact ebc)
          ⟨(mem_filter.mp hxS).1, (mem_filter.mp hyS).1⟩
      have hno23 : ¬ ((2 : Fin 5) ∈ T ∧ (3 : Fin 5) ∈ T) := by
        rintro ⟨h2, h3⟩
        obtain ⟨x, hxS, hx2⟩ := Finset.mem_image.mp h2
        obtain ⟨y, hyS, hy3⟩ := Finset.mem_image.mp h3
        exact hAdjNat x y (by rw [(hidx_val x hxS).2.2.1 hx2, (hidx_val y hyS).2.2.2.1 hy3]; exact ecd)
          ⟨(mem_filter.mp hxS).1, (mem_filter.mp hyS).1⟩
      have hno34 : ¬ ((3 : Fin 5) ∈ T ∧ (4 : Fin 5) ∈ T) := by
        rintro ⟨h3, h4⟩
        obtain ⟨x, hxS, hx3⟩ := Finset.mem_image.mp h3
        obtain ⟨y, hyS, hy4⟩ := Finset.mem_image.mp h4
        exact hAdjNat x y (by rw [(hidx_val x hxS).2.2.2.1 hx3, (hidx_val y hyS).2.2.2.2 hy4]; exact ede)
          ⟨(mem_filter.mp hxS).1, (mem_filter.mp hyS).1⟩
      have hno40 : ¬ ((4 : Fin 5) ∈ T ∧ (0 : Fin 5) ∈ T) := by
        rintro ⟨h4, h0⟩
        obtain ⟨x, hxS, hx4⟩ := Finset.mem_image.mp h4
        obtain ⟨y, hyS, hy0⟩ := Finset.mem_image.mp h0
        exact hAdjNat x y (by rw [(hidx_val x hxS).2.2.2.2 hx4, (hidx_val y hyS).1 hy0]; exact eea)
          ⟨(mem_filter.mp hxS).1, (mem_filter.mp hyS).1⟩
      rw [← hTcard]
      have hfin5 : T.card = ∑ i : Fin 5, if i ∈ T then 1 else 0 := by
        simp
      rw [hfin5, Fin.sum_univ_five]
      have hp01 : (if (0 : Fin 5) ∈ T then 1 else 0) + (if (1 : Fin 5) ∈ T then 1 else 0) ≤ 1 := by
        split_ifs with h0 h1
        · exact absurd ⟨h0, h1⟩ hno01
        · omega
        · omega
        · omega
      have hp12 : (if (1 : Fin 5) ∈ T then 1 else 0) + (if (2 : Fin 5) ∈ T then 1 else 0) ≤ 1 := by
        split_ifs with h1 h2
        · exact absurd ⟨h1, h2⟩ hno12
        · omega
        · omega
        · omega
      have hp23 : (if (2 : Fin 5) ∈ T then 1 else 0) + (if (3 : Fin 5) ∈ T then 1 else 0) ≤ 1 := by
        split_ifs with h2 h3
        · exact absurd ⟨h2, h3⟩ hno23
        · omega
        · omega
        · omega
      have hp34 : (if (3 : Fin 5) ∈ T then 1 else 0) + (if (4 : Fin 5) ∈ T then 1 else 0) ≤ 1 := by
        split_ifs with h3 h4
        · exact absurd ⟨h3, h4⟩ hno34
        · omega
        · omega
        · omega
      have hp40 : (if (4 : Fin 5) ∈ T then 1 else 0) + (if (0 : Fin 5) ∈ T then 1 else 0) ≤ 1 := by
        split_ifs with h4 h0
        · exact absurd ⟨h4, h0⟩ hno40
        · omega
        · omega
        · omega
      omega
    rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
    exact Nat.mul_le_mul_right c hcard

/-- **Soundness of `checkIndepBound`:** if `adj` agrees with `G` on `Fin n`, a verified tree certifies
`∑ v ∈ I, w v.val ≤ budget` for every independent set `I` contained in `cand`. -/
theorem checkIndepBound_sound {n : ℕ} {G : SimpleGraph (Fin n)} (adj : Nat → Nat → Bool)
    (hadj : ∀ (u v : Fin n), adj u.val v.val = true ↔ G.Adj u v)
    (w : Nat → Nat) (tree : IndepBoundTree) :
    ∀ (cand : List Nat) (budget : Nat),
      checkIndepBound adj w cand budget tree = true →
      ∀ I : Finset (Fin n), IsIndepSet G I → (∀ x ∈ I, x.val ∈ cand) →
      ∑ x ∈ I, w x.val ≤ budget := by
  induction tree with
  | cover denom items =>
    intro cand budget hcheck I hI hsub
    simp only [checkIndepBound, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hcheck
    rcases hcheck with ⟨⟨⟨hden, hvalid⟩, hcov⟩, hlt⟩
    have hmul : denom * ∑ x ∈ I, w x.val ≤ (items.map CoverItem.bound).sum := by
      calc denom * ∑ x ∈ I, w x.val
          = ∑ x ∈ I, denom * w x.val := Finset.mul_sum I _ denom
        _ ≤ ∑ x ∈ I, (items.map (CoverItem.cover x.val)).sum :=
            Finset.sum_le_sum fun x hx => hcov x.val (hsub x hx)
        _ = (items.map fun item => ∑ x ∈ I, item.cover x.val).sum := by
            clear hvalid hcov hlt hden hsub
            induction items with
            | nil => simp
            | cons hd tl ih =>
              simp only [List.map_cons, List.sum_cons]
              rw [Finset.sum_add_distrib, ih]
        _ ≤ (items.map CoverItem.bound).sum := by
            clear hcov hlt hden hsub
            induction items with
            | nil => simp
            | cons hd tl ih =>
              simp only [List.map_cons, List.sum_cons]
              have h1 := coverItem_sum_le_bound adj hadj hd (hvalid hd (by simp)) I hI
              have h2 := ih (fun it hit => hvalid it (by simp [hit]))
              omega
    have hlt2 : denom * ∑ x ∈ I, w x.val < denom * (budget + 1) := lt_of_le_of_lt hmul hlt
    have hlt3 : ∑ x ∈ I, w x.val < budget + 1 := Nat.lt_of_mul_lt_mul_left hlt2
    omega
  | branch v withV withoutV ihWith ihWithout =>
    intro cand budget hcheck I hI hsub
    simp only [checkIndepBound, Bool.and_eq_true, decide_eq_true_eq] at hcheck
    rcases hcheck with ⟨⟨hwb, hWith⟩, hWithout⟩
    by_cases hv : ∃ x ∈ I, x.val = v
    · obtain ⟨x₀, hx₀I, hx₀v⟩ := hv
      have herase_sub : ∀ x ∈ I.erase x₀, x.val ∈ cand.filter (fun u => u != v && !adj v u) := by
        intro x hx
        rw [mem_erase] at hx
        rw [List.mem_filter]
        refine ⟨hsub x hx.2, ?_⟩
        simp only [Bool.and_eq_true, bne_iff_ne, Bool.not_eq_true']
        refine ⟨fun h => hx.1 (Fin.ext (h.trans hx₀v.symm)), ?_⟩
        cases hval : adj v x.val with
        | false => rfl
        | true =>
          exfalso
          rw [← hx₀v] at hval
          exact hI hx₀I hx.2 ((hadj x₀ x).mp hval)
      have hrec := ihWith _ _ hWith (I.erase x₀) (hI.subset (Finset.erase_subset x₀ I)) herase_sub
      have hsum_eq : ∑ x ∈ I, w x.val = w x₀.val + ∑ x ∈ I.erase x₀, w x.val :=
        (Finset.add_sum_erase I (fun x => w x.val) hx₀I).symm
      rw [hsum_eq, hx₀v]
      omega
    · push Not at hv
      have hsub' : ∀ x ∈ I, x.val ∈ cand.filter (fun u => u != v) := by
        intro x hx
        rw [List.mem_filter]
        exact ⟨hsub x hx, by simp [bne_iff_ne, hv x hx]⟩
      exact ihWithout _ _ hWithout I hI hsub'

/-- Turn a verified `IndepBoundTree` on `List.range n` with natural-number vertex weights `w` and
budget `αw > 0` into an exact Mathlib `FractionalClique G` of weight `(∑ v, w v) / αw`. -/
def fractionalCliqueOfTree {n : ℕ} {G : SimpleGraph (Fin n)} (adj : Nat → Nat → Bool)
    (hadj : ∀ (u v : Fin n), adj u.val v.val = true ↔ G.Adj u v)
    (w : Nat → Nat) (αw : Nat) (hα : 0 < αw) (tree : IndepBoundTree)
    (hcheck : checkIndepBound adj w (List.range n) αw tree = true) :
    FractionalClique G :=
  FractionalClique.ofWeightedAlpha
    (fun v : Fin n => (w v.val : ℚ))
    (fun _ => Nat.cast_nonneg _)
    (αw : ℚ)
    (by exact_mod_cast hα)
    (fun I hI => by
      have hnat : ∑ x ∈ I, w x.val ≤ αw :=
        checkIndepBound_sound adj hadj w tree (List.range n) αw hcheck I hI
          (fun x _ => List.mem_range.mpr x.isLt)
      exact_mod_cast hnat)

theorem fractionalCliqueOfTree_totalWeight {n : ℕ} {G : SimpleGraph (Fin n)}
    (adj : Nat → Nat → Bool)
    (hadj : ∀ (u v : Fin n), adj u.val v.val = true ↔ G.Adj u v)
    (w : Nat → Nat) (αw : Nat) (hα : 0 < αw) (tree : IndepBoundTree)
    (hcheck : checkIndepBound adj w (List.range n) αw tree = true) :
    (fractionalCliqueOfTree adj hadj w αw hα tree hcheck).totalWeight =
      ((∑ v : Fin n, w v.val : ℕ) : ℚ) / (αw : ℚ) := by
  simp only [fractionalCliqueOfTree, FractionalClique.ofWeightedAlpha_totalWeight, Nat.cast_sum]

end DualCertificate

end HadwigerNelson
