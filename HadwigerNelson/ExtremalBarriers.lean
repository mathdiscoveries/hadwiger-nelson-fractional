/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import HadwigerNelson.Basic
public import HadwigerNelson.AlgebraicUnitGraphs
public import HadwigerNelson.FractionalCertificates
public import Mathlib.Analysis.Real.Sqrt

public import Mathlib.Tactic.Tauto

/-!
# Extremal Barriers, Small-Order Spectrum `Φ(n)`, Two-Circle Obstruction, & Spindle Collapse

Pure-kernel Lean 4 formalization of **Theorem 2.1**, **Theorem 2.3**, **Theorem 3.1**, and
**Theorem 3.2** of the companion paper:

1. **Planar Euclidean UDG Geometry over `ℝ × ℝ`**:
   - `udg_k4_free` (`K₄`-freeness via 3×3 Gram determinant identity),
   - `udg_k23_free` (`K_{2,3}`-freeness via Lagrange identity),
   - `udg_w5_free` (`W₅`-freeness via zero-trig 6th-root-of-unity parity),
   - `rigid_diamond_reflection` (`d = b + c - a` for opposite tips of an equilateral diamond),
   - `unit_circle_midpoint` (distance-2 unit-circle tangency uniqueness),
   - `unit_circle_bipartite` and `unit_circle_same_color_unless_adj_or_antipodal` (`⟨ω⟩`-orbit
     2-coloring of `S(v, 1)`),
   - `triLattice_three_colorable` (proper 3-coloring of any isometric copy of `ℤ[1, ω₁]` in `ℝ²`).

2. **Theorem 2.1 — Small-Order Planar UDG Upper Bounds through Order 7 & Refutation of `G₈*`, `G₉*`**:
   - `three_colorable_of_k4_w5_free_le_six` (every `{K₄, W₅}`-free graph on `≤ 6` vertices is
     3-colorable),
   - `chi_f_le_seven_halves_of_k4_w5_free_seven` (averaging the 7 vertex-deleted 3-colorings
     proves `χ_f(G) ≤ 7/2` for every `{K₄, W₅}`-free 7-vertex graph),
   - Upper bounds `3` through order `6` and `7/2` at order `7`, attained at orders `3` and `7` by `C41`.
     The exact values at orders `1, 2` and the lower bounds by isolated points at orders `4, 5, 6, 8, 9` follow outside Lean.
   - Exact **`HasFractionalChromaticNumber G8Star 4`** + **`not_udg_G8Star`** and exact
     **`HasFractionalChromaticNumber G9Star (11 / 3)`** + **`not_udg_G9Star`** via
     `rigid_diamond_reflection`.

3. **Theorem 2.3 — Two-Circle Color-Class Size Obstruction over `ℝ × ℝ`**:
   - `two_circle_color_class_obstruction`: in any finite 4-colorable induced planar UDG `G ⊂ ℝ²` with
     a dual `FractionalClique` of weight `4`, every color class of its positive-weight support
     `H = G[supp(y)]` has size `|C_i| ≥ 3` (hence `|V(H)| ≥ 12`).
   - `two_circle_n_le_11_strict_lt_four`: every planar UDG (induced or non-induced) on `n ≤ 11`
     vertices whose induced completion is 4-colorable satisfies `∀ dq : FractionalClique G,
     dq.totalWeight < 4` (kernel-proved strict dual-weight bound; concluding the primal optimal
     weight is `< 4` relies on finite LP strong duality outside the Lean formalization).

4. **Theorem 3.1 — Multi-Spindle Single-Diamond Collapse (`χ_f(M^(m)) = 7/2` for ALL `m ≥ 1`)**:
   - Constructs `MultiSpindle m` (`|V| = 4 + 3m`) for all `m : ℕ` and proves unconditionally
     `∀ m ≥ 1, HasFractionalChromaticNumber (MultiSpindle m) (7 / 2)` (`multiSpindle_chi_f_exact`),
     plus exact graph isomorphism `GeomM2_10 ≃g MultiSpindle 2`.

5. **Theorem 3.2 — Total Collapse of Pure Combinatorial Spindle Inflation on `T = ℤ[1, ω₁]`
   vs the fully capped graph on `T / 3T` (`15/4`), plus clique-cutset gluing** (the bare core is `K₃,₃,₃` with value `3`):
   - Constructs `SCombGraph core caps` for any finite core `H ⊆ T = ℤ[1, ω₁]` and any
     attachment of finitely many spindle caps each joining a diamond-step pair, proving `χ_f(SCombGraph core caps) ≤ 7/2`
     via the closed-form `(T / (1 + ω₁)T) ⊔ (T / 2T)` `(7:2)`-coloring (`scomb_triangular_lattice_le_seven_halves`),
     with exact equality `7/2` whenever every cap joins a diamond-step pair and at least one capped
     pair together with two core vertices realizes all five unit edges of a diamond
     (`scomb_triangular_lattice_exact_of_diamond`).
   - Constructs the 90-vertex, 189-edge fully capped mod-3 torus `SCombTorusMod3` and proves exact
     **`HasFractionalChromaticNumber SCombTorusMod3 (15 / 4)`** (`scomb_torus_mod3_chi_f_exact`).
   - Proves clique-cutset `(k : b)`-fold gluing for finite graphs with `b > 0` (`clique_cutset_bfold_gluing`), whose proof
     constructs a glued `(k : b)`-coloring across an arbitrary clique cutset `K = V₁ ∩ V₂` to yield
     an explicit `FractionalColoring` of total weight `k / b` (supplying the amalgamation step for
     vertex- and edge-glued trees of Moser spindles).
-/

@[expose] public section

namespace HadwigerNelson

open Finset

/-! ## 1. Euclidean Planar UDG Geometry Over `ℝ × ℝ` -/

section PlanarGeometry

/-- Complex multiplication on `ℝ × ℝ`. -/
def rmul (a b : ℝ × ℝ) : ℝ × ℝ :=
  (a.1 * b.1 - a.2 * b.2, a.1 * b.2 + a.2 * b.1)

theorem rmul_assoc (a b c : ℝ × ℝ) : rmul (rmul a b) c = rmul a (rmul b c) := by
  ext <;> simp only [rmul] <;> ring

theorem rmul_comm (a b : ℝ × ℝ) : rmul a b = rmul b a := by
  ext <;> simp only [rmul] <;> ring

theorem rmul_one (a : ℝ × ℝ) : rmul a (1, 0) = a := by
  ext <;> simp [rmul]

theorem one_rmul (a : ℝ × ℝ) : rmul (1, 0) a = a := by
  ext <;> simp [rmul]

theorem sqNorm_rmul (a b : ℝ × ℝ) :
    (rmul a b).1 ^ 2 + (rmul a b).2 ^ 2 = (a.1 ^ 2 + a.2 ^ 2) * (b.1 ^ 2 + b.2 ^ 2) := by
  simp only [rmul]; ring

/-- Graph predicate: `G` contains no `K₄` clique. -/
def K4Free {V : Type*} (G : SimpleGraph V) : Prop :=
  ∀ a b c d : V, ¬ (G.Adj a b ∧ G.Adj a c ∧ G.Adj a d ∧ G.Adj b c ∧ G.Adj b d ∧ G.Adj c d)

/-- Graph predicate: `G` contains no `K_{2,3}` complete bipartite subgraph. -/
def K23Free {V : Type*} (G : SimpleGraph V) : Prop :=
  ∀ p q r₁ r₂ r₃ : V, p ≠ q → r₁ ≠ r₂ → r₁ ≠ r₃ → r₂ ≠ r₃ →
    ¬ (G.Adj p r₁ ∧ G.Adj p r₂ ∧ G.Adj p r₃ ∧ G.Adj q r₁ ∧ G.Adj q r₂ ∧ G.Adj q r₃)

/-- Graph predicate: `G` contains no 5-wheel `W₅` (a hub adjacent to a 5-cycle). -/
def W5Free {V : Type*} (G : SimpleGraph V) : Prop :=
  ∀ hub : V, ∀ rim : Fin 5 → V,
    Function.Injective rim →
    ¬ ((∀ i : Fin 5, G.Adj hub (rim i)) ∧ (∀ i : Fin 5, G.Adj (rim i) (rim (i + 1))))

/-- **Geometric forbidden subgraph 1 (`K₄`-free):** Every planar unit-distance graph in `ℝ × ℝ`
is `K₄`-free (4-line 3×3 Gram determinant identity). -/
theorem udg_k4_free {V : Type*} {G : SimpleGraph V} {pts : V → ℝ × ℝ}
    (hUDG : IsUnitDistanceEmbedding G pts) : K4Free G := by
  rintro a b c d ⟨hab, hac, had, hbc, hbd, hcd⟩
  let u : ℝ × ℝ := (pts b - pts a)
  let v : ℝ × ℝ := (pts c - pts a)
  let w : ℝ × ℝ := (pts d - pts a)
  have hu : u.1 ^ 2 + u.2 ^ 2 = 1 := by
    have := hUDG.2 hab.symm; simpa [sqDist, u] using this
  have hv : v.1 ^ 2 + v.2 ^ 2 = 1 := by
    have := hUDG.2 hac.symm; simpa [sqDist, v] using this
  have hw : w.1 ^ 2 + w.2 ^ 2 = 1 := by
    have := hUDG.2 had.symm; simpa [sqDist, w] using this
  have huv : (u.1 - v.1) ^ 2 + (u.2 - v.2) ^ 2 = 1 := by
    have := hUDG.2 hbc
    have h1 : u.1 - v.1 = (pts b).1 - (pts c).1 := by simp [u, v]
    have h2 : u.2 - v.2 = (pts b).2 - (pts c).2 := by simp [u, v]
    rw [h1, h2]; exact this
  have huw : (u.1 - w.1) ^ 2 + (u.2 - w.2) ^ 2 = 1 := by
    have := hUDG.2 hbd
    have h1 : u.1 - w.1 = (pts b).1 - (pts d).1 := by simp [u, w]
    have h2 : u.2 - w.2 = (pts b).2 - (pts d).2 := by simp [u, w]
    rw [h1, h2]; exact this
  have hvw : (v.1 - w.1) ^ 2 + (v.2 - w.2) ^ 2 = 1 := by
    have := hUDG.2 hcd
    have h1 : v.1 - w.1 = (pts c).1 - (pts d).1 := by simp [v, w]
    have h2 : v.2 - w.2 = (pts c).2 - (pts d).2 := by simp [v, w]
    rw [h1, h2]; exact this
  have duv : u.1 * v.1 + u.2 * v.2 = 1 / 2 := by nlinarith
  have duw : u.1 * w.1 + u.2 * w.2 = 1 / 2 := by nlinarith
  have dvw : v.1 * w.1 + v.2 * w.2 = 1 / 2 := by nlinarith
  -- 3×3 Gram determinant of 3 vectors in `ℝ²` vanishes identically by `ring`:
  have hgram :
      (u.1 ^ 2 + u.2 ^ 2) * (v.1 ^ 2 + v.2 ^ 2) * (w.1 ^ 2 + w.2 ^ 2) +
      2 * (u.1 * v.1 + u.2 * v.2) * (v.1 * w.1 + v.2 * w.2) * (u.1 * w.1 + u.2 * w.2) -
      (u.1 ^ 2 + u.2 ^ 2) * (v.1 * w.1 + v.2 * w.2) ^ 2 -
      (v.1 ^ 2 + v.2 ^ 2) * (u.1 * w.1 + u.2 * w.2) ^ 2 -
      (w.1 ^ 2 + w.2 ^ 2) * (u.1 * v.1 + u.2 * v.2) ^ 2 = 0 := by ring
  rw [hu, hv, hw, duv, duw, dvw] at hgram
  norm_num at hgram

/-- Two distinct points `p, q ∈ ℝ × ℝ` have at most 2 common unit neighbors:
if `r₁, r₂, r₃` all satisfy `sqDist p rᵢ = 1` and `sqDist q rᵢ = 1`, two must coincide. -/
theorem two_circles_at_most_two_intersections {p q r₁ r₂ r₃ : ℝ × ℝ} (hpq : p ≠ q)
    (hp1 : sqDist p r₁ = 1) (hp2 : sqDist p r₂ = 1) (hp3 : sqDist p r₃ = 1)
    (hq1 : sqDist q r₁ = 1) (hq2 : sqDist q r₂ = 1) (hq3 : sqDist q r₃ = 1) :
    r₁ = r₂ ∨ r₁ = r₃ ∨ r₂ = r₃ := by
  let a := q.1 - p.1
  let b := q.2 - p.2
  have hab : 0 < a ^ 2 + b ^ 2 := by
    by_contra hle
    have h0 : a ^ 2 + b ^ 2 = 0 := le_antisymm (not_lt.mp hle) (by positivity)
    have ha0 : a = 0 := by nlinarith
    have hb0 : b = 0 := by nlinarith
    exact hpq (Prod.ext (by linarith) (by linarith))
  let x₁ := r₁.1 - p.1; let y₁ := r₁.2 - p.2
  let x₂ := r₂.1 - p.1; let y₂ := r₂.2 - p.2
  let x₃ := r₃.1 - p.1; let y₃ := r₃.2 - p.2
  have hn1 : x₁ ^ 2 + y₁ ^ 2 = 1 := by simpa [sqDist, x₁, y₁] using (sqDist_comm r₁ p).trans hp1
  have hn2 : x₂ ^ 2 + y₂ ^ 2 = 1 := by simpa [sqDist, x₂, y₂] using (sqDist_comm r₂ p).trans hp2
  have hn3 : x₃ ^ 2 + y₃ ^ 2 = 1 := by simpa [sqDist, x₃, y₃] using (sqDist_comm r₃ p).trans hp3
  have hd1 : (x₁ - a) ^ 2 + (y₁ - b) ^ 2 = 1 := by
    have h1 : x₁ - a = r₁.1 - q.1 := by simp [x₁, a]
    have h2 : y₁ - b = r₁.2 - q.2 := by simp [y₁, b]
    rw [h1, h2]; exact (sqDist_comm r₁ q).trans hq1
  have hd2 : (x₂ - a) ^ 2 + (y₂ - b) ^ 2 = 1 := by
    have h1 : x₂ - a = r₂.1 - q.1 := by simp [x₂, a]
    have h2 : y₂ - b = r₂.2 - q.2 := by simp [y₂, b]
    rw [h1, h2]; exact (sqDist_comm r₂ q).trans hq2
  have hd3 : (x₃ - a) ^ 2 + (y₃ - b) ^ 2 = 1 := by
    have h1 : x₃ - a = r₃.1 - q.1 := by simp [x₃, a]
    have h2 : y₃ - b = r₃.2 - q.2 := by simp [y₃, b]
    rw [h1, h2]; exact (sqDist_comm r₃ q).trans hq3
  have hdot1 : 2 * (a * x₁ + b * y₁) = a ^ 2 + b ^ 2 := by linear_combination hn1 - hd1
  have hdot2 : 2 * (a * x₂ + b * y₂) = a ^ 2 + b ^ 2 := by linear_combination hn2 - hd2
  have hdot3 : 2 * (a * x₃ + b * y₃) = a ^ 2 + b ^ 2 := by linear_combination hn3 - hd3
  let t₁ := a * y₁ - b * x₁
  let t₂ := a * y₂ - b * x₂
  let t₃ := a * y₃ - b * x₃
  have hsq12 : t₁ ^ 2 = t₂ ^ 2 := by
    have l1 : (a * x₁ + b * y₁) ^ 2 + t₁ ^ 2 = (a ^ 2 + b ^ 2) * (x₁ ^ 2 + y₁ ^ 2) := by
      simp only [t₁]; ring
    have l2 : (a * x₂ + b * y₂) ^ 2 + t₂ ^ 2 = (a ^ 2 + b ^ 2) * (x₂ ^ 2 + y₂ ^ 2) := by
      simp only [t₂]; ring
    have hd12 : a * x₁ + b * y₁ = a * x₂ + b * y₂ := by linarith [hdot1, hdot2]
    rw [hn1, hd12] at l1
    rw [hn2] at l2
    linarith [l1, l2]
  have hsq13 : t₁ ^ 2 = t₃ ^ 2 := by
    have l1 : (a * x₁ + b * y₁) ^ 2 + t₁ ^ 2 = (a ^ 2 + b ^ 2) * (x₁ ^ 2 + y₁ ^ 2) := by
      simp only [t₁]; ring
    have l3 : (a * x₃ + b * y₃) ^ 2 + t₃ ^ 2 = (a ^ 2 + b ^ 2) * (x₃ ^ 2 + y₃ ^ 2) := by
      simp only [t₃]; ring
    have hd13 : a * x₁ + b * y₁ = a * x₃ + b * y₃ := by linarith [hdot1, hdot3]
    rw [hn1, hd13] at l1
    rw [hn3] at l3
    linarith [l1, l3]
  have hrecover : ∀ (u v : ℝ × ℝ),
      a * (u.1 - v.1) + b * (u.2 - v.2) = 0 →
      a * (u.2 - v.2) - b * (u.1 - v.1) = 0 → u = v := by
    intro u v h1 h2
    have hx : (a ^ 2 + b ^ 2) * (u.1 - v.1) = 0 := by linear_combination a * h1 - b * h2
    have hy : (a ^ 2 + b ^ 2) * (u.2 - v.2) = 0 := by linear_combination b * h1 + a * h2
    have hx0 : u.1 - v.1 = 0 := (mul_eq_zero.mp hx).resolve_left hab.ne'
    have hy0 : u.2 - v.2 = 0 := (mul_eq_zero.mp hy).resolve_left hab.ne'
    exact Prod.ext (by linarith) (by linarith)
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq12 with h12 | h12n
  · left
    exact hrecover r₁ r₂ (by simp only [x₁, y₁, x₂, y₂] at hdot1 hdot2; linarith)
      (by simp only [t₁, t₂, x₁, y₁, x₂, y₂] at h12; linarith)
  · rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq13 with h13 | h13n
    · right; left
      exact hrecover r₁ r₃ (by simp only [x₁, y₁, x₃, y₃] at hdot1 hdot3; linarith)
        (by simp only [t₁, t₃, x₁, y₁, x₃, y₃] at h13; linarith)
    · right; right
      have h23 : t₂ = t₃ := by linarith
      exact hrecover r₂ r₃ (by simp only [x₂, y₂, x₃, y₃] at hdot2 hdot3; linarith)
        (by simp only [t₂, t₃, x₂, y₂, x₃, y₃] at h23; linarith)

/-- **Geometric forbidden subgraph 2 (`K_{2,3}`-free):** Every planar UDG in `ℝ × ℝ` is `K_{2,3}`-free. -/
theorem udg_k23_free {V : Type*} {G : SimpleGraph V} {pts : V → ℝ × ℝ}
    (hUDG : IsUnitDistanceEmbedding G pts) : K23Free G := by
  rintro p q r₁ r₂ r₃ hpq h12 h13 h23 ⟨hp1, hp2, hp3, hq1, hq2, hq3⟩
  have hcol := two_circles_at_most_two_intersections
    (fun h => hpq (hUDG.1 h))
    (hUDG.2 hp1) (hUDG.2 hp2) (hUDG.2 hp3)
    (hUDG.2 hq1) (hUDG.2 hq2) (hUDG.2 hq3)
  rcases hcol with h | h | h
  · exact h12 (hUDG.1 h)
  · exact h13 (hUDG.1 h)
  · exact h23 (hUDG.1 h)

/-- **Rigid Diamond Reflection Lemma:** Whenever distinct `a ≠ d` in `ℝ × ℝ` both form unit
equilateral triangles on a shared unit edge `{b, c}`, reflection forces `d = b + c - a`. -/
theorem rigid_diamond_reflection {a b c d : ℝ × ℝ} (had : a ≠ d)
    (hbc : sqDist b c = 1) (hab : sqDist a b = 1) (hac : sqDist a c = 1)
    (hdb : sqDist d b = 1) (hdc : sqDist d c = 1) :
    d = (b.1 + c.1 - a.1, b.2 + c.2 - a.2) := by
  let p : ℝ × ℝ := (b.1 + c.1 - a.1, b.2 + c.2 - a.2)
  have hbp : sqDist b p = 1 := by
    have : sqDist b p = sqDist a c := by simp only [sqDist, p]; ring
    rw [this, hac]
  have hcp : sqDist c p = 1 := by
    have : sqDist c p = sqDist a b := by simp only [sqDist, p]; ring
    rw [this, hab]
  have hpa : a ≠ p := by
    intro h
    have h0 : sqDist a p = 0 := by rw [h, sqDist_self]
    have h3 : sqDist a p = 2 * sqDist a b + 2 * sqDist a c - sqDist b c := by
      simp only [sqDist, p]; ring
    rw [hab, hac, hbc] at h3
    linarith
  have hbc_ne : b ≠ c := by
    intro h; rw [h, sqDist_self] at hbc; norm_num at hbc
  have hcol := two_circles_at_most_two_intersections hbc_ne
    ((sqDist_comm b a).trans hab) hbp ((sqDist_comm b d).trans hdb)
    ((sqDist_comm c a).trans hac) hcp ((sqDist_comm c d).trans hdc)
  rcases hcol with h | h | h
  · exact absurd h hpa
  · exact absurd h had
  · exact h.symm

/-- Distance-2 unit-circle tangency: if `sqDist p q = 4` and `x` is at unit distance from both
`p` and `q`, then `x` is uniquely the midpoint `((p.1 + q.1)/2, (p.2 + q.2)/2)`. -/
theorem unit_circle_midpoint {p q x : ℝ × ℝ}
    (hpq : sqDist p q = 4) (hxp : sqDist x p = 1) (hxq : sqDist x q = 1) :
    x = ((p.1 + q.1) / 2, (p.2 + q.2) / 2) := by
  have hid : (2 * x.1 - (p.1 + q.1)) ^ 2 + (2 * x.2 - (p.2 + q.2)) ^ 2 =
      2 * sqDist x p + 2 * sqDist x q - sqDist p q := by
    simp only [sqDist]; ring
  rw [hxp, hxq, hpq] at hid
  have hx1 : 2 * x.1 - (p.1 + q.1) = 0 := by nlinarith
  have hx2 : 2 * x.2 - (p.2 + q.2) = 0 := by nlinarith
  exact Prod.ext (by linarith) (by linarith)

/-- Exact 6th roots of unity `ω^k` (`k ∈ ZMod 6`) in `ℝ × ℝ`, where `ω = (1/2, √3 / 2)`. -/
noncomputable def rpow6 (k : ZMod 6) : ℝ × ℝ :=
  match k.val with
  | 0 => (1, 0)
  | 1 => (1 / 2, Real.sqrt 3 / 2)
  | 2 => (-1 / 2, Real.sqrt 3 / 2)
  | 3 => (-1, 0)
  | 4 => (-1 / 2, -Real.sqrt 3 / 2)
  | _ => (1 / 2, -Real.sqrt 3 / 2)

theorem rpow6_zero : rpow6 0 = (1, 0) := rfl

theorem rpow6_three : rpow6 3 = (-1, 0) := rfl

theorem rpow6_add (a b : ZMod 6) : rpow6 (a + b) = rmul (rpow6 a) (rpow6 b) := by
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hv : ∀ k : ZMod 6, k.val = 0 ∨ k.val = 1 ∨ k.val = 2 ∨ k.val = 3 ∨ k.val = 4 ∨ k.val = 5 :=
    fun k => by have := k.val_lt; omega
  have hab : (a + b).val = (a.val + b.val) % 6 := ZMod.val_add a b
  unfold rpow6 rmul
  rw [hab]
  rcases hv a with ha | ha | ha | ha | ha | ha <;>
    rcases hv b with hb | hb | hb | hb | hb | hb <;>
    (rw [ha, hb]; ext <;> norm_num <;> linarith [h3])

theorem rpow6_eq_one_iff (k : ZMod 6) : rpow6 k = (1, 0) ↔ k = 0 := by
  have hv : ∀ k : ZMod 6, k.val = 0 ∨ k.val = 1 ∨ k.val = 2 ∨ k.val = 3 ∨ k.val = 4 ∨ k.val = 5 :=
    fun k => by have := k.val_lt; omega
  constructor
  · intro h
    apply (ZMod.val_eq_zero k).mp
    unfold rpow6 at h
    rcases hv k with hk | hk | hk | hk | hk | hk
    · exact hk
    · rw [hk] at h; simp only [Prod.mk.injEq] at h; norm_num at h
    · rw [hk] at h; simp only [Prod.mk.injEq] at h; norm_num at h
    · rw [hk] at h; simp only [Prod.mk.injEq] at h; norm_num at h
    · rw [hk] at h; simp only [Prod.mk.injEq] at h; norm_num at h
    · rw [hk] at h; simp only [Prod.mk.injEq] at h; norm_num at h
  · rintro rfl; rfl

theorem rmul_rpow6_eq_self_iff {k : ZMod 6} {u : ℝ × ℝ} (hu : u.1 ^ 2 + u.2 ^ 2 = 1) :
    rmul (rpow6 k) u = u ↔ k = 0 := by
  constructor
  · intro heq
    have hconj : rmul (rmul (rpow6 k) u) (u.1, -u.2) = rmul u (u.1, -u.2) :=
      congrArg (fun w => rmul w (u.1, -u.2)) heq
    have huu : rmul u (u.1, -u.2) = (1, 0) := by
      ext <;> simp only [rmul] <;> nlinarith
    rw [rmul_assoc, huu, rmul_one] at hconj
    exact (rpow6_eq_one_iff k).mp hconj
  · rintro rfl; rw [rpow6_zero, one_rmul]

/-- Two unit vectors `u, w ∈ S(0, 1) ⊂ ℝ²` lie at unit distance iff `w = ω^{±1} · u`. -/
theorem unit_chord_iff_rpow6 {u w : ℝ × ℝ}
    (hu : u.1 ^ 2 + u.2 ^ 2 = 1) (hw : w.1 ^ 2 + w.2 ^ 2 = 1) :
    sqDist u w = 1 ↔ w = rmul (rpow6 1) u ∨ w = rmul (rpow6 5) u := by
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  constructor
  · intro huv
    have hdot : u.1 * w.1 + u.2 * w.2 = 1 / 2 := by
      simp only [sqDist] at huv; nlinarith
    have hcross_sq : (u.1 * w.2 - u.2 * w.1) ^ 2 = (Real.sqrt 3 / 2) ^ 2 := by
      have hid : (u.1 * w.1 + u.2 * w.2) ^ 2 + (u.1 * w.2 - u.2 * w.1) ^ 2 =
          (u.1 ^ 2 + u.2 ^ 2) * (w.1 ^ 2 + w.2 ^ 2) := by ring
      rw [hu, hw, hdot] at hid
      nlinarith [h3]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hcross_sq with hpos | hneg
    · left
      ext
      · change w.1 = (1 / 2) * u.1 - (Real.sqrt 3 / 2) * u.2
        have h1 : (u.1 ^ 2 + u.2 ^ 2) * w.1 = u.1 * (u.1 * w.1 + u.2 * w.2) - u.2 * (u.1 * w.2 - u.2 * w.1) := by ring
        rw [hu, hdot, hpos] at h1; linarith
      · change w.2 = (1 / 2) * u.2 + (Real.sqrt 3 / 2) * u.1
        have h2 : (u.1 ^ 2 + u.2 ^ 2) * w.2 = u.2 * (u.1 * w.1 + u.2 * w.2) + u.1 * (u.1 * w.2 - u.2 * w.1) := by ring
        rw [hu, hdot, hpos] at h2; linarith
    · right
      ext
      · change w.1 = (1 / 2) * u.1 - (-Real.sqrt 3 / 2) * u.2
        have h1 : (u.1 ^ 2 + u.2 ^ 2) * w.1 = u.1 * (u.1 * w.1 + u.2 * w.2) - u.2 * (u.1 * w.2 - u.2 * w.1) := by ring
        rw [hu, hdot, hneg] at h1; linarith
      · change w.2 = (1 / 2) * u.2 + (-Real.sqrt 3 / 2) * u.1
        have h2 : (u.1 ^ 2 + u.2 ^ 2) * w.2 = u.2 * (u.1 * w.1 + u.2 * w.2) + u.1 * (u.1 * w.2 - u.2 * w.1) := by ring
        rw [hu, hdot, hneg] at h2; linarith
  · rintro (rfl | rfl)
    · have hr1 : rpow6 1 = (1 / 2, Real.sqrt 3 / 2) := rfl
      rw [hr1]; simp only [sqDist, rmul]
      linear_combination hu + ((u.1 ^ 2 + u.2 ^ 2) / 4) * h3
    · have hr5 : rpow6 5 = (1 / 2, -Real.sqrt 3 / 2) := rfl
      rw [hr5]; simp only [sqDist, rmul]
      linear_combination hu + ((u.1 ^ 2 + u.2 ^ 2) / 4) * h3

/-- **Geometric forbidden subgraph 3 (`W₅`-free):** Every planar UDG in `ℝ × ℝ` is `W₅`-free
(zero-trig 6th-root-of-unity parity proof). -/
theorem udg_w5_free {V : Type*} {G : SimpleGraph V} {pts : V → ℝ × ℝ}
    (hUDG : IsUnitDistanceEmbedding G pts) : W5Free G := by
  rintro hub rim _ ⟨hhub, hrim⟩
  let u : Fin 5 → ℝ × ℝ := fun i => pts (rim i) - pts hub
  have hu_norm : ∀ i : Fin 5, (u i).1 ^ 2 + (u i).2 ^ 2 = 1 := by
    intro i
    have h := hUDG.2 (hhub i).symm
    simpa [sqDist, u] using h
  have hstep : ∀ i : Fin 5, ∃ s : ZMod 6, (s = 1 ∨ s = 5) ∧ u (i + 1) = rmul (rpow6 s) (u i) := by
    intro i
    have hdist : sqDist (u i) (u (i + 1)) = 1 := by
      have h := hUDG.2 (hrim i)
      have h1 : (u i).1 - (u (i + 1)).1 = (pts (rim i)).1 - (pts (rim (i + 1))).1 := by simp [u]
      have h2 : (u i).2 - (u (i + 1)).2 = (pts (rim i)).2 - (pts (rim (i + 1))).2 := by simp [u]
      simpa [sqDist, h1, h2] using h
    rcases (unit_chord_iff_rpow6 (hu_norm i) (hu_norm (i + 1))).mp hdist with h1 | h5
    · exact ⟨1, Or.inl rfl, h1⟩
    · exact ⟨5, Or.inr rfl, h5⟩
  obtain ⟨s0, hs0, he0⟩ := hstep 0
  obtain ⟨s1, hs1, he1⟩ := hstep 1
  obtain ⟨s2, hs2, he2⟩ := hstep 2
  obtain ⟨s3, hs3, he3⟩ := hstep 3
  obtain ⟨s4, hs4, he4⟩ := hstep 4
  have hloop : u 0 = rmul (rpow6 (s4 + s3 + s2 + s1 + s0)) (u 0) := by
    have h5 : (4 : Fin 5) + 1 = 0 := by decide
    conv_lhs => rw [← h5]
    rw [he4, show (4 : Fin 5) = 3 + 1 from rfl, he3,
      show (3 : Fin 5) = 2 + 1 from rfl, he2,
      show (2 : Fin 5) = 1 + 1 from rfl, he1,
      show (1 : Fin 5) = 0 + 1 from rfl, he0]
    simp only [← rmul_assoc, ← rpow6_add, add_assoc]
  have hsum0 : s4 + s3 + s2 + s1 + s0 = 0 :=
    (rmul_rpow6_eq_self_iff (hu_norm 0)).mp hloop.symm
  rcases hs0 with rfl | rfl <;> rcases hs1 with rfl | rfl <;> rcases hs2 with rfl | rfl <;>
    rcases hs3 with rfl | rfl <;> rcases hs4 with rfl | rfl <;>
    exact absurd hsum0 (by decide)

/-- Global `⟨ω⟩`-orbit 2-coloring of the unit circle `S(v, 1) ⊂ ℝ × ℝ`:
proves BOTH that `S(v, 1)` is bipartite AND that any two distinct non-antipodal points
`p, q ∈ S(v, 1)` with `sqDist p q ≠ 1` can be given the SAME color in a proper 2-coloring of `S(v, 1)`. -/
theorem unit_circle_same_color_unless_adj_or_antipodal (v p q : ℝ × ℝ)
    (hp : sqDist p v = 1) (hq : sqDist q v = 1)
    (hnot_adj : sqDist p q ≠ 1)
    (hnot_anti : q - v ≠ -(p - v)) :
    ∃ f : ℝ × ℝ → Fin 2,
      (∀ x y : ℝ × ℝ, sqDist x v = 1 → sqDist y v = 1 → sqDist x y = 1 → f x ≠ f y) ∧
      f p = f q := by
  classical
  let R : ℝ × ℝ → ℝ × ℝ → Prop := fun x y =>
    (sqDist x v = 1 ∧ sqDist y v = 1 ∧ ∃ k : ZMod 6, y - v = rmul (rpow6 k) (x - v)) ∨ x = y
  have hR_equiv : Equivalence R := by
    refine ⟨fun x => Or.inr rfl, ?_, ?_⟩
    · rintro x y (⟨hx, hy, k, hk⟩ | rfl)
      · left
        refine ⟨hy, hx, -k, ?_⟩
        rw [hk, ← rmul_assoc, ← rpow6_add, neg_add_cancel, rpow6_zero, one_rmul]
      · exact Or.inr rfl
    · rintro x y z (⟨hx, hy, k₁, hk₁⟩ | rfl) (⟨_, hz, k₂, hk₂⟩ | rfl)
      · left
        refine ⟨hx, hz, k₂ + k₁, ?_⟩
        rw [hk₂, hk₁, ← rmul_assoc, ← rpow6_add]
      · exact Or.inl ⟨hx, hy, k₁, hk₁⟩
      · exact Or.inl ⟨by assumption, by assumption, by assumption, by assumption⟩
      · exact Or.inr rfl
  let setoid : Setoid (ℝ × ℝ) := ⟨R, hR_equiv⟩
  let rep : ℝ × ℝ → ℝ × ℝ := fun x => (Quotient.mk setoid x).out
  have hrep_rel : ∀ x : ℝ × ℝ, R (rep x) x := fun x =>
    Quotient.exact (Quotient.out_eq (Quotient.mk setoid x))
  have hrep_eq : ∀ x y : ℝ × ℝ, R x y → rep x = rep y := fun x y h =>
    congrArg Quotient.out (Quotient.sound h)
  -- For every `x` on `S(v, 1)`, pick its unique exponent `k(x) : ZMod 6` from `rep x`.
  have hex_k : ∀ x : ℝ × ℝ, sqDist x v = 1 → ∃ k : ZMod 6, x - v = rmul (rpow6 k) (rep x - v) := by
    intro x hx
    rcases hrep_rel x with ⟨_, _, k, hk⟩ | heq
    · exact ⟨k, hk⟩
    · exact ⟨0, by rw [heq, rpow6_zero, one_rmul]⟩
  let idx : ℝ × ℝ → ZMod 6 := fun x =>
    if hx : sqDist x v = 1 then Classical.choose (hex_k x hx) else 0
  have hidx_spec : ∀ x : ℝ × ℝ, (hx : sqDist x v = 1) →
      x - v = rmul (rpow6 (idx x)) (rep x - v) := by
    intro x hx
    simp only [idx, hx, ↓reduceDIte]
    exact Classical.choose_spec (hex_k x hx)
  let baseF : ℝ × ℝ → Fin 2 := fun x => ⟨(idx x).val % 2, Nat.mod_lt _ (by decide)⟩
  have hbase_proper : ∀ x y : ℝ × ℝ, sqDist x v = 1 → sqDist y v = 1 → sqDist x y = 1 →
      baseF x ≠ baseF y := by
    intro x y hx hy hxy
    have hxn : (x - v).1 ^ 2 + (x - v).2 ^ 2 = 1 := by simpa [sqDist] using hx
    have hyn : (y - v).1 ^ 2 + (y - v).2 ^ 2 = 1 := by simpa [sqDist] using hy
    have hd : sqDist (x - v) (y - v) = 1 := by
      have h1 : (x - v).1 - (y - v).1 = x.1 - y.1 := by simp
      have h2 : (x - v).2 - (y - v).2 = x.2 - y.2 := by simp
      simpa [sqDist, h1, h2] using hxy
    have hstep : ∃ s : ZMod 6, (s = 1 ∨ s = 5) ∧ y - v = rmul (rpow6 s) (x - v) := by
      rcases (unit_chord_iff_rpow6 hxn hyn).mp hd with h1 | h5
      · exact ⟨1, Or.inl rfl, h1⟩
      · exact ⟨5, Or.inr rfl, h5⟩
    obtain ⟨s, hs, hsy⟩ := hstep
    have hRxy : R x y := Or.inl ⟨hx, hy, s, hsy⟩
    have hrepxy : rep x = rep y := hrep_eq x y hRxy
    have hrepn : (rep x - v).1 ^ 2 + (rep x - v).2 ^ 2 = 1 := by
      rcases hrep_rel x with ⟨hrx, _, _, _⟩ | heq
      · simpa [sqDist] using hrx
      · rw [heq]; exact hxn
    have h1 := hidx_spec x hx
    have h2 := hidx_spec y hy
    rw [← hrepxy] at h2
    have h3 : rmul (rpow6 (idx y)) (rep x - v) = rmul (rpow6 (s + idx x)) (rep x - v) := by
      rw [← h2, hsy, h1, ← rmul_assoc, ← rpow6_add]
    have h4 : rmul (rpow6 (idx y - (s + idx x))) (rep x - v) = rep x - v := by
      calc rmul (rpow6 (idx y - (s + idx x))) (rep x - v)
          = rmul (rpow6 (-(s + idx x))) (rmul (rpow6 (idx y)) (rep x - v)) := by
              rw [← rmul_assoc, ← rpow6_add, sub_eq_neg_add]
        _ = rmul (rpow6 (-(s + idx x))) (rmul (rpow6 (s + idx x)) (rep x - v)) := by rw [h3]
        _ = rep x - v := by rw [← rmul_assoc, ← rpow6_add, neg_add_cancel, rpow6_zero, one_rmul]
    have hk_eq : idx y = s + idx x := sub_eq_zero.mp ((rmul_rpow6_eq_self_iff hrepn).mp h4)
    intro hfeq
    have hpar : (idx x).val % 2 = (s + idx x).val % 2 := by
      have := congrArg Fin.val hfeq
      simpa [baseF, hk_eq] using this
    have hflip : ∀ a : ZMod 6, a.val % 2 ≠ (1 + a).val % 2 ∧ a.val % 2 ≠ (5 + a).val % 2 := by
      decide
    rcases hs with rfl | rfl
    · exact (hflip (idx x)).1 hpar
    · exact (hflip (idx x)).2 hpar
  by_cases hsame : R p q
  · refine ⟨baseF, hbase_proper, ?_⟩
    rcases hsame with ⟨_, _, k, hk⟩ | rfl
    · have hreppq : rep p = rep q := hrep_eq p q (Or.inl ⟨hp, hq, k, hk⟩)
      have hpn : (p - v).1 ^ 2 + (p - v).2 ^ 2 = 1 := by simpa [sqDist] using hp
      have hqn : (q - v).1 ^ 2 + (q - v).2 ^ 2 = 1 := by simpa [sqDist] using hq
      have hrepn : (rep p - v).1 ^ 2 + (rep p - v).2 ^ 2 = 1 := by
        rcases hrep_rel p with ⟨hrp, _, _, _⟩ | heq
        · simpa [sqDist] using hrp
        · rw [heq]; exact hpn
      have hk1 : k ≠ 1 := by
        intro h1; subst h1
        have hd : sqDist (p - v) (q - v) = 1 := (unit_chord_iff_rpow6 hpn hqn).mpr (Or.inl hk)
        exact hnot_adj (by
          have h1' : (p - v).1 - (q - v).1 = p.1 - q.1 := by simp
          have h2' : (p - v).2 - (q - v).2 = p.2 - q.2 := by simp
          simpa [sqDist, h1', h2'] using hd)
      have hk5 : k ≠ 5 := by
        intro h5; subst h5
        have hd : sqDist (p - v) (q - v) = 1 := (unit_chord_iff_rpow6 hpn hqn).mpr (Or.inr hk)
        exact hnot_adj (by
          have h1' : (p - v).1 - (q - v).1 = p.1 - q.1 := by simp
          have h2' : (p - v).2 - (q - v).2 = p.2 - q.2 := by simp
          simpa [sqDist, h1', h2'] using hd)
      have hk3 : k ≠ 3 := by
        intro h3; subst h3
        rw [rpow6_three] at hk
        exact hnot_anti (by ext <;> simp only [rmul, Prod.fst_neg, Prod.snd_neg] at hk ⊢ <;> linarith [congrArg Prod.fst hk, congrArg Prod.snd hk])
      have h1 := hidx_spec p hp
      have h2 := hidx_spec q hq
      rw [← hreppq] at h2
      have h3 : rmul (rpow6 (idx q)) (rep p - v) = rmul (rpow6 (k + idx p)) (rep p - v) := by
        rw [← h2, hk, h1, ← rmul_assoc, ← rpow6_add]
      have h4 : rmul (rpow6 (idx q - (k + idx p))) (rep p - v) = rep p - v := by
        calc rmul (rpow6 (idx q - (k + idx p))) (rep p - v)
            = rmul (rpow6 (-(k + idx p))) (rmul (rpow6 (idx q)) (rep p - v)) := by
                rw [← rmul_assoc, ← rpow6_add, sub_eq_neg_add]
          _ = rmul (rpow6 (-(k + idx p))) (rmul (rpow6 (k + idx p)) (rep p - v)) := by rw [h3]
          _ = rep p - v := by rw [← rmul_assoc, ← rpow6_add, neg_add_cancel, rpow6_zero, one_rmul]
      have hk_eq : idx q = k + idx p := sub_eq_zero.mp ((rmul_rpow6_eq_self_iff hrepn).mp h4)
      apply Fin.ext
      change (idx p).val % 2 = (idx q).val % 2
      rw [hk_eq]
      have heven : ∀ k a : ZMod 6, k ≠ 1 → k ≠ 3 → k ≠ 5 → a.val % 2 = (k + a).val % 2 := by
        decide
      exact heven k (idx p) hk1 hk3 hk5
    · rfl
  · -- Different orbits: flip `baseF` on `q`'s orbit if `baseF p ≠ baseF q`.
    by_cases heq : baseF p = baseF q
    · exact ⟨baseF, hbase_proper, heq⟩
    · let f' : ℝ × ℝ → Fin 2 := fun x =>
        if R q x then ⟨1 - (baseF x).val, by omega⟩ else baseF x
      refine ⟨f', ?_, ?_⟩
      · intro x y hx hy hxy
        have hxn : (x - v).1 ^ 2 + (x - v).2 ^ 2 = 1 := by simpa [sqDist] using hx
        have hyn : (y - v).1 ^ 2 + (y - v).2 ^ 2 = 1 := by simpa [sqDist] using hy
        have hd : sqDist (x - v) (y - v) = 1 := by
          have h1 : (x - v).1 - (y - v).1 = x.1 - y.1 := by simp
          have h2 : (x - v).2 - (y - v).2 = x.2 - y.2 := by simp
          simpa [sqDist, h1, h2] using hxy
        have hRxy : R x y := by
          rcases (unit_chord_iff_rpow6 hxn hyn).mp hd with h1 | h5
          · exact Or.inl ⟨hx, hy, 1, h1⟩
          · exact Or.inl ⟨hx, hy, 5, h5⟩
        have hiff : R q x ↔ R q y :=
          ⟨fun h => hR_equiv.trans h hRxy, fun h => hR_equiv.trans h (hR_equiv.symm hRxy)⟩
        have hne := hbase_proper x y hx hy hxy
        by_cases hqx : R q x
        · have hqy : R q y := hiff.mp hqx
          simp only [f', hqx, hqy, ↓reduceIte]
          intro hfeq
          have hv : 1 - (baseF x).val = 1 - (baseF y).val := congrArg Fin.val hfeq
          have h1 := (baseF x).isLt
          have h2 := (baseF y).isLt
          exact hne (Fin.ext (by omega))
        · have hqy : ¬ R q y := fun h => hqx (hiff.mpr h)
          simp only [f', hqx, hqy, ↓reduceIte]
          exact hne
      · have hqp : ¬ R q p := fun h => hsame (hR_equiv.symm h)
        have hqq : R q q := hR_equiv.refl q
        simp only [f', hqp, hqq, ↓reduceIte]
        have h1 := (baseF p).isLt
        have h2 := (baseF q).isLt
        have hne : (baseF p).val ≠ (baseF q).val := fun h => heq (Fin.ext h)
        apply Fin.ext
        change (baseF p).val = 1 - (baseF q).val
        omega

/-- Every unit circle `S(v, 1) ⊂ ℝ × ℝ` is globally 2-colorable (bipartite). -/
theorem unit_circle_bipartite (v : ℝ × ℝ) :
    ∃ f : ℝ × ℝ → Fin 2,
      ∀ x y : ℝ × ℝ, sqDist x v = 1 → sqDist y v = 1 → sqDist x y = 1 → f x ≠ f y := by
  let p0 : ℝ × ℝ := (v.1 + 1, v.2)
  have hp0 : sqDist p0 v = 1 := by simp [sqDist, p0]
  have h1 := unit_circle_same_color_unless_adj_or_antipodal v p0 p0 hp0 hp0
    (by simp [sqDist]) (by
      intro h
      have hx := congrArg Prod.fst h
      simp [p0] at hx
      linarith)
  exact ⟨h1.choose, h1.choose_spec.1⟩

/-- Proper 3-coloring of any isometric copy of the triangular lattice `T = {o + a•e₁ + b•e₂ : a, b ∈ ℤ}`
in `ℝ × ℝ` generated by an equilateral triangle `(o, o + e₁, o + e₂)`. -/
theorem triLattice_three_colorable {o e₁ e₂ : ℝ × ℝ}
    (he1 : e₁.1 ^ 2 + e₁.2 ^ 2 = 1) (he2 : e₂.1 ^ 2 + e₂.2 ^ 2 = 1)
    (he12 : (e₁.1 - e₂.1) ^ 2 + (e₁.2 - e₂.2) ^ 2 = 1) :
    ∃ c : ℝ × ℝ → Fin 3,
      ∀ (a₁ b₁ a₂ b₂ : ℤ),
        let p₁ : ℝ × ℝ := (o.1 + a₁ * e₁.1 + b₁ * e₂.1, o.2 + a₁ * e₁.2 + b₁ * e₂.2)
        let p₂ : ℝ × ℝ := (o.1 + a₂ * e₁.1 + b₂ * e₂.1, o.2 + a₂ * e₁.2 + b₂ * e₂.2)
        sqDist p₁ p₂ = 1 → c p₁ ≠ c p₂ := by
  classical
  have hdot : e₁.1 * e₂.1 + e₁.2 * e₂.2 = 1 / 2 := by nlinarith
  have hsq_form : ∀ (da db : ℤ),
      ((da : ℝ) * e₁.1 + (db : ℝ) * e₂.1) ^ 2 + ((da : ℝ) * e₁.2 + (db : ℝ) * e₂.2) ^ 2 =
      ((da ^ 2 + da * db + db ^ 2 : ℤ) : ℝ) := by
    intro da db
    push_cast
    calc ((da : ℝ) * e₁.1 + (db : ℝ) * e₂.1) ^ 2 + ((da : ℝ) * e₁.2 + (db : ℝ) * e₂.2) ^ 2
        = (da : ℝ) ^ 2 * (e₁.1 ^ 2 + e₁.2 ^ 2) + 2 * (da : ℝ) * (db : ℝ) * (e₁.1 * e₂.1 + e₁.2 * e₂.2) +
          (db : ℝ) ^ 2 * (e₂.1 ^ 2 + e₂.2 ^ 2) := by ring
      _ = (da : ℝ) ^ 2 + (da : ℝ) * (db : ℝ) + (db : ℝ) ^ 2 := by rw [he1, he2, hdot]; ring
  have hpt_inj : ∀ a₁ b₁ a₂ b₂ : ℤ,
      (o.1 + a₁ * e₁.1 + b₁ * e₂.1, o.2 + a₁ * e₁.2 + b₁ * e₂.2) =
      (o.1 + a₂ * e₁.1 + b₂ * e₂.1, o.2 + a₂ * e₁.2 + b₂ * e₂.2) →
      a₁ = a₂ ∧ b₁ = b₂ := by
    intro a₁ b₁ a₂ b₂ heq
    have hx := congrArg Prod.fst heq
    have hy := congrArg Prod.snd heq
    have h0 : (((a₁ - a₂ : ℤ) : ℝ) * e₁.1 + ((b₁ - b₂ : ℤ) : ℝ) * e₂.1) ^ 2 +
        (((a₁ - a₂ : ℤ) : ℝ) * e₁.2 + ((b₁ - b₂ : ℤ) : ℝ) * e₂.2) ^ 2 = 0 := by
      have h1 : ((a₁ - a₂ : ℤ) : ℝ) * e₁.1 + ((b₁ - b₂ : ℤ) : ℝ) * e₂.1 = 0 := by push_cast; linarith
      have h2 : ((a₁ - a₂ : ℤ) : ℝ) * e₁.2 + ((b₁ - b₂ : ℤ) : ℝ) * e₂.2 = 0 := by push_cast; linarith
      rw [h1, h2]; ring
    rw [hsq_form] at h0
    have hint : (a₁ - a₂) ^ 2 + (a₁ - a₂) * (b₁ - b₂) + (b₁ - b₂) ^ 2 = 0 := by exact_mod_cast h0
    have h4 : (2 * (a₁ - a₂) + (b₁ - b₂)) ^ 2 + 3 * (b₁ - b₂) ^ 2 = 0 := by linarith
    have hb0 : b₁ - b₂ = 0 := by nlinarith
    have ha0 : a₁ - a₂ = 0 := by nlinarith
    exact ⟨by omega, by omega⟩
  let pt : ℤ × ℤ → ℝ × ℝ := fun ab => (o.1 + ab.1 * e₁.1 + ab.2 * e₂.1, o.2 + ab.1 * e₁.2 + ab.2 * e₂.2)
  let c : ℝ × ℝ → Fin 3 := fun x =>
    if hx : ∃ ab : ℤ × ℤ, pt ab = x then
      let ab := Classical.choose hx
      ⟨((ab.1 - ab.2) % 3).toNat, by omega⟩
    else 0
  have hc_eval : ∀ a b : ℤ,
      (c (pt (a, b))).val = ((a - b) % 3).toNat := by
    intro a b
    have hex : ∃ ab : ℤ × ℤ, pt ab = pt (a, b) := ⟨(a, b), rfl⟩
    simp only [c, hex, ↓reduceDIte]
    have hch := hpt_inj (Classical.choose hex).1 (Classical.choose hex).2 a b (Classical.choose_spec hex)
    rw [hch.1, hch.2]
  refine ⟨c, ?_⟩
  intro a₁ b₁ a₂ b₂
  dsimp only
  intro hdist hceq
  change sqDist (pt (a₁, b₁)) (pt (a₂, b₂)) = 1 at hdist
  have hdiff : sqDist (pt (a₁, b₁)) (pt (a₂, b₂)) =
      (((a₁ - a₂) ^ 2 + (a₁ - a₂) * (b₁ - b₂) + (b₁ - b₂) ^ 2 : ℤ) : ℝ) := by
    rw [← hsq_form (a₁ - a₂) (b₁ - b₂)]
    simp only [sqDist, pt, Int.cast_sub]
    ring
  rw [hdiff] at hdist
  have hint : (a₁ - a₂) ^ 2 + (a₁ - a₂) * (b₁ - b₂) + (b₁ - b₂) ^ 2 = 1 := by exact_mod_cast hdist
  have hval := congrArg Fin.val hceq
  change (c (pt (a₁, b₁))).val = (c (pt (a₂, b₂))).val at hval
  rw [hc_eval a₁ b₁, hc_eval a₂ b₂] at hval
  have hmod_eq : (a₁ - b₁) % 3 = (a₂ - b₂) % 3 := by omega
  -- `((a₁ - a₂) - (b₁ - b₂))` is divisible by `3`, so `da^2 + da*db + db^2 = (da - db)^2 + 3*da*db ≡ 0 mod 3`, contradicting `= 1`!
  have hdvd3 : (3 : ℤ) ∣ (a₁ - a₂) - (b₁ - b₂) := by omega
  obtain ⟨k, hk⟩ := hdvd3
  have hmod3 : ((a₁ - a₂) ^ 2 + (a₁ - a₂) * (b₁ - b₂) + (b₁ - b₂) ^ 2) % 3 = 0 := by
    have hrewrite : (a₁ - a₂) ^ 2 + (a₁ - a₂) * (b₁ - b₂) + (b₁ - b₂) ^ 2 =
        3 * (3 * k ^ 2 + (a₁ - a₂) * (b₁ - b₂)) := by
      have h1 : (a₁ - a₂) ^ 2 + (a₁ - a₂) * (b₁ - b₂) + (b₁ - b₂) ^ 2 =
          ((a₁ - a₂) - (b₁ - b₂)) ^ 2 + 3 * ((a₁ - a₂) * (b₁ - b₂)) := by ring
      rw [h1, hk]; ring
    rw [hrewrite]
    omega
  omega

end PlanarGeometry

/-! ## 2. Theorem 2.1: Small-Order Planar UDG Upper Bounds through Order 7 & Refutation of `G₈*`, `G₉*` -/

section SmallOrderSpectrum

/-- Every `{K₄, W₅}`-free graph on `n ≤ 6` vertices is 3-colorable (`χ(G) ≤ 3`). -/
theorem three_colorable_of_k4_w5_free_le_six {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hcard : Fintype.card V ≤ 6) (hk4 : K4Free G) (hw5 : W5Free G) :
    Nonempty (G.Coloring (Fin 3)) := by
  classical
  -- Helper: build a 3-coloring from a partition into 3 independent sets `A, B, C` covering `univ`.
  have mk3 : ∀ A B C : Finset V, IsIndepSet G A → IsIndepSet G B → IsIndepSet G C →
      (∀ v : V, v ∈ A ∨ v ∈ B ∨ v ∈ C) → Nonempty (G.Coloring (Fin 3)) := by
    intro A B C hA hB hC hcov
    refine ⟨SimpleGraph.Coloring.mk
      (fun v => if v ∈ A then 0 else if v ∈ B then 1 else 2) ?_⟩
    intro u v huv hcol
    by_cases huA : u ∈ A <;> by_cases hvA : v ∈ A
    · exact hA huA hvA huv
    · by_cases hvB : v ∈ B <;> simp only [huA, hvA, hvB, ↓reduceIte] at hcol <;> exact absurd hcol (by decide)
    · by_cases huB : u ∈ B <;> simp only [huA, hvA, huB, ↓reduceIte] at hcol <;> exact absurd hcol (by decide)
    · by_cases huB : u ∈ B <;> by_cases hvB : v ∈ B <;> simp only [huA, hvA, huB, hvB, ↓reduceIte] at hcol
      · exact hB huB hvB huv
      · exact absurd hcol (by decide)
      · exact absurd hcol (by decide)
      · have huC : u ∈ C := by rcases hcov u with h | h | h <;> first | exact absurd h huA | exact absurd h huB | exact h
        have hvC : v ∈ C := by rcases hcov v with h | h | h <;> first | exact absurd h hvA | exact absurd h hvB | exact h
        exact hC huC hvC huv
  -- Case A: `|V| ≤ 3` (trivial 3-coloring).
  by_cases hle3 : Fintype.card V ≤ 3
  · let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
    refine ⟨SimpleGraph.Coloring.mk (fun v => ⟨(e v).val, by omega⟩) ?_⟩
    intro u v huv hcol
    have hval : (e u).val = (e v).val := congrArg (Fin.val (n := 3)) hcol
    exact G.ne_of_adj huv (e.injective (Fin.ext hval))
  -- Case B: there exists an independent set `I` of size `≥ 3` (`|V \ I| ≤ 3`).
  by_cases hα3 : ∃ I : Finset V, IsIndepSet G I ∧ 3 ≤ I.card
  · obtain ⟨I, hI, hIcard⟩ := hα3
    let T : Finset V := Finset.univ \ I
    have hTcard : T.card ≤ 3 := by
      have hle : I.card ≤ Fintype.card V := Finset.card_le_univ I
      have h1 : I.card + T.card = Fintype.card V := by
        rw [Finset.card_sdiff_of_subset (subset_univ I), Finset.card_univ]; omega
      omega
    by_cases hTne : ∃ x ∈ T, ∃ y ∈ T, x ≠ y ∧ ¬ G.Adj x y
    · obtain ⟨x, hxT, y, hyT, hxy, hnadj⟩ := hTne
      have hRest_card : (T \ {x, y}).card ≤ 1 := by
        have hsub : {x, y} ⊆ T := by
          intro z hz
          rcases mem_insert.mp hz with rfl | hz'
          · exact hxT
          · rw [mem_singleton.mp hz']; exact hyT
        rw [Finset.card_sdiff_of_subset hsub, Finset.card_pair hxy]; omega
      refine mk3 I {x, y} (T \ {x, y}) hI ?_ ?_ ?_
      · intro u hu v hv hadj
        rcases mem_insert.mp hu with rfl | hu' <;> rcases mem_insert.mp hv with rfl | hv'
        · exact G.loopless.irrefl _ hadj
        · rw [mem_singleton.mp hv'] at hadj; exact hnadj hadj
        · rw [mem_singleton.mp hu'] at hadj; exact hnadj hadj.symm
        · rw [mem_singleton.mp hu', mem_singleton.mp hv'] at hadj; exact G.loopless.irrefl _ hadj
      · intro u hu v hv hadj
        exact G.ne_of_adj hadj (Finset.card_le_one.mp hRest_card u hu v hv)
      · intro v
        by_cases hvI : v ∈ I
        · exact Or.inl hvI
        · have hvT : v ∈ T := mem_sdiff.mpr ⟨mem_univ v, hvI⟩
          by_cases hvxy : v ∈ ({x, y} : Finset V)
          · exact Or.inr (Or.inl hvxy)
          · exact Or.inr (Or.inr (mem_sdiff.mpr ⟨hvT, hvxy⟩))
    · -- Every pair in `T` is adjacent, so `T` is a clique of size `≤ 3`.
      push Not at hTne
      by_cases hTlt3 : T.card ≤ 2
      · -- Split `T` into `≤ 2` singletons!
        rcases T.eq_empty_or_nonempty with hTe | ⟨x, hxT⟩
        · exact mk3 I ∅ ∅ hI (IsIndepSet.empty G) (IsIndepSet.empty G)
            (fun v => by by_cases hv : v ∈ I; exact Or.inl hv; exfalso; have : v ∈ T := mem_sdiff.mpr ⟨mem_univ v, hv⟩; rw [hTe] at this; exact notMem_empty v this)
        · have hT1 : (T.erase x).card ≤ 1 := by rw [Finset.card_erase_of_mem hxT]; omega
          refine mk3 I {x} (T.erase x) hI (IsIndepSet.singleton G x)
            (fun u hu v hv hadj => G.ne_of_adj hadj (Finset.card_le_one.mp hT1 u hu v hv)) ?_
          intro v
          by_cases hvI : v ∈ I
          · exact Or.inl hvI
          · by_cases hvx : v = x
            · exact Or.inr (Or.inl (mem_singleton.mpr hvx))
            · exact Or.inr (Or.inr (mem_erase.mpr ⟨hvx, mem_sdiff.mpr ⟨mem_univ v, hvI⟩⟩))
      · -- `T.card = 3` and `T` is a triangle `{x, y, z}`, `I.card = 3`!
        have hT3 : T.card = 3 := by omega
        obtain ⟨x, y, z, hxy, hxz, hyz, hTeq⟩ := Finset.card_eq_three.mp hT3
        have hxT : x ∈ T := by rw [hTeq]; simp
        have hyT : y ∈ T := by rw [hTeq]; simp
        have hzT : z ∈ T := by rw [hTeq]; simp
        have hadj_xy : G.Adj x y := hTne x hxT y hyT hxy
        have hadj_xz : G.Adj x z := hTne x hxT z hzT hxz
        have hadj_yz : G.Adj y z := hTne y hyT z hzT hyz
        -- Since `G` is `K₄`-free, every `u ∈ I` misses at least one of `{x, y, z}`!
        have hmiss : ∀ u ∈ I, ¬ G.Adj u x ∨ ¬ G.Adj u y ∨ ¬ G.Adj u z := by
          intro u _
          by_contra hall
          push Not at hall
          exact hk4 u x y z ⟨hall.1, hall.2.1, hall.2.2, hadj_xy, hadj_xz, hadj_yz⟩
        let Ax := I.filter fun u => ¬ G.Adj u x
        let Ay := (I \ Ax).filter fun u => ¬ G.Adj u y
        let Az := (I \ Ax) \ Ay
        have hcovI : ∀ u ∈ I, u ∈ Ax ∨ u ∈ Ay ∨ u ∈ Az := by
          intro u hu
          by_cases h1 : u ∈ Ax
          · exact Or.inl h1
          · by_cases h2 : u ∈ Ay
            · exact Or.inr (Or.inl h2)
            · exact Or.inr (Or.inr (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hu, h1⟩, h2⟩))
        have hAz_nadj : ∀ u ∈ Az, ¬ G.Adj u z := by
          intro u hu
          have h1 : u ∈ I \ Ax := (mem_sdiff.mp hu).1
          have h2 : u ∉ Ay := (mem_sdiff.mp hu).2
          have huI : u ∈ I := (mem_sdiff.mp h1).1
          have hux : G.Adj u x := by
            by_contra h; exact (mem_sdiff.mp h1).2 (mem_filter.mpr ⟨huI, h⟩)
          have huy : G.Adj u y := by
            by_contra h; exact h2 (mem_filter.mpr ⟨h1, h⟩)
          rcases hmiss u huI with h | h | h
          · exact absurd hux h
          · exact absurd huy h
          · exact h
        refine mk3 (insert x Ax) (insert y Ay) (insert z Az) ?_ ?_ ?_ ?_
        · intro u hu v hv hadj
          rcases mem_insert.mp hu with rfl | hu' <;> rcases mem_insert.mp hv with rfl | hv'
          · exact G.loopless.irrefl _ hadj
          · exact (mem_filter.mp hv').2 hadj.symm
          · exact (mem_filter.mp hu').2 hadj
          · exact hI (mem_filter.mp hu').1 (mem_filter.mp hv').1 hadj
        · intro u hu v hv hadj
          rcases mem_insert.mp hu with rfl | hu' <;> rcases mem_insert.mp hv with rfl | hv'
          · exact G.loopless.irrefl _ hadj
          · exact (mem_filter.mp hv').2 hadj.symm
          · exact (mem_filter.mp hu').2 hadj
          · exact hI (mem_sdiff.mp (mem_filter.mp hu').1).1 (mem_sdiff.mp (mem_filter.mp hv').1).1 hadj
        · intro u hu v hv hadj
          rcases mem_insert.mp hu with rfl | hu' <;> rcases mem_insert.mp hv with rfl | hv'
          · exact G.loopless.irrefl _ hadj
          · exact hAz_nadj v hv' hadj.symm
          · exact hAz_nadj u hu' hadj
          · exact hI (mem_sdiff.mp (mem_sdiff.mp hu').1).1 (mem_sdiff.mp (mem_sdiff.mp hv').1).1 hadj
        · intro v
          by_cases hvI : v ∈ I
          · rcases hcovI v hvI with h | h | h
            · exact Or.inl (mem_insert_of_mem h)
            · exact Or.inr (Or.inl (mem_insert_of_mem h))
            · exact Or.inr (Or.inr (mem_insert_of_mem h))
          · have hvT : v ∈ T := mem_sdiff.mpr ⟨mem_univ v, hvI⟩
            rw [hTeq] at hvT
            simp only [mem_insert, mem_singleton] at hvT
            rcases hvT with rfl | rfl | rfl
            · exact Or.inl (mem_insert_self _ _)
            · exact Or.inr (Or.inl (mem_insert_self _ _))
            · exact Or.inr (Or.inr (mem_insert_self _ _))
  -- Case C: `α(G) ≤ 2` (`4 ≤ |V| ≤ 6`).
  -- Show there exists a partition into `≤ 3` independent sets of size `≤ 2` (i.e. a matching
  -- covering `|V| - 3` pairs in the complement graph `Gᶜ`), or else `G` contains `K₄` or `W₅`!
  push Not at hα3
  have hα2 : ∀ a b c : V, a ≠ b → a ≠ c → b ≠ c → G.Adj a b ∨ G.Adj a c ∨ G.Adj b c := by
    intro a b c hab hac hbc
    by_contra hno
    push Not at hno
    have hind : IsIndepSet G ({a, b, c} : Finset V) := by
      intro u hu v hv hadj
      simp only [mem_insert, mem_singleton] at hu hv
      rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl
      · exact G.loopless.irrefl _ hadj
      · exact hno.1 hadj
      · exact hno.2.1 hadj
      · exact hno.1 hadj.symm
      · exact G.loopless.irrefl _ hadj
      · exact hno.2.2 hadj
      · exact hno.2.1 hadj.symm
      · exact hno.2.2 hadj.symm
      · exact G.loopless.irrefl _ hadj
    have hc3 : ({a, b, c} : Finset V).card = 3 := by
      rw [card_insert_of_notMem, card_pair hbc]; simp [hab, hac]
    have := hα3 {a, b, c} hind
    omega
  -- Subcase C1: `|V| = 4` (any `K₄`-free 4-vertex graph has a non-edge `{u, v}`).
  by_cases h4 : Fintype.card V = 4
  · have hnon : ∃ u v : V, u ≠ v ∧ ¬ G.Adj u v := by
      by_contra hall
      push Not at hall
      obtain ⟨a, b, c, d, hab, hac, had, hbc, hbd, hcd, _⟩ :=
        Finset.card_eq_four.mp (show (Finset.univ : Finset V).card = 4 by rw [Finset.card_univ]; exact h4)
      exact hk4 a b c d ⟨hall a b hab, hall a c hac, hall a d had, hall b c hbc, hall b d hbd, hall c d hcd⟩
    obtain ⟨u, v, huv, hnuv⟩ := hnon
    let R : Finset V := Finset.univ \ {u, v}
    have hR2 : R.card = 2 := by
      rw [Finset.card_sdiff_of_subset (subset_univ ({u, v} : Finset V)), Finset.card_univ, Finset.card_pair huv, h4]
    obtain ⟨x, y, hxy, hReq⟩ := Finset.card_eq_two.mp hR2
    refine mk3 {u, v} {x} {y} ?_ (IsIndepSet.singleton G x) (IsIndepSet.singleton G y) ?_
    · intro a ha b hb hadj
      simp only [mem_insert, mem_singleton] at ha hb
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      · exact G.loopless.irrefl _ hadj
      · exact hnuv hadj
      · exact hnuv hadj.symm
      · exact G.loopless.irrefl _ hadj
    · intro w
      by_cases hw : w ∈ ({u, v} : Finset V)
      · exact Or.inl hw
      · have hwR : w ∈ R := mem_sdiff.mpr ⟨mem_univ w, hw⟩
        rw [hReq, mem_insert, mem_singleton] at hwR
        rcases hwR with rfl | rfl
        · exact Or.inr (Or.inl (mem_singleton_self _))
        · exact Or.inr (Or.inr (mem_singleton_self _))
  -- Subcase C2: `|V| = 5` (two disjoint non-edges exist, else `K₄`!).
  by_cases h5 : Fintype.card V = 5
  · have h2pair : ∃ a b c d : V, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
        ¬ G.Adj a b ∧ ¬ G.Adj c d := by
      -- First pick any non-edge `{a, b}` (else `K₅` has `K₄`).
      have h1 : ∃ a b : V, a ≠ b ∧ ¬ G.Adj a b := by
        by_contra hall; push Not at hall
        let e := (Fintype.equivFinOfCardEq h5).symm
        exact hk4 (e 0) (e 1) (e 2) (e 3)
          ⟨hall _ _ (by simp), hall _ _ (by simp), hall _ _ (by simp),
           hall _ _ (by simp), hall _ _ (by simp), hall _ _ (by simp)⟩
      obtain ⟨a, b, hab, hnab⟩ := h1
      let R : Finset V := Finset.univ \ {a, b}
      have hR3 : R.card = 3 := by
        rw [Finset.card_sdiff_of_subset (subset_univ ({a, b} : Finset V)), Finset.card_univ, Finset.card_pair hab, h5]
      obtain ⟨x, y, z, hxy, hxz, hyz, hReq⟩ := Finset.card_eq_three.mp hR3
      have hRmem : ∀ w, w ∈ R → w ≠ a ∧ w ≠ b := fun w hw => by
        have h := (mem_sdiff.mp hw).2; simp only [mem_insert, mem_singleton, not_or] at h; exact h
      obtain ⟨hxa, hxb⟩ := hRmem x (by rw [hReq]; simp)
      obtain ⟨hya, hyb⟩ := hRmem y (by rw [hReq]; simp)
      obtain ⟨hza, hzb⟩ := hRmem z (by rw [hReq]; simp)
      by_cases h1 : ¬ G.Adj x y
      · exact ⟨a, b, x, y, hab, hxa.symm, hya.symm, hxb.symm, hyb.symm, hxy, hnab, h1⟩
      by_cases h2 : ¬ G.Adj x z
      · exact ⟨a, b, x, z, hab, hxa.symm, hza.symm, hxb.symm, hzb.symm, hxz, hnab, h2⟩
      by_cases h3 : ¬ G.Adj y z
      · exact ⟨a, b, y, z, hab, hya.symm, hza.symm, hyb.symm, hzb.symm, hyz, hnab, h3⟩
      push Not at h1 h2 h3
      -- `{x, y, z}` is a triangle; by `K₄`-free, `a` misses some vertex of `{x, y, z}` and `b` misses some vertex.
      have hma : ¬ G.Adj a x ∨ ¬ G.Adj a y ∨ ¬ G.Adj a z := by
        by_contra h; push Not at h; exact hk4 a x y z ⟨h.1, h.2.1, h.2.2, h1, h2, h3⟩
      have hmb : ¬ G.Adj b x ∨ ¬ G.Adj b y ∨ ¬ G.Adj b z := by
        by_contra h; push Not at h; exact hk4 b x y z ⟨h.1, h.2.1, h.2.2, h1, h2, h3⟩
      -- If `a` and `b` miss the same vertex `w ∈ {x, y, z}`, then `{a, b, w}` is an independent set of size 3, contradicting `hα2`!
      rcases hma with hax | hay | haz <;> rcases hmb with hbx | hby | hbz
      · exfalso; rcases hα2 a b x hab hxa.symm hxb.symm with h | h | h <;> first | exact hnab h | exact hax h | exact hbx h
      · exact ⟨a, x, b, y, hxa.symm, hab, hya.symm, hxb, hxy, hyb.symm, hax, hby⟩
      · exact ⟨a, x, b, z, hxa.symm, hab, hza.symm, hxb, hxz, hzb.symm, hax, hbz⟩
      · exact ⟨a, y, b, x, hya.symm, hab, hxa.symm, hyb, hxy.symm, hxb.symm, hay, hbx⟩
      · exfalso; rcases hα2 a b y hab hya.symm hyb.symm with h | h | h <;> first | exact hnab h | exact hay h | exact hby h
      · exact ⟨a, y, b, z, hya.symm, hab, hza.symm, hyb, hyz, hzb.symm, hay, hbz⟩
      · exact ⟨a, z, b, x, hza.symm, hab, hxa.symm, hzb, hxz.symm, hxb.symm, haz, hbx⟩
      · exact ⟨a, z, b, y, hza.symm, hab, hya.symm, hzb, hyz.symm, hyb.symm, haz, hby⟩
      · exfalso; rcases hα2 a b z hab hza.symm hzb.symm with h | h | h <;> first | exact hnab h | exact haz h | exact hbz h
    obtain ⟨a, b, c, d, hab, hac, had, hbc, hbd, hcd, hnab, hncd⟩ := h2pair
    let R : Finset V := Finset.univ \ {a, b, c, d}
    have hR1 : R.card = 1 := by
      rw [Finset.card_sdiff_of_subset (subset_univ ({a, b, c, d} : Finset V)), Finset.card_univ, h5]
      have h4c : ({a, b, c, d} : Finset V).card = 4 := by
        rw [card_insert_of_notMem, card_insert_of_notMem, card_pair hcd]
        · simp [hbc, hbd]
        · simp [hab, hac, had]
      omega
    obtain ⟨e, hReq⟩ := Finset.card_eq_one.mp hR1
    refine mk3 {a, b} {c, d} {e} ?_ ?_ (IsIndepSet.singleton G e) ?_
    · intro u hu v hv hadj
      simp only [mem_insert, mem_singleton] at hu hv
      rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
      · exact G.loopless.irrefl _ hadj
      · exact hnab hadj
      · exact hnab hadj.symm
      · exact G.loopless.irrefl _ hadj
    · intro u hu v hv hadj
      simp only [mem_insert, mem_singleton] at hu hv
      rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
      · exact G.loopless.irrefl _ hadj
      · exact hncd hadj
      · exact hncd hadj.symm
      · exact G.loopless.irrefl _ hadj
    · intro w
      by_cases h1 : w ∈ ({a, b} : Finset V)
      · exact Or.inl h1
      · by_cases h2 : w ∈ ({c, d} : Finset V)
        · exact Or.inr (Or.inl h2)
        · have hwR : w ∈ R := by
            refine mem_sdiff.mpr ⟨mem_univ w, ?_⟩
            simp only [mem_insert, mem_singleton, not_or] at h1 h2 ⊢
            exact ⟨h1.1, h1.2, h2.1, h2.2⟩
          rw [hReq] at hwR
          exact Or.inr (Or.inr hwR)
  -- Subcase C3: `|V| = 6`, `α(G) ≤ 2`, `K4Free G`, `W5Free G`.
  have h6 : Fintype.card V = 6 := by omega
  -- Step 1: Every vertex has at least one non-neighbor (else `G = W₅`!).
  have hnon_nbr : ∀ v : V, ∃ u : V, u ≠ v ∧ ¬ G.Adj v u := by
    intro v
    by_contra hall
    push Not at hall
    -- `v` is adjacent to all 5 other vertices `U = univ.erase v`.
    -- `G[U]` is triangle-free (since `K₄`-free) and has `α ≤ 2` (since `hα2`), hence is a 5-cycle!
    have hU5 : (Finset.univ.erase v).card = 5 := by rw [Finset.card_erase_of_mem (mem_univ v), Finset.card_univ, h6]
    have htf : ∀ a b c : V, a ≠ v → b ≠ v → c ≠ v → ¬ (G.Adj a b ∧ G.Adj a c ∧ G.Adj b c) := by
      rintro a b c hav hbv hcv ⟨hab, hac, hbc⟩
      exact hk4 v a b c ⟨hall a hav, hall b hbv, hall c hcv, hab, hac, hbc⟩
    -- Every `x ∈ U` has degree `≤ 2` in `G[U]` (else 3 neighbors in `U` form an independent set of size 3 by `htf`, contradicting `hα2`!)
    -- and degree `≥ 2` in `G[U]` (else 3 non-neighbors in `U` would form a triangle by `hα2`, contradicting `htf`!).
    have hdeg2 : ∀ x : V, x ≠ v → (Finset.univ.filter fun y => y ≠ v ∧ G.Adj x y).card = 2 := by
      intro x hx
      let Nx := Finset.univ.filter fun y => y ≠ v ∧ G.Adj x y
      let Mx := Finset.univ.filter fun y => y ≠ v ∧ y ≠ x ∧ ¬ G.Adj x y
      have hdisj : Disjoint Nx Mx := by
        rw [Finset.disjoint_left]; intro y h1 h2; exact (mem_filter.mp h2).2.2.2 (mem_filter.mp h1).2.2
      have hunion : Nx ∪ Mx = (Finset.univ.erase v).erase x := by
        ext y; simp only [Nx, Mx, mem_union, mem_filter, mem_univ, true_and, mem_erase, and_true]
        constructor
        · rintro (⟨hyv, hxy⟩ | ⟨hyv, hyx, _⟩)
          · exact ⟨(G.ne_of_adj hxy).symm, hyv⟩
          · exact ⟨hyx, hyv⟩
        · rintro ⟨hyx, hyv⟩
          by_cases hxy : G.Adj x y
          · exact Or.inl ⟨hyv, hxy⟩
          · exact Or.inr ⟨hyv, hyx, hxy⟩
      have hsum4 : Nx.card + Mx.card = 4 := by
        rw [← Finset.card_union_of_disjoint hdisj, hunion,
          Finset.card_erase_of_mem (mem_erase.mpr ⟨hx, mem_univ x⟩), hU5]
      have hNx_le2 : Nx.card ≤ 2 := by
        by_contra hgt
        obtain ⟨s, hs, hsc⟩ := Finset.exists_subset_card_eq (show 3 ≤ Nx.card by omega)
        obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp hsc
        have ha := mem_filter.mp (hs (show a ∈ ({a, b, c} : Finset V) by simp))
        have hb := mem_filter.mp (hs (show b ∈ ({a, b, c} : Finset V) by simp))
        have hc := mem_filter.mp (hs (show c ∈ ({a, b, c} : Finset V) by simp))
        rcases hα2 a b c hab hac hbc with h | h | h
        · exact htf x a b hx ha.2.1 hb.2.1 ⟨ha.2.2, hb.2.2, h⟩
        · exact htf x a c hx ha.2.1 hc.2.1 ⟨ha.2.2, hc.2.2, h⟩
        · exact htf x b c hx hb.2.1 hc.2.1 ⟨hb.2.2, hc.2.2, h⟩
      have hMx_le2 : Mx.card ≤ 2 := by
        by_contra hgt
        obtain ⟨s, hs, hsc⟩ := Finset.exists_subset_card_eq (show 3 ≤ Mx.card by omega)
        obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp hsc
        have ha := mem_filter.mp (hs (show a ∈ ({a, b, c} : Finset V) by simp))
        have hb := mem_filter.mp (hs (show b ∈ ({a, b, c} : Finset V) by simp))
        have hc := mem_filter.mp (hs (show c ∈ ({a, b, c} : Finset V) by simp))
        have hab_e : G.Adj a b := (hα2 x a b ha.2.2.1.symm hb.2.2.1.symm hab).resolve_left ha.2.2.2 |>.resolve_left hb.2.2.2
        have hac_e : G.Adj a c := (hα2 x a c ha.2.2.1.symm hc.2.2.1.symm hac).resolve_left ha.2.2.2 |>.resolve_left hc.2.2.2
        have hbc_e : G.Adj b c := (hα2 x b c hb.2.2.1.symm hc.2.2.1.symm hbc).resolve_left hb.2.2.2 |>.resolve_left hc.2.2.2
        exact htf a b c ha.2.1 hb.2.1 hc.2.1 ⟨hab_e, hac_e, hbc_e⟩
      change Nx.card = 2
      omega
    -- Construct the 5-cycle `r0 ~ r1 ~ r2 ~ r3 ~ r4 ~ r0` in `U`!
    obtain ⟨r0, hr0U⟩ := Finset.card_pos.mp (show 0 < (Finset.univ.erase v).card by omega)
    have hr0v : r0 ≠ v := (mem_erase.mp hr0U).1
    obtain ⟨r1, r4, h14, hN0⟩ := Finset.card_eq_two.mp (hdeg2 r0 hr0v)
    have hr1 : r1 ≠ v ∧ G.Adj r0 r1 :=
      (mem_filter.mp (show r1 ∈ Finset.univ.filter (fun y => y ≠ v ∧ G.Adj r0 y) by rw [hN0]; simp)).2
    have hr4 : r4 ≠ v ∧ G.Adj r0 r4 :=
      (mem_filter.mp (show r4 ∈ Finset.univ.filter (fun y => y ≠ v ∧ G.Adj r0 y) by rw [hN0]; simp)).2
    have h01 : r0 ≠ r1 := G.ne_of_adj hr1.2
    have h04 : r0 ≠ r4 := G.ne_of_adj hr4.2
    have hn14 : ¬ G.Adj r1 r4 := fun h => htf r0 r1 r4 hr0v hr1.1 hr4.1 ⟨hr1.2, hr4.2, h⟩
    -- Neighbors of `r1` in `U` are `{r0, r2}` for some `r2 ∉ {v, r0, r1, r4}`:
    have hN1_card := hdeg2 r1 hr1.1
    have hr0_N1 : r0 ∈ Finset.univ.filter (fun y => y ≠ v ∧ G.Adj r1 y) :=
      mem_filter.mpr ⟨mem_univ r0, hr0v, hr1.2.symm⟩
    have hN1_er : ((Finset.univ.filter fun y => y ≠ v ∧ G.Adj r1 y).erase r0).card = 1 := by
      rw [Finset.card_erase_of_mem hr0_N1, hN1_card]
    obtain ⟨r2, hN1_eq⟩ := Finset.card_eq_one.mp hN1_er
    have hr2_mem : r2 ∈ (Finset.univ.filter fun y => y ≠ v ∧ G.Adj r1 y).erase r0 := by rw [hN1_eq]; simp
    have h20 : r2 ≠ r0 := (mem_erase.mp hr2_mem).1
    have hr2 : r2 ≠ v ∧ G.Adj r1 r2 := (mem_filter.mp (mem_erase.mp hr2_mem).2).2
    have h12 : r1 ≠ r2 := G.ne_of_adj hr2.2
    have h24 : r2 ≠ r4 := fun h => hn14 (h ▸ hr2.2)
    -- Remaining 5th vertex `r3` of `U` must be adjacent to both `r2` and `r4`!
    let S4 : Finset V := {r0, r1, r2, r4}
    have hS4sub : S4 ⊆ Finset.univ.erase v := by
      intro w hw; simp only [S4, mem_insert, mem_singleton] at hw
      rcases hw with rfl | rfl | rfl | rfl
      · exact mem_erase.mpr ⟨hr0v, mem_univ _⟩
      · exact mem_erase.mpr ⟨hr1.1, mem_univ _⟩
      · exact mem_erase.mpr ⟨hr2.1, mem_univ _⟩
      · exact mem_erase.mpr ⟨hr4.1, mem_univ _⟩
    have hS4c : S4.card = 4 := by
      rw [card_insert_of_notMem, card_insert_of_notMem, card_pair h24]
      · simp [h12, h14]
      · simp [h01, h20.symm, h04]
    have hRem : ((Finset.univ.erase v) \ S4).card = 1 := by rw [Finset.card_sdiff_of_subset hS4sub, hU5, hS4c]
    obtain ⟨r3, hr3eq⟩ := Finset.card_eq_one.mp hRem
    have hr3_mem : r3 ∈ (Finset.univ.erase v) \ S4 := by rw [hr3eq]; simp
    have hr3v : r3 ≠ v := (mem_erase.mp (mem_sdiff.mp hr3_mem).1).1
    have hr3not : r3 ≠ r0 ∧ r3 ≠ r1 ∧ r3 ≠ r2 ∧ r3 ≠ r4 := by
      have := (mem_sdiff.mp hr3_mem).2
      simp only [S4, mem_insert, mem_singleton, not_or] at this
      exact this
    have hn02 : ¬ G.Adj r0 r2 := fun h => htf r0 r1 r2 hr0v hr1.1 hr2.1 ⟨hr1.2, h, hr2.2⟩
    have hn03 : ¬ G.Adj r0 r3 := by
      intro h
      have : r3 ∈ Finset.univ.filter (fun y => y ≠ v ∧ G.Adj r0 y) := mem_filter.mpr ⟨mem_univ _, hr3v, h⟩
      rw [hN0, mem_insert, mem_singleton] at this
      rcases this with h1 | h4 <;> [exact hr3not.2.1 h1; exact hr3not.2.2.2 h4]
    have h23 : G.Adj r2 r3 :=
      (hα2 r0 r2 r3 h20.symm hr3not.1.symm hr3not.2.2.1.symm).resolve_left hn02 |>.resolve_left hn03
    have hn13 : ¬ G.Adj r1 r3 := fun h => htf r1 r2 r3 hr1.1 hr2.1 hr3v ⟨hr2.2, h, h23⟩
    have h34 : G.Adj r3 r4 :=
      ((hα2 r1 r3 r4 hr3not.2.1.symm h14 hr3not.2.2.2).resolve_left hn13 |>.resolve_left hn14)
    let rim : Fin 5 → V := fun i => match i.val with
      | 0 => r0 | 1 => r1 | 2 => r2 | 3 => r3 | _ => r4
    have hrim_eval : rim 0 = r0 ∧ rim 1 = r1 ∧ rim 2 = r2 ∧ rim 3 = r3 ∧ rim 4 = r4 :=
      ⟨rfl, rfl, rfl, rfl, rfl⟩
    have h5cases : ∀ i : Fin 5, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by decide
    have hrim_inj : Function.Injective rim := by
      intro i j hij
      rcases h5cases i with rfl | rfl | rfl | rfl | rfl <;>
        rcases h5cases j with rfl | rfl | rfl | rfl | rfl <;>
        simp only [hrim_eval.1, hrim_eval.2.1, hrim_eval.2.2.1, hrim_eval.2.2.2.1,
          hrim_eval.2.2.2.2] at hij
      all_goals
        first
        | rfl
        | exact absurd hij h01
        | exact absurd hij h20.symm
        | exact absurd hij hr3not.1.symm
        | exact absurd hij h04
        | exact absurd hij h01.symm
        | exact absurd hij h12
        | exact absurd hij hr3not.2.1.symm
        | exact absurd hij h14
        | exact absurd hij h20
        | exact absurd hij h12.symm
        | exact absurd hij hr3not.2.2.1.symm
        | exact absurd hij h24
        | exact absurd hij hr3not.1
        | exact absurd hij hr3not.2.1
        | exact absurd hij hr3not.2.2.1
        | exact absurd hij hr3not.2.2.2
        | exact absurd hij h04.symm
        | exact absurd hij h14.symm
        | exact absurd hij h24.symm
        | exact absurd hij hr3not.2.2.2.symm
    refine hw5 v rim hrim_inj ⟨?_, ?_⟩
    · intro i
      rcases h5cases i with rfl | rfl | rfl | rfl | rfl
      · exact hall r0 hr0v
      · exact hall r1 hr1.1
      · exact hall r2 hr2.1
      · exact hall r3 hr3v
      · exact hall r4 hr4.1
    · intro i
      rcases h5cases i with rfl | rfl | rfl | rfl | rfl
      · exact hr1.2
      · exact hr2.2
      · exact h23
      · exact h34
      · exact hr4.2.symm
  -- Step 2: Every vertex has a non-neighbor, so a 3-matching in `Gᶜ` exists (else `K₄`!).
  -- First find a 2-matching in `Gᶜ`: pick non-edge `{a, b}`, then if `R = V \ {a, b}` has a non-edge
  -- `{c, d}` we have a 2-matching; otherwise `R` is a `K₄`, impossible!
  obtain ⟨a₀⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card V by omega)
  obtain ⟨b₀, hba0, hnab0⟩ := hnon_nbr a₀
  have h2m : ∃ a b c d e f : V,
      ({a, b, c, d, e, f} : Finset V) = Finset.univ ∧
      a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ a ≠ e ∧ a ≠ f ∧
      b ≠ c ∧ b ≠ d ∧ b ≠ e ∧ b ≠ f ∧
      c ≠ d ∧ c ≠ e ∧ c ≠ f ∧ d ≠ e ∧ d ≠ f ∧ e ≠ f ∧
      ¬ G.Adj a b ∧ ¬ G.Adj c d := by
    let R := Finset.univ \ {a₀, b₀}
    have hR4 : R.card = 4 := by
      rw [Finset.card_sdiff_of_subset (subset_univ ({a₀, b₀} : Finset V)), Finset.card_univ, Finset.card_pair hba0.symm, h6]
    obtain ⟨x, y, z, w, hxy, hxz, hxw, hyz, hyw, hzw, hReq⟩ := Finset.card_eq_four.mp hR4
    have hRne : ∀ u ∈ R, u ≠ a₀ ∧ u ≠ b₀ := fun u hu => by
      have := (mem_sdiff.mp hu).2; simp only [mem_insert, mem_singleton, not_or] at this; exact this
    have hpack : ∀ u₁ u₂ u₃ u₄ : V,
        ({u₁, u₂, u₃, u₄} : Finset V) = R →
        u₁ ≠ u₂ → u₁ ≠ u₃ → u₁ ≠ u₄ → u₂ ≠ u₃ → u₂ ≠ u₄ → u₃ ≠ u₄ → ¬ G.Adj u₁ u₂ →
        ∃ a b c d e f : V, ({a, b, c, d, e, f} : Finset V) = Finset.univ ∧
          a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ a ≠ e ∧ a ≠ f ∧ b ≠ c ∧ b ≠ d ∧ b ≠ e ∧ b ≠ f ∧
          c ≠ d ∧ c ≠ e ∧ c ≠ f ∧ d ≠ e ∧ d ≠ f ∧ e ≠ f ∧ ¬ G.Adj a b ∧ ¬ G.Adj c d := by
      intro u₁ u₂ u₃ u₄ hset h12 h13 h14 h23 h24 h34 hnu12
      obtain ⟨h1a, h1b⟩ := hRne u₁ (by rw [← hset]; simp)
      obtain ⟨h2a, h2b⟩ := hRne u₂ (by rw [← hset]; simp)
      obtain ⟨h3a, h3b⟩ := hRne u₃ (by rw [← hset]; simp)
      obtain ⟨h4a, h4b⟩ := hRne u₄ (by rw [← hset]; simp)
      refine ⟨a₀, b₀, u₁, u₂, u₃, u₄, ?_, hba0.symm, h1a.symm, h2a.symm, h3a.symm, h4a.symm,
        h1b.symm, h2b.symm, h3b.symm, h4b.symm, h12, h13, h14, h23, h24, h34, hnab0, hnu12⟩
      ext v
      simp only [mem_insert, mem_singleton, mem_univ, iff_true]
      by_cases hv : v ∈ ({a₀, b₀} : Finset V)
      · simp only [mem_insert, mem_singleton] at hv; tauto
      · have hvR : v ∈ R := mem_sdiff.mpr ⟨mem_univ v, hv⟩
        rw [← hset] at hvR; simp only [mem_insert, mem_singleton] at hvR; tauto
    by_cases h1 : ¬ G.Adj x y
    · exact hpack x y z w hReq.symm hxy hxz hxw hyz hyw hzw h1
    by_cases h2 : ¬ G.Adj x z
    · exact hpack x z y w (by rw [hReq]; ext u; simp; tauto) hxz hxy hxw hyz.symm hzw hyw h2
    by_cases h3 : ¬ G.Adj x w
    · exact hpack x w y z (by rw [hReq]; ext u; simp; tauto) hxw hxy hxz hyw.symm hzw.symm hyz h3
    by_cases h4' : ¬ G.Adj y z
    · exact hpack y z x w (by rw [hReq]; ext u; simp; tauto) hyz hxy.symm hyw hxz.symm hzw hxw h4'
    by_cases h5' : ¬ G.Adj y w
    · exact hpack y w x z (by rw [hReq]; ext u; simp; tauto) hyw hxy.symm hyz hxw.symm hzw.symm hxz h5'
    by_cases h6' : ¬ G.Adj z w
    · exact hpack z w x y (by rw [hReq]; ext u; simp; tauto) hzw hxz.symm hyz.symm hxw.symm hyw.symm hxy h6'
    push Not at h1 h2 h3 h4' h5' h6'
    exact absurd ⟨h1, h2, h3, h4', h5', h6'⟩ (hk4 x y z w)
  obtain ⟨a, b, c, d, e, f, hall, hab, hac, had, hae, haf, hbc, hbd, hbe, hbf,
    hcd, hce, hcf, hde, hdf, hef, hnab, hncd⟩ := h2m
  have mk3_pairs : ∀ u₁ v₁ u₂ v₂ u₃ v₃ : V,
      (∀ w : V, w = u₁ ∨ w = v₁ ∨ w = u₂ ∨ w = v₂ ∨ w = u₃ ∨ w = v₃) →
      ¬ G.Adj u₁ v₁ → ¬ G.Adj u₂ v₂ → ¬ G.Adj u₃ v₃ → Nonempty (G.Coloring (Fin 3)) := by
    intro u₁ v₁ u₂ v₂ u₃ v₃ hcov h1 h2 h3
    refine mk3 {u₁, v₁} {u₂, v₂} {u₃, v₃} ?_ ?_ ?_ ?_
    · intro x hx y hy hxy
      simp only [mem_insert, mem_singleton] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      · exact G.loopless.irrefl _ hxy
      · exact h1 hxy
      · exact h1 hxy.symm
      · exact G.loopless.irrefl _ hxy
    · intro x hx y hy hxy
      simp only [mem_insert, mem_singleton] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      · exact G.loopless.irrefl _ hxy
      · exact h2 hxy
      · exact h2 hxy.symm
      · exact G.loopless.irrefl _ hxy
    · intro x hx y hy hxy
      simp only [mem_insert, mem_singleton] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      · exact G.loopless.irrefl _ hxy
      · exact h3 hxy
      · exact h3 hxy.symm
      · exact G.loopless.irrefl _ hxy
    · intro w; simp only [mem_insert, mem_singleton]; rcases hcov w with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  have hcov_all : ∀ w : V, w = a ∨ w = b ∨ w = c ∨ w = d ∨ w = e ∨ w = f := by
    intro w
    have hw : w ∈ ({a, b, c, d, e, f} : Finset V) := by rw [hall]; exact mem_univ w
    simp only [mem_insert, mem_singleton] at hw
    exact hw
  -- Now test for a 3-matching in `Gᶜ` directly across all pairs!
  by_cases hnef : ¬ G.Adj e f
  · exact mk3_pairs a b c d e f hcov_all hnab hncd hnef
  push Not at hnef
  -- Single unified symmetry lemma: given non-edges `{a', b'}`, `{c', d'}` and `{a', e}`, build a 3-matching in `Gᶜ`!
  have hsymm : ∀ a' b' c' d' : V,
      (∀ w : V, w = a' ∨ w = b' ∨ w = c' ∨ w = d' ∨ w = e ∨ w = f) →
      a' ≠ b' → a' ≠ c' → a' ≠ d' → a' ≠ e → a' ≠ f →
      b' ≠ c' → b' ≠ d' → b' ≠ e → b' ≠ f →
      c' ≠ d' → c' ≠ e → c' ≠ f → d' ≠ e → d' ≠ f →
      ¬ G.Adj a' b' → ¬ G.Adj c' d' → ¬ G.Adj a' e → Nonempty (G.Coloring (Fin 3)) := by
    intro a' b' c' d' hcov' hab' _ _ hae' _ hbc' hbd' hbe' _ hcd' hce' hcf' hde' hdf' hnab' hncd' hae_n'
    by_cases hbf_n : ¬ G.Adj b' f
    · exact mk3_pairs a' e b' f c' d' (fun w => by rcases hcov' w with rfl | rfl | rfl | rfl | rfl | rfl <;> simp) hae_n' hbf_n hncd'
    push Not at hbf_n
    by_cases hbe_n : ¬ G.Adj b' e
    · exfalso; rcases hα2 a' b' e hab' hae' hbe' with h | h | h <;> first | exact hnab' h | exact hae_n' h | exact hbe_n h
    push Not at hbe_n
    by_cases hcf_n : ¬ G.Adj c' f
    · by_cases hbd_n : ¬ G.Adj b' d'
      · exact mk3_pairs a' e c' f b' d' (fun w => by rcases hcov' w with rfl | rfl | rfl | rfl | rfl | rfl <;> simp) hae_n' hcf_n hbd_n
      by_cases hde_n : ¬ G.Adj d' e
      · exact mk3_pairs a' b' c' f d' e (fun w => by rcases hcov' w with rfl | rfl | rfl | rfl | rfl | rfl <;> simp) hnab' hcf_n hde_n
      by_cases hdf_n : ¬ G.Adj d' f
      · exfalso; rcases hα2 c' d' f hcd' hcf' hdf' with h | h | h <;> first | exact hncd' h | exact hcf_n h | exact hdf_n h
      push Not at hbd_n hde_n hdf_n
      exact absurd ⟨hbd_n, hbe_n, hbf_n, hde_n, hdf_n, hnef⟩ (hk4 b' d' e f)
    by_cases hdf_n : ¬ G.Adj d' f
    · by_cases hbc_n : ¬ G.Adj b' c'
      · exact mk3_pairs a' e d' f b' c' (fun w => by rcases hcov' w with rfl | rfl | rfl | rfl | rfl | rfl <;> simp) hae_n' hdf_n hbc_n
      by_cases hce_n : ¬ G.Adj c' e
      · exact mk3_pairs a' b' d' f c' e (fun w => by rcases hcov' w with rfl | rfl | rfl | rfl | rfl | rfl <;> simp) hnab' hdf_n hce_n
      push Not at hbc_n hce_n hcf_n
      exact absurd ⟨hbc_n, hbe_n, hbf_n, hce_n, hcf_n, hnef⟩ (hk4 b' c' e f)
    push Not at hcf_n hdf_n
    have haf_n : ¬ G.Adj a' f := by
      obtain ⟨u, huf, hnf⟩ := hnon_nbr f
      rcases hcov' u with rfl | rfl | rfl | rfl | rfl | rfl
      · exact fun h => hnf h.symm
      · exact absurd hbf_n.symm hnf
      · exact absurd hcf_n.symm hnf
      · exact absurd hdf_n.symm hnf
      · exact absurd hnef.symm hnf
      · exact absurd rfl huf
    by_cases hbd_n : ¬ G.Adj b' d'
    · by_cases hce_n : ¬ G.Adj c' e
      · exact mk3_pairs a' f b' d' c' e (fun w => by rcases hcov' w with rfl | rfl | rfl | rfl | rfl | rfl <;> simp) haf_n hbd_n hce_n
      by_cases hbc_n : ¬ G.Adj b' c'
      · exfalso; rcases hα2 b' c' d' hbc' hbd' hcd' with h | h | h <;> first | exact hbc_n h | exact hbd_n h | exact hncd' h
      push Not at hce_n hbc_n
      exact absurd ⟨hbc_n, hbe_n, hbf_n, hce_n, hcf_n, hnef⟩ (hk4 b' c' e f)
    push Not at hbd_n
    by_cases hde_n : ¬ G.Adj d' e
    · by_cases hbc_n : ¬ G.Adj b' c'
      · exact mk3_pairs a' f b' c' d' e (fun w => by rcases hcov' w with rfl | rfl | rfl | rfl | rfl | rfl <;> simp) haf_n hbc_n hde_n
      by_cases hce_n : ¬ G.Adj c' e
      · exfalso; rcases hα2 c' d' e hcd' hce' hde' with h | h | h <;> first | exact hncd' h | exact hce_n h | exact hde_n h
      push Not at hbc_n hce_n
      exact absurd ⟨hbc_n, hbe_n, hbf_n, hce_n, hcf_n, hnef⟩ (hk4 b' c' e f)
    push Not at hde_n
    exact absurd ⟨hbd_n, hbe_n, hbf_n, hde_n, hdf_n, hnef⟩ (hk4 b' d' e f)
  -- By `hnon_nbr e`, `e` misses at least one of `{a, b, c, d}`!
  have he_non : ¬ G.Adj a e ∨ ¬ G.Adj b e ∨ ¬ G.Adj c e ∨ ¬ G.Adj d e := by
    obtain ⟨u, hue, hne⟩ := hnon_nbr e
    rcases hcov_all u with rfl | rfl | rfl | rfl | rfl | rfl
    · exact Or.inl (fun h => hne h.symm)
    · exact Or.inr (Or.inl (fun h => hne h.symm))
    · exact Or.inr (Or.inr (Or.inl (fun h => hne h.symm)))
    · exact Or.inr (Or.inr (Or.inr (fun h => hne h.symm)))
    · exact absurd rfl hue
    · exact absurd hnef hne
  rcases he_non with hae_n | hbe_n | hce_n | hde_n
  · exact hsymm a b c d hcov_all hab hac had hae haf hbc hbd hbe hbf hcd hce hcf hde hdf hnab hncd hae_n
  · exact hsymm b a c d (fun w => by rcases hcov_all w with rfl | rfl | rfl | rfl | rfl | rfl <;> simp)
      hab.symm hbc hbd hbe hbf hac had hae haf hcd hce hcf hde hdf (fun h => hnab h.symm) hncd hbe_n
  · exact hsymm c d a b (fun w => by rcases hcov_all w with rfl | rfl | rfl | rfl | rfl | rfl <;> simp)
      hcd hac.symm hbc.symm hce hcf had.symm hbd.symm hde hdf hab hae haf hbe hbf hncd hnab hce_n
  · exact hsymm d c a b (fun w => by rcases hcov_all w with rfl | rfl | rfl | rfl | rfl | rfl <;> simp)
      hcd.symm had.symm hbd.symm hde hdf hac.symm hbc.symm hce hcf hab hae haf hbe hbf (fun h => hncd h.symm) hnab hde_n

/-- **Theorem 2.1 (`n = 7` unconditional upper bound):** Every `{K₄, W₅}`-free graph on `7`
vertices admits a fractional coloring of total weight **`7 / 2`** (averaging the seven
vertex-deleted 3-colorings with weight `1 / 6` each!). -/
theorem chi_f_le_seven_halves_of_k4_w5_free_seven {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hcard : Fintype.card V = 7) (hk4 : K4Free G) (hw5 : W5Free G) :
    ∃ fc : FractionalColoring G, fc.totalWeight = 7 / 2 := by
  classical
  have hdel3 : ∀ v : V, Nonempty ((G.induce {u : V | u ≠ v}).Coloring (Fin 3)) := by
    intro v
    apply three_colorable_of_k4_w5_free_le_six
    · change Fintype.card {u : V // u ≠ v} ≤ 6
      rw [Fintype.card_subtype_compl, hcard]; simp
    · rintro ⟨a, _⟩ ⟨b, _⟩ ⟨c, _⟩ ⟨d, _⟩ h; exact hk4 a b c d h
    · rintro ⟨hub, _⟩ rim hrim ⟨hh, hr⟩
      exact hw5 hub (fun i => (rim i).val) (fun i j hij => hrim (Subtype.ext hij)) ⟨hh, hr⟩
  let col : ∀ v : V, (G.induce {u : V | u ≠ v}).Coloring (Fin 3) := fun v => Classical.choice (hdel3 v)
  let e : Fin 7 ≃ V := (Fintype.equivFinOfCardEq hcard).symm
  let sets21 : Fin 21 → Finset V := fun idx =>
    let v := e ⟨idx.val / 3, by omega⟩
    let c : Fin 3 := ⟨idx.val % 3, Nat.mod_lt _ (by decide)⟩
    Finset.univ.filter fun u : V => ∃ h : u ≠ v, col v ⟨u, h⟩ = c
  let fc : FractionalColoring G := {
    numSets := 21
    sets := sets21
    weight := fun _ => 1 / 6
    nonneg := fun _ => by norm_num
    indep := fun idx => by
      intro u hu w hw hadj
      simp only [sets21, mem_filter, mem_univ, true_and] at hu hw
      obtain ⟨hu', hcu⟩ := hu
      obtain ⟨hw', hcw⟩ := hw
      exact (col (e ⟨idx.val / 3, by omega⟩)).valid
        (show (SimpleGraph.induce {u | u ≠ e ⟨idx.val / 3, by omega⟩} G).Adj ⟨u, hu'⟩ ⟨w, hw'⟩ from hadj)
        (hcu.trans hcw.symm)
    covers := fun u => by
      -- For each `v ≠ u` (`6` vertices), `u` belongs to exactly one of the 3 color classes of `col v`!
      have hreidx :
          (∑ idx : Fin 21, if u ∈ sets21 idx then (1 / 6 : ℚ) else 0) =
          ∑ i : Fin 7, ∑ c : Fin 3,
            if ∃ h : u ≠ e i, col (e i) ⟨u, h⟩ = c then (1 / 6 : ℚ) else 0 := by
        let bij : Fin 7 × Fin 3 ≃ Fin 21 := {
          toFun := fun p => ⟨3 * p.1.val + p.2.val, by omega⟩
          invFun := fun idx => (⟨idx.val / 3, by omega⟩, ⟨idx.val % 3, Nat.mod_lt _ (by decide)⟩)
          left_inv := fun ⟨i, c⟩ => Prod.ext (Fin.ext (by dsimp only; omega)) (Fin.ext (by dsimp only; omega))
          right_inv := fun idx => by apply Fin.ext; simp; omega
        }
        symm
        rw [← Fintype.sum_prod_type (f := fun p : Fin 7 × Fin 3 =>
          if ∃ h : u ≠ e p.1, col (e p.1) ⟨u, h⟩ = p.2 then (1 / 6 : ℚ) else 0)]
        refine Fintype.sum_equiv bij _ _ fun ⟨i, c⟩ => ?_
        have hi : (⟨(3 * i.val + c.val) / 3, by omega⟩ : Fin 7) = i := Fin.ext (by dsimp only; omega)
        have hc : (⟨(3 * i.val + c.val) % 3, Nat.mod_lt _ (by decide)⟩ : Fin 3) = c := Fin.ext (by dsimp only; omega)
        simp only [bij, Equiv.coe_fn_mk, sets21, mem_filter, mem_univ, true_and]
        have hstep : ∀ (i' : Fin 7) (c' : Fin 3), i' = i → c' = c →
            (if ∃ h : u ≠ e i, col (e i) ⟨u, h⟩ = c then (1 / 6 : ℚ) else 0) =
            (if ∃ h : u ≠ e i', col (e i') ⟨u, h⟩ = c' then (1 / 6 : ℚ) else 0) := by
          rintro _ _ rfl rfl; rfl
        exact hstep _ _ hi hc
      rw [hreidx]
      have hinner : ∀ i : Fin 7,
          (∑ c : Fin 3, if ∃ h : u ≠ e i, col (e i) ⟨u, h⟩ = c then (1 / 6 : ℚ) else 0) =
          if e i = u then 0 else 1 / 6 := by
        intro i
        by_cases hiu : e i = u
        · simp [hiu]
        · have hne : u ≠ e i := Ne.symm hiu
          have h1 : ∀ c : Fin 3, (∃ h : u ≠ e i, col (e i) ⟨u, h⟩ = c) ↔ col (e i) ⟨u, hne⟩ = c := by
            intro c
            constructor
            · rintro ⟨_, hc⟩; exact hc
            · intro hc; exact ⟨hne, hc⟩
          simp [hiu, h1]
      rw [Finset.sum_congr rfl fun i _ => hinner i]
      have hcount :
          (∑ i : Fin 7, if e i = u then (0 : ℚ) else 1 / 6) = 1 := by
        have hsum_er := Finset.add_sum_erase Finset.univ (fun i : Fin 7 => if e i = u then (0 : ℚ) else 1 / 6)
          (mem_univ (e.symm u))
        have hzero : (if e (e.symm u) = u then (0 : ℚ) else 1 / 6) = 0 := by simp
        have hrest : ∑ i ∈ Finset.univ.erase (e.symm u), (if e i = u then (0 : ℚ) else 1 / 6) =
            ∑ _i ∈ Finset.univ.erase (e.symm u), (1 / 6 : ℚ) := by
          refine Finset.sum_congr rfl fun i hi => ?_
          have hne : e i ≠ u := fun h => (mem_erase.mp hi).1 (e.injective (h.trans (e.apply_symm_apply u).symm))
          simp [hne]
        have hcard6 : (Finset.univ.erase (e.symm u)).card = 6 := by
          rw [Finset.card_erase_of_mem (mem_univ _), Finset.card_univ, Fintype.card_fin]
        rw [← hsum_er, hzero, zero_add, hrest, Finset.sum_const, hcard6, nsmul_eq_mul]
        norm_num
      linarith
  }
  refine ⟨fc, ?_⟩
  dsimp [fc, FractionalColoring.totalWeight]
  norm_num

/-- **Theorem 2.1, part 1 (Small-Order Planar UDG Upper Bound, `n ≤ 6`, over `ℝ × ℝ`):**
Every finite planar UDG on `n ≤ 6` vertices admits a fractional coloring of weight `3` (built in
the proof from a proper 3-coloring). The bound `7 / 2` at `n = 7` is the next theorem,
`planar_udg_chi_f_le_seven_halves_of_seven`. `C41` shows that `K₃` and `M₇` attain the two values. -/
theorem planar_udg_chi_f_le_three_of_le_six {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {pts : V → ℝ × ℝ}
    (hUDG : IsUnitDistanceEmbedding G pts) (hcard : Fintype.card V ≤ 6) :
    ∃ fc : FractionalColoring G, fc.totalWeight = 3 := by
  obtain ⟨c⟩ := three_colorable_of_k4_w5_free_le_six G hcard (udg_k4_free hUDG) (udg_w5_free hUDG)
  exact ⟨FractionalColoring.ofColoring c, by rw [FractionalColoring.ofColoring_totalWeight]; norm_num⟩

theorem planar_udg_chi_f_le_seven_halves_of_seven {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {pts : V → ℝ × ℝ}
    (hUDG : IsUnitDistanceEmbedding G pts) (hcard : Fintype.card V = 7) :
    ∃ fc : FractionalColoring G, fc.totalWeight = 7 / 2 :=
  chi_f_le_seven_halves_of_k4_w5_free_seven G hcard (udg_k4_free hUDG) (udg_w5_free hUDG)

/-- The unique 8-vertex `δ ≥ 3`, `{K₄, K_{2,3}, W₅}`-free obstruction `G₈*` (`16` edges,
complement of the Wagner graph `M₈`, `χ_f = 4`, non-UDG via rigid triangle strip). -/
def g8StarEdges : List (Nat × Nat) :=
  [(0, 2), (0, 3), (0, 5), (0, 6), (1, 3), (1, 4), (1, 6), (1, 7),
   (2, 4), (2, 5), (2, 7), (3, 5), (3, 6), (4, 6), (4, 7), (5, 7)]

abbrev G8Star : SimpleGraph (Fin 8) := graphOfEdgeList 8 g8StarEdges

def g8StarPrimalSets : List (List Nat × Nat) :=
  [([0, 4], 1), ([1, 5], 1), ([2, 6], 1), ([3, 7], 1)]

def g8StarDualTree : IndepBoundTree :=
  .branch 0
    (.cover 1 [.tri 1 1 4 7])
    (.branch 1
      (.cover 1 [.edge 1 2 5])
      (.branch 2
        (.cover 1 [.edge 1 3 6])
        (.branch 3
          (.cover 1 [.edge 1 4 7])
          (.cover 1 [.edge 1 4 6, .edge 1 5 7]))))

theorem check_g8StarPrimal :
    checkPrimalCert 8 (edgeListAdjBool g8StarEdges) 1 g8StarPrimalSets = true := by decide

theorem check_g8StarDual :
    checkIndepBound (edgeListAdjBool g8StarEdges) (fun _ => 1) (List.range 8) 2 g8StarDualTree = true := by
  decide

theorem g8Star_chi_f_exact : HasFractionalChromaticNumber G8Star 4 := by
  refine hasFractionalChromaticNumber_of_primal_dual
    (fractionalColoringOfCert (G := G8Star) (edgeListAdjBool g8StarEdges) graphOfEdgeList_adj
      1 g8StarPrimalSets check_g8StarPrimal) ?_
    (fractionalCliqueOfTree (G := G8Star) (edgeListAdjBool g8StarEdges) graphOfEdgeList_adj
      (fun _ => 1) 2 (by decide) g8StarDualTree check_g8StarDual) ?_
  · rw [fractionalColoringOfCert_totalWeight]; norm_num [g8StarPrimalSets]
  · rw [fractionalCliqueOfTree_totalWeight]; simp; norm_num

/-- **Unconditional non-embeddability of `G₈*` in `ℝ × ℝ`** via `rigid_diamond_reflection`:
seed triangle `(0, 2, 5)` forces `1 = (-2, 1)` and `7 = (1, 1)` in lattice coordinates,
giving `sqDist (pts 1) (pts 7) = 9 ≠ 1`. -/
theorem not_udg_G8Star : ¬ ∃ pts : Fin 8 → ℝ × ℝ, IsUnitDistanceEmbedding G8Star pts := by
  rintro ⟨pts, hUDG⟩
  have he : ∀ u v : Fin 8, edgeListAdjBool g8StarEdges u.val v.val = true → sqDist (pts u) (pts v) = 1 :=
    fun u v h => hUDG.2 h
  have hne : ∀ u v : Fin 8, u ≠ v → pts u ≠ pts v := fun u v h heq => h (hUDG.1 heq)
  let o := pts 0
  let e1 := pts 2 - pts 0
  let e2 := pts 5 - pts 0
  have he1 : e1.1 ^ 2 + e1.2 ^ 2 = 1 := by simpa [sqDist, e1] using he 2 0 (by decide)
  have he2 : e2.1 ^ 2 + e2.2 ^ 2 = 1 := by simpa [sqDist, e2] using he 5 0 (by decide)
  have he12 : (e1.1 - e2.1) ^ 2 + (e1.2 - e2.2) ^ 2 = 1 := by
    have h := he 2 5 (by decide)
    have hx : e1.1 - e2.1 = (pts 2).1 - (pts 5).1 := by simp [e1, e2]
    have hy : e1.2 - e2.2 = (pts 2).2 - (pts 5).2 := by simp [e1, e2]
    simpa [sqDist, hx, hy] using h
  have hdot : e1.1 * e2.1 + e1.2 * e2.2 = 1 / 2 := by nlinarith
  have hp3 : pts 3 = (pts 0 + pts 5 - pts 2) := by
    have h := rigid_diamond_reflection (hne 2 3 (by decide))
      (he 0 5 (by decide)) (he 2 0 (by decide)) (he 2 5 (by decide))
      (he 3 0 (by decide)) (he 3 5 (by decide))
    ext <;> [exact congrArg Prod.fst h; exact congrArg Prod.snd h]
  have hp6 : pts 6 = (pts 0 + pts 3 - pts 5) := by
    have h := rigid_diamond_reflection (hne 5 6 (by decide))
      (he 0 3 (by decide)) (he 5 0 (by decide)) (he 5 3 (by decide))
      (he 6 0 (by decide)) (he 6 3 (by decide))
    ext <;> [exact congrArg Prod.fst h; exact congrArg Prod.snd h]
  have hp7 : pts 7 = (pts 2 + pts 5 - pts 0) := by
    have h := rigid_diamond_reflection (hne 0 7 (by decide))
      (he 2 5 (by decide)) (he 0 2 (by decide)) (he 0 5 (by decide))
      (he 7 2 (by decide)) (he 7 5 (by decide))
    ext <;> [exact congrArg Prod.fst h; exact congrArg Prod.snd h]
  have hp1 : pts 1 = (pts 3 + pts 6 - pts 0) := by
    have h := rigid_diamond_reflection (hne 0 1 (by decide))
      (he 3 6 (by decide)) (he 0 3 (by decide)) (he 0 6 (by decide))
      (he 1 3 (by decide)) (he 1 6 (by decide))
    ext <;> [exact congrArg Prod.fst h; exact congrArg Prod.snd h]
  -- Closing edge `(1, 7)` has vector `pts 7 - pts 1 = 3 * e1`, hence `sqDist = 9 ≠ 1`!
  have h17 := he 1 7 (by decide)
  have hdx : (pts 1).1 - (pts 7).1 = -3 * e1.1 := by
    simp only [hp1, hp7, hp6, hp3, e1, Prod.fst_add, Prod.fst_sub]; ring
  have hdy : (pts 1).2 - (pts 7).2 = -3 * e1.2 := by
    simp only [hp1, hp7, hp6, hp3, e1, Prod.snd_add, Prod.snd_sub]; ring
  simp only [sqDist, hdx, hdy] at h17
  nlinarith

/-- The unique 9-vertex `δ ≥ 3`, `{K₄, K_{2,3}, W₅}`-free obstruction `G₉*` (`18` edges,
`χ_f = 11 / 3`, non-UDG via rigid triangle strip). -/
def g9StarEdges : List (Nat × Nat) :=
  [(0, 3), (0, 4), (0, 6), (0, 7), (1, 4), (1, 5), (1, 6), (1, 8), (2, 5),
   (2, 7), (2, 8), (3, 7), (3, 8), (4, 6), (4, 7), (5, 6), (5, 8), (7, 8)]

abbrev G9Star : SimpleGraph (Fin 9) := graphOfEdgeList 9 g9StarEdges

def g9StarPrimalSets : List (List Nat × Nat) :=
  [([0, 1, 2], 2), ([2, 3, 4], 1), ([3, 4, 5], 2), ([1, 7], 1),
   ([5, 7], 1), ([6, 7], 1), ([0, 8], 1), ([6, 8], 2)]

def g9StarWeights : Nat → Nat
  | 7 => 2 | 8 => 2 | v => if v < 9 then 1 else 0

def g9StarDualTree : IndepBoundTree :=
  .branch 7
    (.cover 1 [.tri 1 1 5 6])
    (.branch 1
      (.cover 1 [.edge 1 0 3, .singleton 1 2])
      (.cover 1 [.tri 1 0 4 6, .tri 1 2 5 8, .edge 1 3 8]))

theorem check_g9StarPrimal :
    checkPrimalCert 9 (edgeListAdjBool g9StarEdges) 3 g9StarPrimalSets = true := by decide

theorem check_g9StarDual :
    checkIndepBound (edgeListAdjBool g9StarEdges) g9StarWeights (List.range 9) 3 g9StarDualTree = true := by
  decide

theorem g9Star_chi_f_exact : HasFractionalChromaticNumber G9Star (11 / 3) := by
  refine hasFractionalChromaticNumber_of_primal_dual
    (fractionalColoringOfCert (G := G9Star) (edgeListAdjBool g9StarEdges) graphOfEdgeList_adj
      3 g9StarPrimalSets check_g9StarPrimal) ?_
    (fractionalCliqueOfTree (G := G9Star) (edgeListAdjBool g9StarEdges) graphOfEdgeList_adj
      g9StarWeights 3 (by decide) g9StarDualTree check_g9StarDual) ?_
  · rw [fractionalColoringOfCert_totalWeight]; norm_num [g9StarPrimalSets]
  · rw [fractionalCliqueOfTree_totalWeight]
    have hsum : (∑ v : Fin 9, g9StarWeights v.val) = 11 := by decide
    rw [hsum]; norm_num

/-- **Unconditional non-embeddability of `G₉*` in `ℝ × ℝ`** via `rigid_diamond_reflection`:
seed triangle `(0, 3, 7)` forces `1 = (-2, 1)` and `8 = (1, 1)`, giving `sqDist (pts 1) (pts 8) = 9 ≠ 1`. -/
theorem not_udg_G9Star : ¬ ∃ pts : Fin 9 → ℝ × ℝ, IsUnitDistanceEmbedding G9Star pts := by
  rintro ⟨pts, hUDG⟩
  have he : ∀ u v : Fin 9, edgeListAdjBool g9StarEdges u.val v.val = true → sqDist (pts u) (pts v) = 1 :=
    fun u v h => hUDG.2 h
  have hne : ∀ u v : Fin 9, u ≠ v → pts u ≠ pts v := fun u v h heq => h (hUDG.1 heq)
  let e1 := pts 3 - pts 0
  have he1 : e1.1 ^ 2 + e1.2 ^ 2 = 1 := by simpa [sqDist, e1] using he 3 0 (by decide)
  have hp4 : pts 4 = (pts 0 + pts 7 - pts 3) := by
    have h := rigid_diamond_reflection (hne 3 4 (by decide))
      (he 0 7 (by decide)) (he 3 0 (by decide)) (he 3 7 (by decide))
      (he 4 0 (by decide)) (he 4 7 (by decide))
    ext <;> [exact congrArg Prod.fst h; exact congrArg Prod.snd h]
  have hp6 : pts 6 = (pts 0 + pts 4 - pts 7) := by
    have h := rigid_diamond_reflection (hne 7 6 (by decide))
      (he 0 4 (by decide)) (he 7 0 (by decide)) (he 7 4 (by decide))
      (he 6 0 (by decide)) (he 6 4 (by decide))
    ext <;> [exact congrArg Prod.fst h; exact congrArg Prod.snd h]
  have hp8 : pts 8 = (pts 3 + pts 7 - pts 0) := by
    have h := rigid_diamond_reflection (hne 0 8 (by decide))
      (he 3 7 (by decide)) (he 0 3 (by decide)) (he 0 7 (by decide))
      (he 8 3 (by decide)) (he 8 7 (by decide))
    ext <;> [exact congrArg Prod.fst h; exact congrArg Prod.snd h]
  have hp1 : pts 1 = (pts 4 + pts 6 - pts 0) := by
    have h := rigid_diamond_reflection (hne 0 1 (by decide))
      (he 4 6 (by decide)) (he 0 4 (by decide)) (he 0 6 (by decide))
      (he 1 4 (by decide)) (he 1 6 (by decide))
    ext <;> [exact congrArg Prod.fst h; exact congrArg Prod.snd h]
  have h18 := he 1 8 (by decide)
  have hdx : (pts 1).1 - (pts 8).1 = -3 * e1.1 := by
    simp only [hp1, hp8, hp6, hp4, e1, Prod.fst_add, Prod.fst_sub]; ring
  have hdy : (pts 1).2 - (pts 8).2 = -3 * e1.2 := by
    simp only [hp1, hp8, hp6, hp4, e1, Prod.snd_add, Prod.snd_sub]; ring
  simp only [sqDist, hdx, hdy] at h18
  nlinarith

end SmallOrderSpectrum

/-! ## 3. Theorem 2.3: Two-Circle Color-Class Size Obstruction Over `ℝ × ℝ` -/

section TwoCircleObstruction

/-- **Theorem 2.3 (Two-Circle Color-Class Size Obstruction):**
Let `G ⊂ ℝ × ℝ` be a finite 4-colorable **induced** planar unit-distance graph with a dual
`FractionalClique` `dq` of weight `4`, and let `H = G.induce {v | 0 < dq.y v}` be its
positive-weight support. Then in every proper 4-coloring `c : G.Coloring (Fin 4)`, every color
class `C_i = {v ∈ V(H) | c v = i}` satisfies **`3 ≤ C_i.card`** (and hence `12 ≤ |V(H)|`). -/
theorem two_circle_color_class_obstruction {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {pts : V → ℝ × ℝ}
    (hUDG : IsInducedUnitDistanceEmbedding G pts)
    (c : G.Coloring (Fin 4))
    (dq : FractionalClique G) (hdq : dq.totalWeight = 4) :
    ∀ i : Fin 4, 3 ≤ (Finset.univ.filter fun v : V => 0 < dq.y v ∧ c v = i).card := by
  classical
  let supp : Finset V := Finset.univ.filter fun v => 0 < dq.y v
  let C : Fin 4 → Finset V := fun i => Finset.univ.filter fun v => 0 < dq.y v ∧ c v = i
  have hC_indep : ∀ i : Fin 4, IsIndepSet G (C i) := by
    intro i u hu v hv hadj
    exact c.valid hadj ((mem_filter.mp hu).2.2.trans (mem_filter.mp hv).2.2.symm)
  have hC_sum_le : ∀ i : Fin 4, ∑ v ∈ C i, dq.y v ≤ 1 := fun i => dq.indep_le (C i) (hC_indep i)
  have hsum_supp : ∑ v ∈ supp, dq.y v = 4 := by
    rw [← hdq]; unfold FractionalClique.totalWeight
    refine Finset.sum_subset (subset_univ supp) fun v _ hv => ?_
    have hle : dq.y v ≤ 0 := not_lt.mp (fun h => hv (mem_filter.mpr ⟨mem_univ v, h⟩))
    exact le_antisymm hle (dq.nonneg v)
  have hsum_part : ∑ i : Fin 4, ∑ v ∈ C i, dq.y v = 4 := by
    rw [← hsum_supp]
    have hfib : ∑ v ∈ supp, dq.y v =
        ∑ i : Fin 4, ∑ v ∈ supp.filter (fun v => c v = i), dq.y v :=
      (Finset.sum_fiberwise_of_maps_to (s := supp) (t := Finset.univ) (g := c) (fun _ _ => mem_univ _) dq.y).symm
    rw [hfib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr (by ext v; simp [C, supp]) (fun _ _ => rfl)
  -- Every color class `C i` has exact dual weight `1`!
  have hC_weight : ∀ i : Fin 4, ∑ v ∈ C i, dq.y v = 1 := by
    intro i
    have h1 := hC_sum_le 0; have h2 := hC_sum_le 1; have h3 := hC_sum_le 2; have h4 := hC_sum_le 3
    rw [Fin.sum_univ_four] at hsum_part
    have h4cases : ∀ j : Fin 4, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by decide
    rcases h4cases i with rfl | rfl | rfl | rfl <;> linarith
  -- Any subset `S ⊆ supp` that is 3-colorable in `G` satisfies `∑ v ∈ S, dq.y v ≤ 3`,
  -- so `supp` itself cannot be 3-colorable (since `∑ v ∈ supp, dq.y v = 4`)!
  have hnot_3col : ¬ ∃ f : V → Fin 3, ∀ u ∈ supp, ∀ v ∈ supp, G.Adj u v → f u ≠ f v := by
    rintro ⟨f, hf⟩
    have hle : ∀ k : Fin 3, ∑ v ∈ supp.filter (fun v => f v = k), dq.y v ≤ 1 := by
      intro k
      refine dq.indep_le _ fun u hu v hv hadj => ?_
      rw [mem_filter] at hu hv
      exact hf u hu.1 v hv.1 hadj (hu.2.trans hv.2.symm)
    have hfib : ∑ v ∈ supp, dq.y v =
        ∑ k : Fin 3, ∑ v ∈ supp.filter (fun v => f v = k), dq.y v :=
      (Finset.sum_fiberwise_of_maps_to (s := supp) (t := Finset.univ) (g := f) (fun _ _ => mem_univ _) dq.y).symm
    rw [hsum_supp, Fin.sum_univ_three] at hfib
    linarith [hle 0, hle 1, hle 2]
  -- Swap inequality (Step 0): for `i ≠ j` and `X ⊆ C i`, `y(X) ≤ y(N(X) ∩ C j)`.
  have hswap : ∀ (i j : Fin 4), i ≠ j → ∀ X : Finset V, X ⊆ C i →
      ∑ v ∈ X, dq.y v ≤ ∑ v ∈ (C j).filter (fun u => ∃ x ∈ X, G.Adj x u), dq.y v := by
    intro i j _ X hX
    let B := (C j).filter fun u => ¬ ∃ x ∈ X, G.Adj x u
    let A := (C j).filter fun u => ∃ x ∈ X, G.Adj x u
    have hdisj : Disjoint B X := by
      rw [Finset.disjoint_left]
      intro u huB huX
      have hci : c u = i := (mem_filter.mp (hX huX)).2.2
      have hcj : c u = j := (mem_filter.mp (mem_filter.mp huB).1).2.2
      exact ‹i ≠ j› (hci.symm.trans hcj)
    have hind : IsIndepSet G (B ∪ X) := by
      intro u hu v hv hadj
      rcases mem_union.mp hu with huB | huX <;> rcases mem_union.mp hv with hvB | hvX
      · exact hC_indep j (mem_filter.mp huB).1 (mem_filter.mp hvB).1 hadj
      · exact (mem_filter.mp huB).2 ⟨v, hvX, hadj.symm⟩
      · exact (mem_filter.mp hvB).2 ⟨u, huX, hadj⟩
      · exact hC_indep i (hX huX) (hX hvX) hadj
    have hle1 := dq.indep_le (B ∪ X) hind
    rw [Finset.sum_union hdisj] at hle1
    have hsplit : ∑ v ∈ A, dq.y v + ∑ v ∈ B, dq.y v = 1 := by
      rw [Finset.sum_filter_add_sum_filter_not, hC_weight j]
    linarith
  -- Consequence of Step 0: every vertex in `supp \ C i` has a neighbor in `C i`!
  have hdom : ∀ (i : Fin 4) (u : V), u ∈ supp → c u ≠ i → ∃ x ∈ C i, G.Adj x u := by
    intro i u hu hcu
    have hge := hswap i (c u) (Ne.symm hcu) (C i) Subset.rfl
    rw [hC_weight i] at hge
    by_contra hno
    have hnotmem : u ∉ (C (c u)).filter (fun w => ∃ x ∈ C i, G.Adj x w) := by
      simp [hno]
    have huC : u ∈ C (c u) := mem_filter.mpr ⟨mem_univ u, (mem_filter.mp hu).2, rfl⟩
    have hsub : (C (c u)).filter (fun w => ∃ x ∈ C i, G.Adj x w) ⊆ (C (c u)).erase u := by
      intro w hw
      refine mem_erase.mpr ⟨fun heq => hnotmem (heq ▸ hw), (mem_filter.mp hw).1⟩
    have hlt : ∑ w ∈ (C (c u)).filter (fun w => ∃ x ∈ C i, G.Adj x w), dq.y w < ∑ w ∈ C (c u), dq.y w := by
      calc ∑ w ∈ (C (c u)).filter (fun w => ∃ x ∈ C i, G.Adj x w), dq.y w
          ≤ ∑ w ∈ (C (c u)).erase u, dq.y w := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => dq.nonneg _)
        _ < dq.y u + ∑ w ∈ (C (c u)).erase u, dq.y w := by linarith [(mem_filter.mp hu).2]
        _ = ∑ w ∈ C (c u), dq.y w := Finset.add_sum_erase _ _ huC
    rw [hC_weight (c u)] at hlt
    linarith
  -- Now prove `3 ≤ (C i).card` by ruling out `0`, `1`, and `2`!
  intro i
  by_contra hlt3
  change ¬ 3 ≤ (C i).card at hlt3
  have hle2 : (C i).card ≤ 2 := by omega
  -- Case 0: `(C i).card = 0` contradicts `∑_{v ∈ C i} y v = 1`.
  have hne0 : (C i).card ≠ 0 := by
    intro h0
    have he := Finset.card_eq_zero.mp h0
    have hw := hC_weight i
    rw [he, Finset.sum_empty] at hw
    norm_num at hw
  -- Case 1: `(C i).card = 1` (`C i = {v}`): `supp \ {v} ⊆ S(v, 1)` is 2-colorable ⟹ `supp` is 3-colorable!
  by_cases h1 : (C i).card = 1
  · obtain ⟨v, hv_eq⟩ := Finset.card_eq_one.mp h1
    obtain ⟨f2, hf2⟩ := unit_circle_bipartite (pts v)
    refine hnot_3col ⟨fun u => if u = v then 2 else ⟨(f2 (pts u)).val, by omega⟩, ?_⟩
    intro u hu w hw hadj hfeq
    by_cases huv : u = v
    · subst huv
      by_cases hwv : w = u
      · exact G.loopless.irrefl u (hwv ▸ hadj)
      · simp only [↓reduceIte, hwv] at hfeq
        have hval : (2 : ℕ) = (f2 (pts w)).val := congrArg (Fin.val (n := 3)) hfeq
        have := (f2 (pts w)).isLt; omega
    · by_cases hwv : w = v
      · subst hwv
        simp only [↓reduceIte, huv] at hfeq
        have hval : (f2 (pts u)).val = 2 := congrArg (Fin.val (n := 3)) hfeq
        have := (f2 (pts u)).isLt; omega
      · simp only [huv, hwv, ↓reduceIte] at hfeq
        have hcu : c u ≠ i := by
          intro hc
          have : u ∈ C i := mem_filter.mpr ⟨mem_univ u, (mem_filter.mp hu).2, hc⟩
          rw [hv_eq, mem_singleton] at this; exact huv this
        have hcw : c w ≠ i := by
          intro hc
          have : w ∈ C i := mem_filter.mpr ⟨mem_univ w, (mem_filter.mp hw).2, hc⟩
          rw [hv_eq, mem_singleton] at this; exact hwv this
        obtain ⟨xu, hxu, hadju⟩ := hdom i u hu hcu
        obtain ⟨xw, hxw, hadjw⟩ := hdom i w hw hcw
        rw [hv_eq, mem_singleton] at hxu hxw
        rw [hxu] at hadju
        rw [hxw] at hadjw
        have hdu : sqDist (pts u) (pts v) = 1 := (sqDist_comm _ _).trans (hUDG.toUnitDistance.2 hadju)
        have hdw : sqDist (pts w) (pts v) = 1 := (sqDist_comm _ _).trans (hUDG.toUnitDistance.2 hadjw)
        have hduw : sqDist (pts u) (pts w) = 1 := hUDG.toUnitDistance.2 hadj
        have hval : (f2 (pts u)).val = (f2 (pts w)).val := congrArg (Fin.val (n := 3)) hfeq
        exact hf2 (pts u) (pts w) hdu hdw hduw (Fin.ext hval)
  -- Case 2: `(C i).card = 2` (`C i = {v, v'}`).
  have h2 : (C i).card = 2 := by omega
  obtain ⟨v, v', hvv', hv_eq⟩ := Finset.card_eq_two.mp h2
  have hv_mem : v ∈ C i := by rw [hv_eq]; simp
  have hv'_mem : v' ∈ C i := by rw [hv_eq]; simp
  have hv_pos : 0 < dq.y v := (mem_filter.mp hv_mem).2.1
  have hv'_pos : 0 < dq.y v' := (mem_filter.mp hv'_mem).2.1
  have hvv'_sum : dq.y v + dq.y v' = 1 := by
    have := hC_weight i; rw [hv_eq, Finset.sum_pair hvv'] at this; exact this
  -- Partition `supp \ {v, v'}` into `M = N(v) ∩ N(v')`, `A = N(v) \ M`, `A' = N(v') \ M`.
  let R := supp \ C i
  let M := R.filter fun u => G.Adj v u ∧ G.Adj v' u
  let A := R.filter fun u => G.Adj v u ∧ ¬ G.Adj v' u
  let A' := R.filter fun u => ¬ G.Adj v u ∧ G.Adj v' u
  have hR_cov : ∀ u ∈ R, u ∈ M ∨ u ∈ A ∨ u ∈ A' := by
    intro u hu
    have hus := (mem_sdiff.mp hu).1
    have hcu : c u ≠ i := fun hc => (mem_sdiff.mp hu).2 (mem_filter.mpr ⟨mem_univ u, (mem_filter.mp hus).2, hc⟩)
    obtain ⟨x, hx, hadj⟩ := hdom i u hus hcu
    rw [hv_eq, mem_insert, mem_singleton] at hx
    by_cases h1 : G.Adj v u <;> by_cases h2 : G.Adj v' u
    · exact Or.inl (mem_filter.mpr ⟨hu, h1, h2⟩)
    · exact Or.inr (Or.inl (mem_filter.mpr ⟨hu, h1, h2⟩))
    · exact Or.inr (Or.inr (mem_filter.mpr ⟨hu, h1, h2⟩))
    · rcases hx with rfl | rfl <;> [exact absurd hadj h1; exact absurd hadj h2]
  have hsum_R : ∑ u ∈ R, dq.y u = 3 := by
    have hsub : C i ⊆ supp := fun u hu => mem_filter.mpr ⟨mem_univ u, (mem_filter.mp hu).2.1⟩
    have h1 := Finset.sum_sdiff hsub (f := dq.y)
    rw [hC_weight i, hsum_supp] at h1
    linarith
  have hdisj_MA : Disjoint M A := by rw [Finset.disjoint_left]; intro u h1 h2; exact (mem_filter.mp h2).2.2 (mem_filter.mp h1).2.2
  have hdisj_MA' : Disjoint M A' := by rw [Finset.disjoint_left]; intro u h1 h2; exact (mem_filter.mp h2).2.1 (mem_filter.mp h1).2.1
  have hdisj_AA' : Disjoint A A' := by rw [Finset.disjoint_left]; intro u h1 h2; exact (mem_filter.mp h2).2.1 (mem_filter.mp h1).2.1
  have hR_eq_union : R = M ∪ (A ∪ A') := by
    ext u; constructor
    · intro hu; rcases hR_cov u hu with h | h | h <;> simp [h]
    · intro hu; simp only [mem_union] at hu
      rcases hu with h | h | h <;> exact (mem_filter.mp h).1
  have hsum_MAA' : ∑ u ∈ M, dq.y u + ∑ u ∈ A, dq.y u + ∑ u ∈ A', dq.y u = 3 := by
    rw [← hsum_R, hR_eq_union, Finset.sum_union (Finset.disjoint_union_right.mpr ⟨hdisj_MA, hdisj_MA'⟩),
      Finset.sum_union hdisj_AA']
    ring
  -- Bipartiteness of `S(v, 1)` and `S(v', 1)` bounds `y(A) + 2 y(v') ≤ 2`, `y(A') + 2 y(v) ≤ 2`,
  -- `y(A) + y(M) ≤ 2`, and `y(A') + y(M) ≤ 2`, forcing `y(M) = y(A) = y(A') = 1`!
  obtain ⟨fv, hfv⟩ := unit_circle_bipartite (pts v)
  obtain ⟨fv', hfv'⟩ := unit_circle_bipartite (pts v')
  have hA_v' : ∑ u ∈ A, dq.y u + 2 * dq.y v' ≤ 2 := by
    let A0 := A.filter fun u => fv (pts u) = 0
    let A1 := A.filter fun u => fv (pts u) = 1
    have h0 : ∑ u ∈ insert v' A0, dq.y u ≤ 1 := by
      refine dq.indep_le _ fun x hx y hy hadj => ?_
      rcases mem_insert.mp hx with rfl | hx' <;> rcases mem_insert.mp hy with rfl | hy'
      · exact G.loopless.irrefl _ hadj
      · exact (mem_filter.mp (mem_filter.mp hy').1).2.2 hadj
      · exact (mem_filter.mp (mem_filter.mp hx').1).2.2 hadj.symm
      · exact hfv (pts x) (pts y)
          ((sqDist_comm _ _).trans (hUDG.toUnitDistance.2 (mem_filter.mp (mem_filter.mp hx').1).2.1))
          ((sqDist_comm _ _).trans (hUDG.toUnitDistance.2 (mem_filter.mp (mem_filter.mp hy').1).2.1))
          (hUDG.toUnitDistance.2 hadj)
          ((mem_filter.mp hx').2.trans (mem_filter.mp hy').2.symm)
    have h1 : ∑ u ∈ insert v' A1, dq.y u ≤ 1 := by
      refine dq.indep_le _ fun x hx y hy hadj => ?_
      rcases mem_insert.mp hx with rfl | hx' <;> rcases mem_insert.mp hy with rfl | hy'
      · exact G.loopless.irrefl _ hadj
      · exact (mem_filter.mp (mem_filter.mp hy').1).2.2 hadj
      · exact (mem_filter.mp (mem_filter.mp hx').1).2.2 hadj.symm
      · exact hfv (pts x) (pts y)
          ((sqDist_comm _ _).trans (hUDG.toUnitDistance.2 (mem_filter.mp (mem_filter.mp hx').1).2.1))
          ((sqDist_comm _ _).trans (hUDG.toUnitDistance.2 (mem_filter.mp (mem_filter.mp hy').1).2.1))
          (hUDG.toUnitDistance.2 hadj)
          ((mem_filter.mp hx').2.trans (mem_filter.mp hy').2.symm)
    have hv'not0 : v' ∉ A0 := fun h => (mem_sdiff.mp (mem_filter.mp (mem_filter.mp h).1).1).2 hv'_mem
    have hv'not1 : v' ∉ A1 := fun h => (mem_sdiff.mp (mem_filter.mp (mem_filter.mp h).1).1).2 hv'_mem
    rw [Finset.sum_insert hv'not0] at h0
    rw [Finset.sum_insert hv'not1] at h1
    have hA_split : ∑ u ∈ A0, dq.y u + ∑ u ∈ A1, dq.y u = ∑ u ∈ A, dq.y u := by
      have heq : A1 = A.filter (fun u => ¬ fv (pts u) = 0) := by
        ext u; simp only [A1, mem_filter]; constructor
        · rintro ⟨hu, h⟩; exact ⟨hu, by rw [h]; decide⟩
        · rintro ⟨hu, h⟩; refine ⟨hu, ?_⟩; have hlt := (fv (pts u)).isLt
          exact Fin.ext (by have : (fv (pts u)).val ≠ 0 := fun hz => h (Fin.ext hz); omega)
      rw [heq, Finset.sum_filter_add_sum_filter_not]
    linarith
  have hA'_v : ∑ u ∈ A', dq.y u + 2 * dq.y v ≤ 2 := by
    let A0 := A'.filter fun u => fv' (pts u) = 0
    let A1 := A'.filter fun u => fv' (pts u) = 1
    have h0 : ∑ u ∈ insert v A0, dq.y u ≤ 1 := by
      refine dq.indep_le _ fun x hx y hy hadj => ?_
      rcases mem_insert.mp hx with rfl | hx' <;> rcases mem_insert.mp hy with rfl | hy'
      · exact G.loopless.irrefl _ hadj
      · exact (mem_filter.mp (mem_filter.mp hy').1).2.1 hadj
      · exact (mem_filter.mp (mem_filter.mp hx').1).2.1 hadj.symm
      · exact hfv' (pts x) (pts y)
          ((sqDist_comm _ _).trans (hUDG.toUnitDistance.2 (mem_filter.mp (mem_filter.mp hx').1).2.2))
          ((sqDist_comm _ _).trans (hUDG.toUnitDistance.2 (mem_filter.mp (mem_filter.mp hy').1).2.2))
          (hUDG.toUnitDistance.2 hadj)
          ((mem_filter.mp hx').2.trans (mem_filter.mp hy').2.symm)
    have h1 : ∑ u ∈ insert v A1, dq.y u ≤ 1 := by
      refine dq.indep_le _ fun x hx y hy hadj => ?_
      rcases mem_insert.mp hx with rfl | hx' <;> rcases mem_insert.mp hy with rfl | hy'
      · exact G.loopless.irrefl _ hadj
      · exact (mem_filter.mp (mem_filter.mp hy').1).2.1 hadj
      · exact (mem_filter.mp (mem_filter.mp hx').1).2.1 hadj.symm
      · exact hfv' (pts x) (pts y)
          ((sqDist_comm _ _).trans (hUDG.toUnitDistance.2 (mem_filter.mp (mem_filter.mp hx').1).2.2))
          ((sqDist_comm _ _).trans (hUDG.toUnitDistance.2 (mem_filter.mp (mem_filter.mp hy').1).2.2))
          (hUDG.toUnitDistance.2 hadj)
          ((mem_filter.mp hx').2.trans (mem_filter.mp hy').2.symm)
    have hvnot0 : v ∉ A0 := fun h => (mem_sdiff.mp (mem_filter.mp (mem_filter.mp h).1).1).2 hv_mem
    have hvnot1 : v ∉ A1 := fun h => (mem_sdiff.mp (mem_filter.mp (mem_filter.mp h).1).1).2 hv_mem
    rw [Finset.sum_insert hvnot0] at h0
    rw [Finset.sum_insert hvnot1] at h1
    have hA'_split : ∑ u ∈ A0, dq.y u + ∑ u ∈ A1, dq.y u = ∑ u ∈ A', dq.y u := by
      have heq : A1 = A'.filter (fun u => ¬ fv' (pts u) = 0) := by
        ext u; simp only [A1, mem_filter]; constructor
        · rintro ⟨hu, h⟩; exact ⟨hu, by rw [h]; decide⟩
        · rintro ⟨hu, h⟩; refine ⟨hu, ?_⟩; have hlt := (fv' (pts u)).isLt
          exact Fin.ext (by have : (fv' (pts u)).val ≠ 0 := fun hz => h (Fin.ext hz); omega)
      rw [heq, Finset.sum_filter_add_sum_filter_not]
    linarith
  have hAM_le : ∑ u ∈ M, dq.y u + ∑ u ∈ A, dq.y u ≤ 2 := by
    let AM := M ∪ A
    have h0 : ∑ u ∈ AM.filter (fun u => fv (pts u) = 0), dq.y u ≤ 1 := by
      refine dq.indep_le _ fun x hx y hy hadj => ?_
      have hx' := mem_filter.mp hx; have hy' := mem_filter.mp hy
      have hxv : G.Adj v x := by rcases mem_union.mp hx'.1 with h | h <;> exact (mem_filter.mp h).2.1
      have hyv : G.Adj v y := by rcases mem_union.mp hy'.1 with h | h <;> exact (mem_filter.mp h).2.1
      exact hfv (pts x) (pts y) ((sqDist_comm _ _).trans (hUDG.toUnitDistance.2 hxv))
        ((sqDist_comm _ _).trans (hUDG.toUnitDistance.2 hyv)) (hUDG.toUnitDistance.2 hadj)
        (hx'.2.trans hy'.2.symm)
    have h1 : ∑ u ∈ AM.filter (fun u => ¬ fv (pts u) = 0), dq.y u ≤ 1 := by
      refine dq.indep_le _ fun x hx y hy hadj => ?_
      have hx' := mem_filter.mp hx; have hy' := mem_filter.mp hy
      have hxv : G.Adj v x := by rcases mem_union.mp hx'.1 with h | h <;> exact (mem_filter.mp h).2.1
      have hyv : G.Adj v y := by rcases mem_union.mp hy'.1 with h | h <;> exact (mem_filter.mp h).2.1
      have hxeq : fv (pts x) = 1 := Fin.ext (by have := (fv (pts x)).isLt; have : (fv (pts x)).val ≠ 0 := fun hz => hx'.2 (Fin.ext hz); omega)
      have hyeq : fv (pts y) = 1 := Fin.ext (by have := (fv (pts y)).isLt; have : (fv (pts y)).val ≠ 0 := fun hz => hy'.2 (Fin.ext hz); omega)
      exact hfv (pts x) (pts y) ((sqDist_comm _ _).trans (hUDG.toUnitDistance.2 hxv))
        ((sqDist_comm _ _).trans (hUDG.toUnitDistance.2 hyv)) (hUDG.toUnitDistance.2 hadj)
        (hxeq.trans hyeq.symm)
    have htot := Finset.sum_filter_add_sum_filter_not AM (fun u => fv (pts u) = 0) dq.y
    rw [Finset.sum_union hdisj_MA] at htot
    linarith
  have hA'M_le : ∑ u ∈ M, dq.y u + ∑ u ∈ A', dq.y u ≤ 2 := by
    let AM := M ∪ A'
    have h0 : ∑ u ∈ AM.filter (fun u => fv' (pts u) = 0), dq.y u ≤ 1 := by
      refine dq.indep_le _ fun x hx y hy hadj => ?_
      have hx' := mem_filter.mp hx; have hy' := mem_filter.mp hy
      have hxv : G.Adj v' x := by rcases mem_union.mp hx'.1 with h | h <;> exact (mem_filter.mp h).2.2
      have hyv : G.Adj v' y := by rcases mem_union.mp hy'.1 with h | h <;> exact (mem_filter.mp h).2.2
      exact hfv' (pts x) (pts y) ((sqDist_comm _ _).trans (hUDG.toUnitDistance.2 hxv))
        ((sqDist_comm _ _).trans (hUDG.toUnitDistance.2 hyv)) (hUDG.toUnitDistance.2 hadj)
        (hx'.2.trans hy'.2.symm)
    have h1 : ∑ u ∈ AM.filter (fun u => ¬ fv' (pts u) = 0), dq.y u ≤ 1 := by
      refine dq.indep_le _ fun x hx y hy hadj => ?_
      have hx' := mem_filter.mp hx; have hy' := mem_filter.mp hy
      have hxv : G.Adj v' x := by rcases mem_union.mp hx'.1 with h | h <;> exact (mem_filter.mp h).2.2
      have hyv : G.Adj v' y := by rcases mem_union.mp hy'.1 with h | h <;> exact (mem_filter.mp h).2.2
      have hxeq : fv' (pts x) = 1 := Fin.ext (by have := (fv' (pts x)).isLt; have : (fv' (pts x)).val ≠ 0 := fun hz => hx'.2 (Fin.ext hz); omega)
      have hyeq : fv' (pts y) = 1 := Fin.ext (by have := (fv' (pts y)).isLt; have : (fv' (pts y)).val ≠ 0 := fun hz => hy'.2 (Fin.ext hz); omega)
      exact hfv' (pts x) (pts y) ((sqDist_comm _ _).trans (hUDG.toUnitDistance.2 hxv))
        ((sqDist_comm _ _).trans (hUDG.toUnitDistance.2 hyv)) (hUDG.toUnitDistance.2 hadj)
        (hxeq.trans hyeq.symm)
    have htot := Finset.sum_filter_add_sum_filter_not AM (fun u => fv' (pts u) = 0) dq.y
    rw [Finset.sum_union hdisj_MA'] at htot
    linarith
  have hM_eq : ∑ u ∈ M, dq.y u = 1 := by linarith
  have hA_eq : ∑ u ∈ A, dq.y u = 1 := by linarith
  have hA'_eq : ∑ u ∈ A', dq.y u = 1 := by linarith
  have hvy_eq : dq.y v = 1 / 2 := by linarith
  have hv'y_eq : dq.y v' = 1 / 2 := by linarith
  -- Since `|M| ≤ 2` (by `udg_k23_free`), `y(M) = 1` rules out `|M| = 0`; and `|M| = 1` creates a
  -- singleton color class `C (c z) = {z}`! Hence `|M| = 2`, `M = {z₁, z₂}`.
  have hM_le2 : M.card ≤ 2 := by
    by_contra hgt
    obtain ⟨s, hs, hsc⟩ := Finset.exists_subset_card_eq (show 3 ≤ M.card by omega)
    obtain ⟨r₁, r₂, r₃, h12, h13, h23, rfl⟩ := Finset.card_eq_three.mp hsc
    have hr1 := (mem_filter.mp (hs (show r₁ ∈ ({r₁, r₂, r₃} : Finset V) by simp))).2
    have hr2 := (mem_filter.mp (hs (show r₂ ∈ ({r₁, r₂, r₃} : Finset V) by simp))).2
    have hr3 := (mem_filter.mp (hs (show r₃ ∈ ({r₁, r₂, r₃} : Finset V) by simp))).2
    exact udg_k23_free hUDG.toUnitDistance v v' r₁ r₂ r₃ hvv' h12 h13 h23
      ⟨hr1.1, hr2.1, hr3.1, hr1.2, hr2.2, hr3.2⟩
  have hM_ne0 : M.card ≠ 0 := by
    intro h0; rw [Finset.card_eq_zero.mp h0, Finset.sum_empty] at hM_eq; norm_num at hM_eq
  have hM_ne1 : M.card ≠ 1 := by
    intro h1
    obtain ⟨z, hz_eq⟩ := Finset.card_eq_one.mp h1
    have hzM : z ∈ M := by rw [hz_eq]; simp
    have hzy : dq.y z = 1 := by rw [hz_eq, Finset.sum_singleton] at hM_eq; exact hM_eq
    have hzC : z ∈ C (c z) := mem_filter.mpr ⟨mem_univ z, (mem_filter.mp (mem_sdiff.mp (mem_filter.mp hzM).1).1).2, rfl⟩
    -- Every other vertex in `C (c z)` would have `y > 0`, making `y(C (c z)) > 1`!
    have hCz_sing : C (c z) = {z} := by
      ext u; constructor
      · intro hu
        by_contra huz
        have hzu : z ≠ u := fun h => huz (mem_singleton.mpr h.symm)
        have hlt : 1 < ∑ w ∈ C (c z), dq.y w := by
          have hsub : ({z, u} : Finset V) ⊆ C (c z) := by
            intro w hw; simp only [mem_insert, mem_singleton] at hw
            rcases hw with rfl | rfl <;> assumption
          calc (1 : ℚ) < dq.y z + dq.y u := by linarith [(mem_filter.mp hu).2.1]
            _ = ∑ w ∈ ({z, u} : Finset V), dq.y w := (Finset.sum_pair hzu).symm
            _ ≤ ∑ w ∈ C (c z), dq.y w := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => dq.nonneg _)
        rw [hC_weight (c z)] at hlt; linarith
      · intro hu; rw [mem_singleton.mp hu]; exact hzC
    -- Now `C (c z) = {z}` is a singleton color class, giving a 3-coloring of `supp` as in Case 1!
    obtain ⟨fz, hfz⟩ := unit_circle_bipartite (pts z)
    refine hnot_3col ⟨fun u => if u = z then 2 else ⟨(fz (pts u)).val, by omega⟩, ?_⟩
    intro u hu w hw hadj hfeq
    by_cases huz : u = z
    · subst huz
      by_cases hwz : w = u
      · exact G.loopless.irrefl u (hwz ▸ hadj)
      · simp only [↓reduceIte, hwz] at hfeq
        have hval : (2 : ℕ) = (fz (pts w)).val := congrArg (Fin.val (n := 3)) hfeq
        have := (fz (pts w)).isLt; omega
    · by_cases hwz : w = z
      · subst hwz
        simp only [↓reduceIte, huz] at hfeq
        have hval : (fz (pts u)).val = 2 := congrArg (Fin.val (n := 3)) hfeq
        have := (fz (pts u)).isLt; omega
      · simp only [huz, hwz, ↓reduceIte] at hfeq
        have hcu : c u ≠ c z := fun hc => huz (mem_singleton.mp (hCz_sing ▸ mem_filter.mpr ⟨mem_univ u, (mem_filter.mp hu).2, hc⟩))
        have hcw : c w ≠ c z := fun hc => hwz (mem_singleton.mp (hCz_sing ▸ mem_filter.mpr ⟨mem_univ w, (mem_filter.mp hw).2, hc⟩))
        obtain ⟨xu, hxu, hadju⟩ := hdom (c z) u hu hcu
        obtain ⟨xw, hxw, hadjw⟩ := hdom (c z) w hw hcw
        rw [hCz_sing, mem_singleton] at hxu hxw
        rw [hxu] at hadju
        rw [hxw] at hadjw
        have hval : (fz (pts u)).val = (fz (pts w)).val := congrArg (Fin.val (n := 3)) hfeq
        exact hfz (pts u) (pts w)
          ((sqDist_comm _ _).trans (hUDG.toUnitDistance.2 hadju))
          ((sqDist_comm _ _).trans (hUDG.toUnitDistance.2 hadjw))
          (hUDG.toUnitDistance.2 hadj) (Fin.ext hval)
  have hM2 : M.card = 2 := by omega
  obtain ⟨z₁, z₂, hz12, hMeq⟩ := Finset.card_eq_two.mp hM2
  have hz1M : z₁ ∈ M := by rw [hMeq]; simp
  have hz2M : z₂ ∈ M := by rw [hMeq]; simp
  have hz1v : G.Adj v z₁ := (mem_filter.mp hz1M).2.1
  have hz2v : G.Adj v z₂ := (mem_filter.mp hz2M).2.1
  have hz1v' : G.Adj v' z₁ := (mem_filter.mp hz1M).2.2
  have hz2v' : G.Adj v' z₂ := (mem_filter.mp hz2M).2.2
  have hdz1v : sqDist (pts z₁) (pts v) = 1 := (sqDist_comm _ _).trans (hUDG.toUnitDistance.2 hz1v)
  have hdz2v : sqDist (pts z₂) (pts v) = 1 := (sqDist_comm _ _).trans (hUDG.toUnitDistance.2 hz2v)
  have hdz1v' : sqDist (pts z₁) (pts v') = 1 := (sqDist_comm _ _).trans (hUDG.toUnitDistance.2 hz1v')
  have hdz2v' : sqDist (pts z₂) (pts v') = 1 := (sqDist_comm _ _).trans (hUDG.toUnitDistance.2 hz2v')
  -- Step 2b: Prove `sqDist (pts z₁) (pts z₂) = 1` (so `G.Adj z₁ z₂` by inducedness!).
  have hnot_anti : pts z₂ - pts v ≠ -(pts z₁ - pts v) := by
    intro hanti
    -- If `pts z₁, pts z₂` are antipodal on `S(pts v, 1)`, then `pts v' = pts v`, contradicting `v ≠ v'`!
    have hsum : (pts z₁).1 + (pts z₂).1 = 2 * (pts v).1 ∧ (pts z₁).2 + (pts z₂).2 = 2 * (pts v).2 := by
      have hx := congrArg Prod.fst hanti; have hy := congrArg Prod.snd hanti
      simp only [Prod.fst_sub, Prod.snd_sub, Prod.fst_neg, Prod.snd_neg] at hx hy
      exact ⟨by linarith, by linarith⟩
    have hv'eq : sqDist (pts v') (pts v) = 0 := by
      have hx2 : (pts z₂).1 = 2 * (pts v).1 - (pts z₁).1 := by linarith [hsum.1]
      have hy2 : (pts z₂).2 = 2 * (pts v).2 - (pts z₁).2 := by linarith [hsum.2]
      have hid : 2 * sqDist (pts v') (pts v) + 2 * sqDist (pts z₁) (pts v) =
          sqDist (pts z₁) (pts v') + sqDist (pts z₂) (pts v') := by
        simp only [sqDist, hx2, hy2]; ring
      rw [hdz1v, hdz1v', hdz2v'] at hid; linarith
    have hv'v : pts v' = pts v := by
      simp only [sqDist] at hv'eq
      exact Prod.ext (by nlinarith) (by nlinarith)
    exact hvv' (hUDG.1 hv'v).symm
  have hdz12 : sqDist (pts z₁) (pts z₂) = 1 := by
    by_contra hnot1
    obtain ⟨f, hf_prop, hf_eq⟩ :=
      unit_circle_same_color_unless_adj_or_antipodal (pts v) (pts z₁) (pts z₂) hdz1v hdz2v hnot1 hnot_anti
    -- Since `f (pts z₁) = f (pts z₂)`, the color class `B` of `M ∪ A` containing `{z₁, z₂}`
    -- has `y(B) ≥ y(M) = 1` and `y(B) ≤ 1`, forcing `B ∩ A = ∅`, so `A` is independent and
    -- `A ∪ {v'}` is independent with weight `1 + 1/2 = 3/2 > 1`!
    let k0 := f (pts z₁)
    let B := (M ∪ A).filter fun u => f (pts u) = k0
    have hB_indep : IsIndepSet G B := by
      intro x hx y hy hadj
      have hx' := mem_filter.mp hx; have hy' := mem_filter.mp hy
      have hxv : G.Adj v x := by rcases mem_union.mp hx'.1 with h | h <;> exact (mem_filter.mp h).2.1
      have hyv : G.Adj v y := by rcases mem_union.mp hy'.1 with h | h <;> exact (mem_filter.mp h).2.1
      exact hf_prop (pts x) (pts y) ((sqDist_comm _ _).trans (hUDG.toUnitDistance.2 hxv))
        ((sqDist_comm _ _).trans (hUDG.toUnitDistance.2 hyv)) (hUDG.toUnitDistance.2 hadj)
        (hx'.2.trans hy'.2.symm)
    have hMB : M ⊆ B := by
      intro u hu
      rw [hMeq, mem_insert, mem_singleton] at hu
      rcases hu with rfl | rfl
      · exact mem_filter.mpr ⟨mem_union_left _ hz1M, rfl⟩
      · exact mem_filter.mpr ⟨mem_union_left _ hz2M, hf_eq.symm⟩
    have hA_not_k0 : ∀ u ∈ A, f (pts u) ≠ k0 := by
      intro u huA hfu
      have huB : u ∈ B := mem_filter.mpr ⟨mem_union_right _ huA, hfu⟩
      have hunotM : u ∉ M := Finset.disjoint_right.mp hdisj_MA huA
      have hsub : insert u M ⊆ B := Finset.insert_subset_iff.mpr ⟨huB, hMB⟩
      have hgt1 : 1 < ∑ w ∈ B, dq.y w := by
        calc (1 : ℚ) = ∑ w ∈ M, dq.y w := hM_eq.symm
          _ < dq.y u + ∑ w ∈ M, dq.y w := by
              linarith [(mem_filter.mp (mem_sdiff.mp (mem_filter.mp huA).1).1).2]
          _ = ∑ w ∈ insert u M, dq.y w := (Finset.sum_insert hunotM).symm
          _ ≤ ∑ w ∈ B, dq.y w := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => dq.nonneg _)
      linarith [dq.indep_le B hB_indep]
    -- Every vertex of `A` has the unique color `≠ k0`, so `A ∪ {v'}` is independent!
    have hAv'_indep : IsIndepSet G (insert v' A) := by
      intro x hx y hy hadj
      rcases mem_insert.mp hx with rfl | hxA <;> rcases mem_insert.mp hy with rfl | hyA
      · exact G.loopless.irrefl _ hadj
      · exact (mem_filter.mp hyA).2.2 hadj
      · exact (mem_filter.mp hxA).2.2 hadj.symm
      · have hfx := hA_not_k0 x hxA; have hfy := hA_not_k0 y hyA
        have heq : f (pts x) = f (pts y) := by
          apply Fin.ext
          have hxlt := (f (pts x)).isLt; have hylt := (f (pts y)).isLt; have hklt := k0.isLt
          have h1 : (f (pts x)).val ≠ k0.val := fun h => hfx (Fin.ext h)
          have h2 : (f (pts y)).val ≠ k0.val := fun h => hfy (Fin.ext h)
          omega
        exact hf_prop (pts x) (pts y)
          ((sqDist_comm _ _).trans (hUDG.toUnitDistance.2 (mem_filter.mp hxA).2.1))
          ((sqDist_comm _ _).trans (hUDG.toUnitDistance.2 (mem_filter.mp hyA).2.1))
          (hUDG.toUnitDistance.2 hadj) heq
    have hv'notA : v' ∉ A := fun h => (mem_sdiff.mp (mem_filter.mp h).1).2 hv'_mem
    have hle1 := dq.indep_le (insert v' A) hAv'_indep
    rw [Finset.sum_insert hv'notA, hA_eq, hv'y_eq] at hle1
    linarith
  -- By inducedness of `G`, `G.Adj z₁ z₂`!
  have hz12_adj : G.Adj z₁ z₂ := (hUDG.2 hz12).mpr hdz12
  -- So `c z₁ ≠ c z₂`, and neither equals `i`, leaving a 4th color `k` avoiding `{i, c z₁, c z₂}`!
  have hcz1_ne_i : c z₁ ≠ i := fun h => c.valid hz1v ((mem_filter.mp hv_mem).2.2.trans h.symm)
  have hcz2_ne_i : c z₂ ≠ i := fun h => c.valid hz2v ((mem_filter.mp hv_mem).2.2.trans h.symm)
  have hcz1_ne_z2 : c z₁ ≠ c z₂ := c.valid hz12_adj
  have hex_k4 : ∃ k : Fin 4, k ≠ i ∧ k ≠ c z₁ ∧ k ≠ c z₂ := by
    have h4 : ∀ a b d : Fin 4, a ≠ b → a ≠ d → b ≠ d → ∃ k : Fin 4, k ≠ a ∧ k ≠ b ∧ k ≠ d := by
      decide
    exact h4 i (c z₁) (c z₂) hcz1_ne_i.symm hcz2_ne_i.symm hcz1_ne_z2
  obtain ⟨k, hki, hkz1, hkz2⟩ := hex_k4
  -- Every vertex of `C k` lies in `N(z₁) ∪ N(z₂)` (by Step 0 applied to `{z₁}` and `{z₂}` and `K_{2,3}`-free!).
  have hCk_sub : ∀ u ∈ C k, G.Adj z₁ u ∨ G.Adj z₂ u := by
    let N1 := (C k).filter fun u => G.Adj z₁ u
    let N2 := (C k).filter fun u => G.Adj z₂ u
    have hdisj12 : Disjoint N1 N2 := by
      rw [Finset.disjoint_left]
      intro u hu1 hu2
      have h1 : G.Adj z₁ u := (mem_filter.mp hu1).2
      have h2 : G.Adj z₂ u := (mem_filter.mp hu2).2
      have huC : u ∈ C k := (mem_filter.mp hu1).1
      have huv : u ≠ v := fun h => hki ((mem_filter.mp huC).2.2.symm.trans (h ▸ (mem_filter.mp hv_mem).2.2))
      have huv' : u ≠ v' := fun h => hki ((mem_filter.mp huC).2.2.symm.trans (h ▸ (mem_filter.mp hv'_mem).2.2))
      exact udg_k23_free hUDG.toUnitDistance z₁ z₂ v v' u hz12 hvv' huv.symm huv'.symm
        ⟨hz1v.symm, hz1v'.symm, h1, hz2v.symm, hz2v'.symm, h2⟩
    have h1ge : dq.y z₁ ≤ ∑ u ∈ N1, dq.y u := by
      have h := hswap (c z₁) k (Ne.symm hkz1) {z₁} (by
        intro w hw; rw [mem_singleton.mp hw]
        exact mem_filter.mpr ⟨mem_univ z₁, (mem_filter.mp (mem_sdiff.mp (mem_filter.mp hz1M).1).1).2, rfl⟩)
      simpa [N1] using h
    have h2ge : dq.y z₂ ≤ ∑ u ∈ N2, dq.y u := by
      have h := hswap (c z₂) k (Ne.symm hkz2) {z₂} (by
        intro w hw; rw [mem_singleton.mp hw]
        exact mem_filter.mpr ⟨mem_univ z₂, (mem_filter.mp (mem_sdiff.mp (mem_filter.mp hz2M).1).1).2, rfl⟩)
      simpa [N2] using h
    have hMsum : dq.y z₁ + dq.y z₂ = 1 := by rw [hMeq, Finset.sum_pair hz12] at hM_eq; exact hM_eq
    have hunion_ge : 1 ≤ ∑ u ∈ N1 ∪ N2, dq.y u := by
      rw [Finset.sum_union hdisj12]; linarith
    intro u huCk
    by_contra hno
    push Not at hno
    have hunot : u ∉ N1 ∪ N2 := by simp [N1, N2, hno.1, hno.2]
    have hsub : insert u (N1 ∪ N2) ⊆ C k := by
      intro w hw
      rcases mem_insert.mp hw with rfl | hw'
      · exact huCk
      · rcases mem_union.mp hw' with h | h <;> exact (mem_filter.mp h).1
    have hgt1 : 1 < ∑ w ∈ C k, dq.y w := by
      calc (1 : ℚ) ≤ ∑ w ∈ N1 ∪ N2, dq.y w := hunion_ge
        _ < dq.y u + ∑ w ∈ N1 ∪ N2, dq.y w := by linarith [(mem_filter.mp huCk).2.1]
        _ = ∑ w ∈ insert u (N1 ∪ N2), dq.y w := (Finset.sum_insert hunot).symm
        _ ≤ ∑ w ∈ C k, dq.y w := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => dq.nonneg _)
    rw [hC_weight k] at hgt1; linarith
  -- Now place EVERY vertex of `supp` into the equilateral lattice `T = {pts v + a•e₁ + b•e₂}`!
  let o := pts v
  let e₁ := pts z₁ - pts v
  let e₂ := pts z₂ - pts v
  have he1 : e₁.1 ^ 2 + e₁.2 ^ 2 = 1 := by simpa [sqDist, e₁] using hdz1v
  have he2 : e₂.1 ^ 2 + e₂.2 ^ 2 = 1 := by simpa [sqDist, e₂] using hdz2v
  have he12 : (e₁.1 - e₂.1) ^ 2 + (e₁.2 - e₂.2) ^ 2 = 1 := by
    have hx : e₁.1 - e₂.1 = (pts z₁).1 - (pts z₂).1 := by simp [e₁, e₂]
    have hy : e₁.2 - e₂.2 = (pts z₁).2 - (pts z₂).2 := by simp [e₁, e₂]
    simpa [sqDist, hx, hy] using hdz12
  have hdot : e₁.1 * e₂.1 + e₁.2 * e₂.2 = 1 / 2 := by nlinarith
  let lat : ℤ → ℤ → ℝ × ℝ := fun a b => (o.1 + a * e₁.1 + b * e₂.1, o.2 + a * e₁.2 + b * e₂.2)
  have hv_lat : pts v = lat 0 0 := by ext <;> simp [lat, o]
  have hz1_lat : pts z₁ = lat 1 0 := by ext <;> simp [lat, o, e₁]
  have hz2_lat : pts z₂ = lat 0 1 := by ext <;> simp [lat, o, e₂]
  have hv'_lat : pts v' = lat 1 1 := by
    have h := rigid_diamond_reflection (fun heq => hvv' (hUDG.1 heq))
      hdz12 ((sqDist_comm (pts v) (pts z₁)).trans hdz1v) ((sqDist_comm (pts v) (pts z₂)).trans hdz2v)
      ((sqDist_comm (pts v') (pts z₁)).trans hdz1v') ((sqDist_comm (pts v') (pts z₂)).trans hdz2v')
    ext <;> [have hx := congrArg Prod.fst h; have hy := congrArg Prod.snd h] <;>
      simp only [lat, o, e₁, e₂, Int.cast_one, one_mul, Prod.fst_sub, Prod.snd_sub] at * <;> linarith
  -- Every vertex `u ∈ C k` lies in `{lat 1 (-1), lat (-1) 1, lat 2 0, lat 0 2}`!
  have hCk_lat : ∀ u ∈ C k,
      pts u = lat 1 (-1) ∨ pts u = lat (-1) 1 ∨ pts u = lat 2 0 ∨ pts u = lat 0 2 := by
    intro u huCk
    have huR : u ∈ R := mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ u, (mem_filter.mp huCk).2.1⟩,
      fun h => hki ((mem_filter.mp huCk).2.2.symm.trans (mem_filter.mp h).2.2)⟩
    have hunotM : u ∉ M := by
      intro hM; rw [hMeq, mem_insert, mem_singleton] at hM
      rcases hM with rfl | rfl
      · exact hkz1 (mem_filter.mp huCk).2.2.symm
      · exact hkz2 (mem_filter.mp huCk).2.2.symm
    have huv_or : G.Adj v u ∨ G.Adj v' u := by
      rcases hR_cov u huR with h | h | h
      · exact absurd h hunotM
      · exact Or.inl (mem_filter.mp h).2.1
      · exact Or.inr (mem_filter.mp h).2.2
    have huz1_ne : pts z₁ ≠ pts u := fun h => hkz1 ((mem_filter.mp huCk).2.2.symm.trans (congrArg (fun x => c x) (hUDG.1 h).symm))
    have huz2_ne : pts z₂ ≠ pts u := fun h => hkz2 ((mem_filter.mp huCk).2.2.symm.trans (congrArg (fun x => c x) (hUDG.1 h).symm))
    rcases huv_or with hvu | hv'u <;> rcases hCk_sub u huCk with hz1u | hz2u
    · left
      have h := rigid_diamond_reflection huz2_ne
        (hUDG.toUnitDistance.2 hz1v) hdz2v ((sqDist_comm (pts z₂) (pts z₁)).trans hdz12)
        ((sqDist_comm (pts u) (pts v)).trans (hUDG.toUnitDistance.2 hvu))
        ((sqDist_comm (pts u) (pts z₁)).trans (hUDG.toUnitDistance.2 hz1u))
      ext <;> [have hx := congrArg Prod.fst h; have hy := congrArg Prod.snd h] <;>
        simp only [lat, o, e₁, e₂, Int.cast_one, Int.cast_neg, one_mul, neg_mul, Prod.fst_sub, Prod.snd_sub] at * <;> linarith
    · right; left
      have h := rigid_diamond_reflection huz1_ne
        (hUDG.toUnitDistance.2 hz2v) hdz1v hdz12
        ((sqDist_comm (pts u) (pts v)).trans (hUDG.toUnitDistance.2 hvu))
        ((sqDist_comm (pts u) (pts z₂)).trans (hUDG.toUnitDistance.2 hz2u))
      ext <;> [have hx := congrArg Prod.fst h; have hy := congrArg Prod.snd h] <;>
        simp only [lat, o, e₁, e₂, Int.cast_one, Int.cast_neg, one_mul, neg_mul, Prod.fst_sub, Prod.snd_sub] at * <;> linarith
    · right; right; left
      have h := rigid_diamond_reflection huz2_ne
        (hUDG.toUnitDistance.2 hz1v') hdz2v' ((sqDist_comm (pts z₂) (pts z₁)).trans hdz12)
        ((sqDist_comm (pts u) (pts v')).trans (hUDG.toUnitDistance.2 hv'u))
        ((sqDist_comm (pts u) (pts z₁)).trans (hUDG.toUnitDistance.2 hz1u))
      ext <;> [have hx := congrArg Prod.fst h; have hy := congrArg Prod.snd h] <;>
        simp only [hv'_lat, lat, o, e₁, e₂, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
          one_mul, zero_mul, add_zero, Prod.fst_sub, Prod.snd_sub] at * <;> linarith
    · right; right; right
      have h := rigid_diamond_reflection huz1_ne
        (hUDG.toUnitDistance.2 hz2v') hdz1v' hdz12
        ((sqDist_comm (pts u) (pts v')).trans (hUDG.toUnitDistance.2 hv'u))
        ((sqDist_comm (pts u) (pts z₂)).trans (hUDG.toUnitDistance.2 hz2u))
      ext <;> [have hx := congrArg Prod.fst h; have hy := congrArg Prod.snd h] <;>
        simp only [hv'_lat, lat, o, e₁, e₂, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
          one_mul, zero_mul, add_zero, Prod.fst_sub, Prod.snd_sub] at * <;> linarith
  -- Every vertex `w ∈ supp` lies in the lattice `lat a b` (`a, b ∈ ℤ`)!
  have hsupp_lat : ∀ w ∈ supp, ∃ a b : ℤ, pts w = lat a b := by
    intro w hw
    by_cases hwCi : w ∈ C i
    · rw [hv_eq, mem_insert, mem_singleton] at hwCi
      rcases hwCi with rfl | rfl
      · exact ⟨0, 0, hv_lat⟩
      · exact ⟨1, 1, hv'_lat⟩
    by_cases hwM : w ∈ M
    · rw [hMeq, mem_insert, mem_singleton] at hwM
      rcases hwM with rfl | rfl
      · exact ⟨1, 0, hz1_lat⟩
      · exact ⟨0, 1, hz2_lat⟩
    by_cases hwCk : w ∈ C k
    · rcases hCk_lat w hwCk with h | h | h | h
      · exact ⟨1, -1, h⟩
      · exact ⟨-1, 1, h⟩
      · exact ⟨2, 0, h⟩
      · exact ⟨0, 2, h⟩
    -- Otherwise `w ∈ A ∪ A'` and `c w ≠ k`, so by `hdom`, `w` has a neighbor `u ∈ C k`!
    have hcw_ne_k : c w ≠ k := fun hc => hwCk (mem_filter.mpr ⟨mem_univ w, (mem_filter.mp hw).2, hc⟩)
    obtain ⟨u, huCk, hadjuw⟩ := hdom k w hw hcw_ne_k
    have hwR : w ∈ R := mem_sdiff.mpr ⟨hw, hwCi⟩
    have hw_or : G.Adj v w ∨ G.Adj v' w := by
      rcases hR_cov w hwR with h | h | h
      · exact absurd h hwM
      · exact Or.inl (mem_filter.mp h).2.1
      · exact Or.inr (mem_filter.mp h).2.2
    have hwz1 : pts z₁ ≠ pts w := fun h => hwM ((hUDG.1 h) ▸ hz1M)
    have hwz2 : pts z₂ ≠ pts w := fun h => hwM ((hUDG.1 h) ▸ hz2M)
    have hsq_lat : ∀ a₁ b₁ a₂ b₂ : ℤ,
        sqDist (lat a₁ b₁) (lat a₂ b₂) =
        ((a₁ - a₂ : ℤ) : ℝ) ^ 2 + ((a₁ - a₂ : ℤ) : ℝ) * ((b₁ - b₂ : ℤ) : ℝ) + ((b₁ - b₂ : ℤ) : ℝ) ^ 2 := by
      intro a₁ b₁ a₂ b₂
      simp only [sqDist, lat, Int.cast_sub]
      calc (o.1 + a₁ * e₁.1 + b₁ * e₂.1 - (o.1 + a₂ * e₁.1 + b₂ * e₂.1)) ^ 2 +
            (o.2 + a₁ * e₁.2 + b₁ * e₂.2 - (o.2 + a₂ * e₁.2 + b₂ * e₂.2)) ^ 2
          = ((a₁ : ℝ) - a₂) ^ 2 * (e₁.1 ^ 2 + e₁.2 ^ 2) +
            2 * ((a₁ : ℝ) - a₂) * ((b₁ : ℝ) - b₂) * (e₁.1 * e₂.1 + e₁.2 * e₂.2) +
            ((b₁ : ℝ) - b₂) ^ 2 * (e₂.1 ^ 2 + e₂.2 ^ 2) := by ring
        _ = _ := by rw [he1, he2, hdot]; ring
    have hduw : sqDist (pts w) (pts u) = 1 := (sqDist_comm _ _).trans (hUDG.toUnitDistance.2 hadjuw)
    rcases hCk_lat u huCk with hu | hu | hu | hu <;> rcases hw_or with hvw | hv'w
    · -- `u = lat 1 (-1)`, `w ~ v = lat 0 0` → `w = lat 0 (-1)`
      have h := rigid_diamond_reflection hwz1
        (by rw [hv_lat, hu, hsq_lat]; norm_num) hdz1v
        (by rw [hz1_lat, hu, hsq_lat]; norm_num)
        ((sqDist_comm (pts w) (pts v)).trans (hUDG.toUnitDistance.2 hvw)) hduw
      refine ⟨0, -1, ?_⟩
      ext <;> [have hx := congrArg Prod.fst h; have hy := congrArg Prod.snd h] <;>
        simp only [hv_lat, hz1_lat, hu, lat, Int.cast_zero, Int.cast_one, Int.cast_neg,
          zero_mul, one_mul, neg_mul, add_zero] at * <;> linarith
    · -- `u = lat 1 (-1)`, `w ~ v' = lat 1 1` → `sqDist u v' = 4`, so `w = midpoint = z₁`, contradicting `hwz1`!
      exfalso
      have hmid := unit_circle_midpoint (p := pts u) (q := pts v') (x := pts w)
        (by rw [hu, hv'_lat, hsq_lat]; norm_num) hduw ((sqDist_comm (pts w) (pts v')).trans (hUDG.toUnitDistance.2 hv'w))
      exact hwz1 (by
        rw [hmid, hu, hv'_lat, hz1_lat]
        ext <;> simp only [lat, Int.cast_one, Int.cast_neg, Int.cast_zero, one_mul, neg_mul, zero_mul, add_zero] <;> ring)
    · -- `u = lat (-1) 1`, `w ~ v = lat 0 0` → `w = lat (-1) 0`
      have h := rigid_diamond_reflection hwz2
        (by rw [hv_lat, hu, hsq_lat]; norm_num) hdz2v
        (by rw [hz2_lat, hu, hsq_lat]; norm_num)
        ((sqDist_comm (pts w) (pts v)).trans (hUDG.toUnitDistance.2 hvw)) hduw
      refine ⟨-1, 0, ?_⟩
      ext <;> [have hx := congrArg Prod.fst h; have hy := congrArg Prod.snd h] <;>
        simp only [hv_lat, hz2_lat, hu, lat, Int.cast_zero, Int.cast_one, Int.cast_neg,
          zero_mul, one_mul, neg_mul, add_zero] at * <;> linarith
    · -- `u = lat (-1) 1`, `w ~ v' = lat 1 1` → `sqDist = 4`, midpoint `= z₂`!
      exfalso
      have hmid := unit_circle_midpoint (p := pts u) (q := pts v') (x := pts w)
        (by rw [hu, hv'_lat, hsq_lat]; norm_num) hduw ((sqDist_comm (pts w) (pts v')).trans (hUDG.toUnitDistance.2 hv'w))
      exact hwz2 (by
        rw [hmid, hu, hv'_lat, hz2_lat]
        ext <;> simp only [lat, Int.cast_one, Int.cast_neg, Int.cast_zero, one_mul, neg_mul, zero_mul, add_zero] <;> ring)
    · -- `u = lat 2 0`, `w ~ v = lat 0 0` → `sqDist = 4`, midpoint `= z₁`!
      exfalso
      have hmid := unit_circle_midpoint (p := pts u) (q := pts v) (x := pts w)
        (by rw [hu, hv_lat, hsq_lat]; norm_num) hduw ((sqDist_comm (pts w) (pts v)).trans (hUDG.toUnitDistance.2 hvw))
      exact hwz1 (by
        rw [hmid, hu, hv_lat, hz1_lat]
        ext <;> simp only [lat, Int.cast_one, Int.cast_ofNat, Int.cast_zero, one_mul, zero_mul, add_zero] <;> ring)
    · -- `u = lat 2 0`, `w ~ v' = lat 1 1` → `w = lat 2 1`
      have h := rigid_diamond_reflection hwz1
        (by rw [hv'_lat, hu, hsq_lat]; norm_num) hdz1v'
        (by rw [hz1_lat, hu, hsq_lat]; norm_num)
        ((sqDist_comm (pts w) (pts v')).trans (hUDG.toUnitDistance.2 hv'w)) hduw
      refine ⟨2, 1, ?_⟩
      ext <;> [have hx := congrArg Prod.fst h; have hy := congrArg Prod.snd h] <;>
        simp only [hv'_lat, hz1_lat, hu, lat, Int.cast_zero, Int.cast_one, Int.cast_ofNat,
          zero_mul, one_mul, add_zero] at * <;> linarith
    · -- `u = lat 0 2`, `w ~ v = lat 0 0` → `sqDist = 4`, midpoint `= z₂`!
      exfalso
      have hmid := unit_circle_midpoint (p := pts u) (q := pts v) (x := pts w)
        (by rw [hu, hv_lat, hsq_lat]; norm_num) hduw ((sqDist_comm (pts w) (pts v)).trans (hUDG.toUnitDistance.2 hvw))
      exact hwz2 (by
        rw [hmid, hu, hv_lat, hz2_lat]
        ext <;> simp only [lat, Int.cast_one, Int.cast_ofNat, Int.cast_zero, one_mul, zero_mul, add_zero] <;> ring)
    · -- `u = lat 0 2`, `w ~ v' = lat 1 1` → `w = lat 1 2`
      have h := rigid_diamond_reflection hwz2
        (by rw [hv'_lat, hu, hsq_lat]; norm_num) hdz2v'
        (by rw [hz2_lat, hu, hsq_lat]; norm_num)
        ((sqDist_comm (pts w) (pts v')).trans (hUDG.toUnitDistance.2 hv'w)) hduw
      refine ⟨1, 2, ?_⟩
      ext <;> [have hx := congrArg Prod.fst h; have hy := congrArg Prod.snd h] <;>
        simp only [hv'_lat, hz2_lat, hu, lat, Int.cast_zero, Int.cast_one, Int.cast_ofNat,
          zero_mul, one_mul, add_zero] at * <;> linarith
  -- Every vertex of `supp` lies in the triangular lattice `T`, so `supp` is 3-colorable! Contradiction!
  obtain ⟨c3, hc3⟩ := triLattice_three_colorable (o := o) he1 he2 he12
  refine hnot_3col ⟨fun w => c3 (pts w), ?_⟩
  intro x hx y hy hadj
  obtain ⟨a₁, b₁, h1⟩ := hsupp_lat x hx
  obtain ⟨a₂, b₂, h2⟩ := hsupp_lat y hy
  dsimp only
  dsimp only [lat] at h1 h2
  rw [h1, h2]
  exact hc3 a₁ b₁ a₂ b₂ (by rw [← h1, ← h2]; exact hUDG.toUnitDistance.2 hadj)

/-- **Theorem 2.3 Corollary (`n ≤ 11` strict `< 4` dual barrier):**
For EVERY finite planar unit-distance graph `G` (induced or non-induced!) on `n ≤ 11` vertices
whose induced Euclidean completion `G_ind = UDG(pts)` is 4-colorable, every dual
`FractionalClique G` has total weight strictly `< 4` (kernel-proved strict dual-weight bound;
concluding the primal optimal weight is strictly `< 4` relies on finite LP strong duality outside
the Lean formalization). -/
theorem two_circle_n_le_11_strict_lt_four {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {pts : V → ℝ × ℝ}
    (hUDG : IsUnitDistanceEmbedding G pts)
    (hcard : Fintype.card V ≤ 11)
    (cInd : (SimpleGraph.fromRel (fun u v => u ≠ v ∧ sqDist (pts u) (pts v) = 1)).Coloring (Fin 4)) :
    ∀ dq : FractionalClique G, dq.totalWeight < 4 := by
  classical
  let Gind : SimpleGraph V := SimpleGraph.fromRel (fun u v => u ≠ v ∧ sqDist (pts u) (pts v) = 1)
  have hle : G ≤ Gind := by
    intro u v hadj
    exact ⟨G.ne_of_adj hadj, Or.inl ⟨G.ne_of_adj hadj, hUDG.2 hadj⟩⟩
  have hIndEmb : IsInducedUnitDistanceEmbedding Gind pts := by
    refine ⟨hUDG.1, fun u v huv => ?_⟩
    simp only [Gind, SimpleGraph.fromRel_adj, huv, true_and, ne_eq, Ne.symm huv, not_false_eq_true]
    constructor
    · rintro (h | h)
      · exact h
      · exact (sqDist_comm _ _).trans h
    · intro h; exact Or.inl h
  intro dq
  by_contra hge
  push Not at hge
  -- Scale `dq` onto `Gind` by `4 / dq.totalWeight ∈ (0, 1]` to get a weight-4 dual on `Gind`!
  have hpos : (0 : ℚ) < dq.totalWeight := by linarith
  let dqInd : FractionalClique Gind :=
    (dq.mono hle).scale (4 / dq.totalWeight) (by positivity) ((div_le_one hpos).mpr hge)
  have htot4 : dqInd.totalWeight = 4 := by
    rw [FractionalClique.scale_totalWeight, FractionalClique.mono_totalWeight,
      div_mul_cancel₀ _ hpos.ne']
  have hall3 := two_circle_color_class_obstruction hIndEmb cInd dqInd htot4
  have hsum12 : 12 ≤ ∑ i : Fin 4, (Finset.univ.filter fun v : V => 0 < dqInd.y v ∧ cInd v = i).card := by
    rw [Fin.sum_univ_four]
    linarith [hall3 0, hall3 1, hall3 2, hall3 3]
  have hsum_le_n : ∑ i : Fin 4, (Finset.univ.filter fun v : V => 0 < dqInd.y v ∧ cInd v = i).card ≤
      Fintype.card V := by
    calc ∑ i : Fin 4, (Finset.univ.filter fun v : V => 0 < dqInd.y v ∧ cInd v = i).card
        ≤ ∑ i : Fin 4, (Finset.univ.filter fun v : V => cInd v = i).card :=
          Finset.sum_le_sum fun i _ => Finset.card_le_card (fun v hv =>
            mem_filter.mpr ⟨mem_univ v, (mem_filter.mp hv).2.2⟩)
      _ = Fintype.card V := by
          rw [← Finset.card_eq_sum_card_fiberwise (f := cInd) (s := Finset.univ) (t := Finset.univ)
            (fun _ _ => mem_univ _), Finset.card_univ]
  omega

end TwoCircleObstruction

/-! ## 4. Theorem 3.1: Multi-Spindle Single-Diamond Collapse (`χ_f(M^(m)) = 7/2` for ALL `m ≥ 1`) -/

section MultiSpindleCollapse

/-- Vertex type `Fin 4 ⊕ (Fin m × Fin 3)` of the `m`-cap single-diamond amalgamation `M^(m)`
(`|V| = 4 + 3m`). Base diamond: `inl 0 = a`, `inl 1 = b`, `inl 2 = c`, `inl 3 = d` (`ad ∉ E`);
`j`-th spindle cap: `inr (j, 0) = e_j`, `inr (j, 1) = f_j`, `inr (j, 2) = g_j`. -/
abbrev MultiSpindleVert (m : ℕ) := Fin 4 ⊕ (Fin m × Fin 3)

theorem card_multiSpindleVert (m : ℕ) : Fintype.card (MultiSpindleVert m) = 4 + 3 * m := by
  simp [MultiSpindleVert, Fintype.card_sum, Fintype.card_prod]; ring

/-- Adjacency predicate of `M^(m)` (`|E| = 5 + 6m`). -/
def multiSpindleAdj (m : ℕ) : MultiSpindleVert m → MultiSpindleVert m → Prop
  | .inl i, .inl j => i ≠ j ∧ ¬ ((i = 0 ∧ j = 3) ∨ (i = 3 ∧ j = 0))
  | .inl i, .inr (_, t) => (i = 0 ∧ (t = 0 ∨ t = 1)) ∨ (i = 3 ∧ t = 2)
  | .inr (_, t), .inl i => (i = 0 ∧ (t = 0 ∨ t = 1)) ∨ (i = 3 ∧ t = 2)
  | .inr (j₁, t₁), .inr (j₂, t₂) => j₁ = j₂ ∧ t₁ ≠ t₂

/-- The `m`-cap single-diamond amalgamation graph `M^(m)` (`m : ℕ`). -/
def MultiSpindle (m : ℕ) : SimpleGraph (MultiSpindleVert m) where
  Adj := multiSpindleAdj m
  symm := ⟨fun u v h => by
    cases u <;> cases v <;> simp only [multiSpindleAdj] at h ⊢
    · exact ⟨h.1.symm, by tauto⟩
    · exact h
    · exact h
    · exact ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun u h => by
    cases u <;> simp only [multiSpindleAdj] at h
    · exact h.1 rfl
    · exact h.2 rfl⟩

instance instDecidableRelMultiSpindle (m : ℕ) : DecidableRel (MultiSpindle m).Adj :=
  fun u v => by
    cases u <;> cases v <;> simp only [MultiSpindle, multiSpindleAdj] <;> infer_instance

/-- Base diamond `(7 : 2)`-color assignment (independent of `m`). -/
def multiSpindleBaseColor : Fin 4 → Finset (Fin 7)
  | 0 => {0, 1}
  | 1 => {3, 4}
  | 2 => {5, 6}
  | 3 => {0, 2}

/-- Spindle cap `(7 : 2)`-color assignment (independent of `m`). -/
def multiSpindleCapColor : Fin 3 → Finset (Fin 7)
  | 0 => {2, 3}
  | 1 => {4, 5}
  | 2 => {1, 6}

/-- Explicit `(7 : 2)`-coloring of `M^(m)` for ALL `m : ℕ` (Theorem 3.1 of the companion paper):
color classes `{a,d}`, `{a}∪G`, `{d}∪E`, `{b}∪E`, `{b}∪F`, `{c}∪F`, `{c}∪G`. -/
def multiSpindleColors (m : ℕ) : MultiSpindleVert m → Finset (Fin 7)
  | .inl i => multiSpindleBaseColor i
  | .inr (_, t) => multiSpindleCapColor t

def multiSpindlePrimal (m : ℕ) : FractionalColoring (MultiSpindle m) :=
  FractionalColoring.ofBfoldColoring (k := 7) (b := 2) (by decide)
    (multiSpindleColors m)
    (fun v => by
      cases v with
      | inl i =>
        change 2 ≤ (multiSpindleBaseColor i).card
        fin_cases i <;> decide
      | inr jt =>
        rcases jt with ⟨_, t⟩
        change 2 ≤ (multiSpindleCapColor t).card
        fin_cases t <;> decide)
    (fun u v hadj => by
      cases u with
      | inl i =>
        cases v with
        | inl j =>
          simp only [MultiSpindle, multiSpindleAdj] at hadj
          change Disjoint (multiSpindleBaseColor i) (multiSpindleBaseColor j)
          fin_cases i <;> fin_cases j <;>
            first | exact absurd hadj (by decide) | decide
        | inr jt =>
          rcases jt with ⟨_, t⟩
          simp only [MultiSpindle, multiSpindleAdj] at hadj
          change Disjoint (multiSpindleBaseColor i) (multiSpindleCapColor t)
          fin_cases i <;> fin_cases t <;>
            first | exact absurd hadj (by decide) | decide
      | inr jt =>
        rcases jt with ⟨j₁, t₁⟩
        cases v with
        | inl i =>
          simp only [MultiSpindle, multiSpindleAdj] at hadj
          change Disjoint (multiSpindleCapColor t₁) (multiSpindleBaseColor i)
          fin_cases i <;> fin_cases t₁ <;>
            first | exact absurd hadj (by decide) | decide
        | inr jt' =>
          rcases jt' with ⟨j₂, t₂⟩
          simp only [MultiSpindle, multiSpindleAdj] at hadj
          change Disjoint (multiSpindleCapColor t₁) (multiSpindleCapColor t₂)
          fin_cases t₁ <;> fin_cases t₂ <;>
            first | exact absurd hadj.2 (by decide) | decide)

theorem multiSpindlePrimal_totalWeight (m : ℕ) :
    (multiSpindlePrimal m).totalWeight = 7 / 2 := by
  simpa [multiSpindlePrimal] using
    FractionalColoring.ofBfoldColoring_totalWeight (G := MultiSpindle m) (k := 7) (b := 2)
      (by decide) (multiSpindleColors m) _ _

/-- Symmetric dual fractional clique of weight `7 / 2` on `M^(m)` for ALL `m ≥ 1`:
`y(a) = y(b) = y(c) = y(d) = 1 / 2` and `y(e_j) = y(f_j) = y(g_j) = 1 / (2m)`. -/
def multiSpindleDual (m : ℕ) (hm : 1 ≤ m) : FractionalClique (MultiSpindle m) where
  y v := match v with
    | .inl _ => 1 / 2
    | .inr _ => 1 / (2 * (m : ℚ))
  nonneg v := by cases v <;> (dsimp only; positivity)
  indep_le I hI := by
    have hm_pos : (0 : ℚ) < (m : ℚ) := by exact_mod_cast hm
    let Ibase := I.filter fun v => v.isLeft = true
    let Icap := I.filter fun v => v.isRight = true
    have hsplit : ∑ v ∈ I, (match v with | .inl _ => (1 / 2 : ℚ) | .inr _ => 1 / (2 * (m : ℚ))) =
        (Ibase.card : ℚ) * (1 / 2) + (Icap.card : ℚ) * (1 / (2 * (m : ℚ))) := by
      have hdisj : Disjoint Ibase Icap := by
        rw [Finset.disjoint_left]; intro v h1 h2
        cases v <;> simp [Ibase, Icap] at h1 h2
      have hunion : I = Ibase ∪ Icap := by
        ext v; cases v <;> simp [Ibase, Icap]
      rw [hunion, Finset.sum_union hdisj]
      have h1 : ∑ v ∈ Ibase, (match v with | .inl _ => (1 / 2 : ℚ) | .inr _ => 1 / (2 * (m : ℚ))) =
          (Ibase.card : ℚ) * (1 / 2) := by
        calc _ = ∑ _v ∈ Ibase, (1 / 2 : ℚ) := Finset.sum_congr rfl fun v hv => by
                cases v with | inl _ => rfl | inr _ => simp [Ibase] at hv
          _ = _ := by simp
      have h2 : ∑ v ∈ Icap, (match v with | .inl _ => (1 / 2 : ℚ) | .inr _ => 1 / (2 * (m : ℚ))) =
          (Icap.card : ℚ) * (1 / (2 * (m : ℚ))) := by
        calc _ = ∑ _v ∈ Icap, (1 / (2 * (m : ℚ))) := Finset.sum_congr rfl fun v hv => by
                cases v with | inl _ => simp [Icap] at hv | inr _ => rfl
          _ = _ := by simp
      rw [h1, h2]
    rw [hsplit]
    -- Each cap `j` is a triangle `K₃`, so `Icap` has at most 1 vertex per `j ∈ Fin m`, hence `Icap.card ≤ m`!
    have hcap_le_m : Icap.card ≤ m := by
      let proj : MultiSpindleVert m → Fin m := fun v => match v with
        | .inl _ => ⟨0, hm⟩
        | .inr (j, _) => j
      have hinj : Set.InjOn proj (Icap : Set (MultiSpindleVert m)) := by
        intro u hu v hv heq
        have hu' := mem_filter.mp (mem_coe.mp hu)
        have hv' := mem_filter.mp (mem_coe.mp hv)
        cases u with
        | inl _ => simp at hu'
        | inr ujt =>
          cases v with
          | inl _ => simp at hv'
          | inr vjt =>
            rcases ujt with ⟨j₁, t₁⟩; rcases vjt with ⟨j₂, t₂⟩
            simp only [proj] at heq
            subst heq
            by_cases ht : t₁ = t₂
            · subst ht; rfl
            · exfalso; exact hI hu'.1 hv'.1 ⟨rfl, ht⟩
      calc Icap.card = (Icap.image proj).card := (Finset.card_image_of_injOn hinj).symm
        _ ≤ (Finset.univ : Finset (Fin m)).card := Finset.card_le_card (subset_univ _)
        _ = m := by simp
    -- On base `{a, b, c, d}`, the only non-edge is `{a, d}`, so either `Ibase.card ≤ 1` or
    -- `Ibase = {inl 0, inl 3}` (which kills EVERY cap vertex, forcing `Icap.card = 0`!).
    by_cases hbase1 : Ibase.card ≤ 1
    · have hb_q : (Ibase.card : ℚ) ≤ 1 := by exact_mod_cast hbase1
      have hc_q : (Icap.card : ℚ) ≤ (m : ℚ) := by exact_mod_cast hcap_le_m
      have hterm : (Icap.card : ℚ) * (1 / (2 * (m : ℚ))) ≤ 1 / 2 := by
        calc (Icap.card : ℚ) * (1 / (2 * (m : ℚ)))
            ≤ (m : ℚ) * (1 / (2 * (m : ℚ))) := mul_le_mul_of_nonneg_right hc_q (by positivity)
          _ = 1 / 2 := by field_simp [hm_pos.ne']
      linarith
    · -- `Ibase.card ≥ 2` forces both `inl 0 ∈ I` and `inl 3 ∈ I` (and `Ibase.card = 2`), so `Icap = ∅`!
      have h0_mem : (.inl 0 : MultiSpindleVert m) ∈ I := by
        by_contra h0
        have hle1 : Ibase.card ≤ 1 := by
          rw [Finset.card_le_one]
          intro x hx y hy
          have hx' := mem_filter.mp hx; have hy' := mem_filter.mp hy
          cases x with
          | inr _ => simp at hx'
          | inl ix =>
            cases y with
            | inr _ => simp at hy'
            | inl iy =>
              by_contra hne
              have hix0 : ix ≠ 0 := fun h => h0 (h ▸ hx'.1)
              have hiy0 : iy ≠ 0 := fun h => h0 (h ▸ hy'.1)
              exact hI hx'.1 hy'.1 ⟨fun h => hne (congrArg Sum.inl h),
                by rintro (⟨h, _⟩ | ⟨_, h⟩); exact hix0 h; exact hiy0 h⟩
        omega
      have h3_mem : (.inl 3 : MultiSpindleVert m) ∈ I := by
        by_contra h3
        have hle1 : Ibase.card ≤ 1 := by
          rw [Finset.card_le_one]
          intro x hx y hy
          have hx' := mem_filter.mp hx; have hy' := mem_filter.mp hy
          cases x with
          | inr _ => simp at hx'
          | inl ix =>
            cases y with
            | inr _ => simp at hy'
            | inl iy =>
              by_contra hne
              have hix3 : ix ≠ 3 := fun h => h3 (h ▸ hx'.1)
              have hiy3 : iy ≠ 3 := fun h => h3 (h ▸ hy'.1)
              exact hI hx'.1 hy'.1 ⟨fun h => hne (congrArg Sum.inl h),
                by rintro (⟨_, h⟩ | ⟨h, _⟩); exact hiy3 h; exact hix3 h⟩
        omega
      have hbase2 : Ibase.card ≤ 2 := by
        have hsub : Ibase ⊆ {.inl 0, .inl 3} := by
          intro x hx
          have hx' := mem_filter.mp hx
          cases x with
          | inr _ => simp at hx'
          | inl ix =>
            fin_cases ix
            · simp
            · exfalso; exact hI h0_mem hx'.1 ⟨by decide, by decide⟩
            · exfalso; exact hI h0_mem hx'.1 ⟨by decide, by decide⟩
            · simp
        exact le_trans (Finset.card_le_card hsub) (Finset.card_le_two)
      have hcap0 : Icap.card = 0 := by
        rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro x hx
        have hx' := mem_filter.mp hx
        cases x with
        | inl _ => simp at hx'
        | inr jt =>
          rcases jt with ⟨j, t⟩
          fin_cases t
          · exact hI h0_mem hx'.1 (Or.inl ⟨rfl, Or.inl rfl⟩)
          · exact hI h0_mem hx'.1 (Or.inl ⟨rfl, Or.inr rfl⟩)
          · exact hI h3_mem hx'.1 (Or.inr ⟨rfl, rfl⟩)
      have hb2_q : (Ibase.card : ℚ) ≤ 2 := by exact_mod_cast hbase2
      rw [hcap0]
      simp only [Nat.cast_zero, zero_mul, add_zero]
      linarith

theorem multiSpindleDual_totalWeight (m : ℕ) (hm : 1 ≤ m) :
    (multiSpindleDual m hm).totalWeight = 7 / 2 := by
  have hm_pos : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simp only [FractionalClique.totalWeight, multiSpindleDual, Fintype.sum_sum_type,
    Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  field_simp [hm_pos]
  ring

/-- **Theorem 3.1 (Multi-Spindle Single-Diamond Collapse):**
For EVERY integer `m ≥ 1`, the `m`-cap single-diamond amalgamation `M^(m)` satisfies
**`χ_f(M^(m)) = 7 / 2`** identically. -/
theorem multiSpindle_chi_f_exact (m : ℕ) (hm : 1 ≤ m) :
    HasFractionalChromaticNumber (MultiSpindle m) (7 / 2) :=
  hasFractionalChromaticNumber_of_primal_dual
    (multiSpindlePrimal m) (multiSpindlePrimal_totalWeight m)
    (multiSpindleDual m hm) (multiSpindleDual_totalWeight m hm)

/-- Exact graph isomorphism between the geometric 10-vertex induced UDG `GeomM2_10`
(Theorem 3.1 of the companion paper) and the abstract 2-cap spindle amalgamation `MultiSpindle 2`. -/
def geomM2IsoMultiSpindle2 : GeomM2_10 ≃g MultiSpindle 2 where
  toFun
    | 0 => .inl 0 | 1 => .inl 1 | 2 => .inl 2 | 3 => .inl 3
    | 4 => .inr (0, 0) | 5 => .inr (0, 1) | 6 => .inr (0, 2)
    | 7 => .inr (1, 0) | 8 => .inr (1, 1) | 9 => .inr (1, 2)
  invFun
    | .inl 0 => 0 | .inl 1 => 1 | .inl 2 => 2 | .inl 3 => 3
    | .inr (0, 0) => 4 | .inr (0, 1) => 5 | .inr (0, 2) => 6
    | .inr (1, 0) => 7 | .inr (1, 1) => 8 | .inr (1, 2) => 9
  left_inv x := by fin_cases x <;> rfl
  right_inv x := by
    rcases x with i | ⟨j, t⟩
    · fin_cases i <;> rfl
    · fin_cases j <;> fin_cases t <;> rfl
  map_rel_iff' {u v} := by
    fin_cases u <;> fin_cases v <;> decide

theorem geomM2_chi_f_exact : HasFractionalChromaticNumber GeomM2_10 (7 / 2) := by
  have h2 := multiSpindle_chi_f_exact 2 (by decide)
  refine ⟨?_, ?_⟩
  · obtain ⟨⟨fc, hfc⟩, _⟩ := h2
    exact ⟨fc.ofGraphHom geomM2IsoMultiSpindle2.toHom, by rw [FractionalColoring.ofGraphHom_totalWeight, hfc]⟩
  · intro fc
    obtain ⟨_, hlb⟩ := h2
    have h := hlb (fc.ofGraphHom geomM2IsoMultiSpindle2.symm.toHom)
    rwa [FractionalColoring.ofGraphHom_totalWeight] at h

end MultiSpindleCollapse

/-! ## 5. Theorem 3.2: Total Collapse of `𝒮_comb(H)` on `T = ℤ[1, ω₁]` vs Fully Capped Mod-3 Torus `15/4` -/

section CombinatorialSpindleCollapse

/-- Unit displacement in the triangular lattice `T = ℤ[1, ω₁]` (`a^2 + ab + b^2 = 1`). -/
def isTriUnitStep (d : ℤ × ℤ) : Prop :=
  d.1 ^ 2 + d.1 * d.2 + d.2 ^ 2 = 1

/-- `√3`-diamond tip displacement in `T = ℤ[1, ω₁]` (`a^2 + ab + b^2 = 3`). -/
def isTriDiamondStep (d : ℤ × ℤ) : Prop :=
  d.1 ^ 2 + d.1 * d.2 + d.2 ^ 2 = 3

/-- Vertex type of `𝒮_comb(H)` for a finite core `core : Fin n → ℤ × ℤ` and `k` spindle caps. -/
abbrev SCombVert (n k : ℕ) := Fin n ⊕ (Fin k × Fin 3)

/-- Pure combinatorial spindle inflation `𝒮_comb(H)` of a finite core `H ⊆ T = ℤ[1, ω₁]`
with `k` disjoint spindle caps attached to pairs `caps j = (a_j, d_j)` without inter-cap edges. -/
def scombAdj {n k : ℕ} (core : Fin n → ℤ × ℤ) (caps : Fin k → Fin n × Fin n) :
    SCombVert n k → SCombVert n k → Prop
  | .inl u, .inl v => isTriUnitStep (core u - core v)
  | .inl u, .inr (j, t) =>
      (u = (caps j).1 ∧ (t = 0 ∨ t = 1)) ∨ (u = (caps j).2 ∧ t = 2)
  | .inr (j, t), .inl u =>
      (u = (caps j).1 ∧ (t = 0 ∨ t = 1)) ∨ (u = (caps j).2 ∧ t = 2)
  | .inr (j₁, t₁), .inr (j₂, t₂) => j₁ = j₂ ∧ t₁ ≠ t₂

/-- Adjacency relation for attaching `k` disjoint 3-vertex spindle caps `{e_j, f_j, g_j}`
to tip pairs `caps j = (a_j, d_j)` of an arbitrary base graph `G` without inter-cap edges. -/
def spindleExtendAdj {V : Type*} (G : SimpleGraph V) {k : ℕ} (caps : Fin k → V × V) :
    (V ⊕ (Fin k × Fin 3)) → (V ⊕ (Fin k × Fin 3)) → Prop
  | .inl u, .inl v => G.Adj u v
  | .inl u, .inr (j, t) =>
      (u = (caps j).1 ∧ (t = 0 ∨ t = 1)) ∨ (u = (caps j).2 ∧ t = 2)
  | .inr (j, t), .inl u =>
      (u = (caps j).1 ∧ (t = 0 ∨ t = 1)) ∨ (u = (caps j).2 ∧ t = 2)
  | .inr (j₁, t₁), .inr (j₂, t₂) => j₁ = j₂ ∧ t₁ ≠ t₂

def SCombGraph {n k : ℕ} (core : Fin n → ℤ × ℤ) (caps : Fin k → Fin n × Fin n) :
    SimpleGraph (SCombVert n k) where
  Adj := scombAdj core caps
  symm := ⟨fun u v h => by
    cases u <;> cases v <;> simp only [scombAdj] at h ⊢
    · simp only [isTriUnitStep, Prod.fst_sub, Prod.snd_sub] at h ⊢; linarith
    · exact h
    · exact h
    · exact ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun u h => by
    cases u <;> simp only [scombAdj] at h
    · simp [isTriUnitStep] at h
    · exact h.2 rfl⟩

/-- The quotient `T / (1 + ω₁)T` by the sublattice generated by `(1,1)` and `(−1,2)` gives the 3-coloring coordinate `c₁(a, b) = (a - b) mod 3 ∈ Fin 3`. -/
def triC1 (p : ℤ × ℤ) : Fin 3 :=
  ⟨((p.1 - p.2) % 3).toNat, by omega⟩

/-- `T / 2T` 4-coloring coordinate `q(a, b) = 3 + (a mod 2) + 2*(b mod 2) ∈ {3, 4, 5, 6} ⊂ Fin 7`. -/
def triQ (p : ℤ × ℤ) : Fin 7 :=
  ⟨3 + (p.1 % 2).toNat + 2 * (p.2 % 2).toNat, by omega⟩

theorem triUnitStep_c1_ne {p q : ℤ × ℤ} (h : isTriUnitStep (p - q)) : triC1 p ≠ triC1 q := by
  intro heq
  have hv := congrArg Fin.val heq
  simp only [triC1] at hv
  have hdvd : (3 : ℤ) ∣ (p.1 - q.1) - (p.2 - q.2) := by omega
  obtain ⟨k, hk⟩ := hdvd
  simp only [isTriUnitStep, Prod.fst_sub, Prod.snd_sub] at h
  have hrewrite : (p.1 - q.1) ^ 2 + (p.1 - q.1) * (p.2 - q.2) + (p.2 - q.2) ^ 2 =
      ((p.1 - q.1) - (p.2 - q.2)) ^ 2 + 3 * ((p.1 - q.1) * (p.2 - q.2)) := by ring
  rw [hrewrite, hk] at h
  have h3 : 3 * (3 * k ^ 2 + (p.1 - q.1) * (p.2 - q.2)) = 1 := by linarith
  omega

theorem triUnitStep_q_ne {p q : ℤ × ℤ} (h : isTriUnitStep (p - q)) : triQ p ≠ triQ q := by
  intro heq
  have hv := congrArg Fin.val heq
  simp only [triQ] at hv
  obtain ⟨k1, hk1⟩ : (2 : ℤ) ∣ (p.1 - q.1) := by omega
  obtain ⟨k2, hk2⟩ : (2 : ℤ) ∣ (p.2 - q.2) := by omega
  simp only [isTriUnitStep, Prod.fst_sub, Prod.snd_sub] at h
  rw [hk1, hk2] at h
  have h4 : 4 * (k1 ^ 2 + k1 * k2 + k2 ^ 2) = 1 := by linarith
  omega

theorem triDiamondStep_c1_eq {p q : ℤ × ℤ} (h : isTriDiamondStep (p - q)) : triC1 p = triC1 q := by
  simp only [isTriDiamondStep, Prod.fst_sub, Prod.snd_sub] at h
  have hdvd_sq : (3 : ℤ) ∣ ((p.1 - q.1) - (p.2 - q.2)) ^ 2 :=
    ⟨1 - (p.1 - q.1) * (p.2 - q.2), by linarith⟩
  have hdvd : (3 : ℤ) ∣ (p.1 - q.1) - (p.2 - q.2) := by
    have hp : Prime (3 : ℤ) := Int.prime_iff_natAbs_prime.mpr (by decide)
    exact hp.dvd_of_dvd_pow hdvd_sq
  obtain ⟨k, hk⟩ := hdvd
  apply Fin.ext
  simp only [triC1]
  omega

theorem triDiamondStep_q_ne {p q : ℤ × ℤ} (h : isTriDiamondStep (p - q)) : triQ p ≠ triQ q := by
  intro heq
  have hv := congrArg Fin.val heq
  simp only [triQ] at hv
  obtain ⟨k1, hk1⟩ : (2 : ℤ) ∣ (p.1 - q.1) := by omega
  obtain ⟨k2, hk2⟩ : (2 : ℤ) ∣ (p.2 - q.2) := by omega
  simp only [isTriDiamondStep, Prod.fst_sub, Prod.snd_sub] at h
  rw [hk1, hk2] at h
  have h4 : 4 * (k1 ^ 2 + k1 * k2 + k2 ^ 2) = 3 := by linarith
  omega

/-- Auxiliary cap 2-set palette parameterized by core residue `r ∈ Fin 3` and distinct
`sa, sd ∈ {3, 4, 5, 6} ⊂ Fin 7`. -/
def scombCapColorSet (r : Fin 3) (sa sd : Fin 7) : Fin 3 → Finset (Fin 7)
  | 0 => {sd, ⟨(r.val + 2) % 3, by omega⟩}
  | 1 => ({3, 4, 5, 6} : Finset (Fin 7)) \ {sa, sd}
  | 2 => {sa, ⟨(r.val + 1) % 3, by omega⟩}

theorem triQ_ge_three (p : ℤ × ℤ) : 3 ≤ (triQ p).val := by
  simp only [triQ]; omega

theorem scombCoreColorSet_card (r : Fin 3) (s : Fin 7) (hs : 3 ≤ s.val) :
    2 ≤ ({⟨r.val, by omega⟩, s} : Finset (Fin 7)).card := by
  revert r s hs; decide

theorem scombCoreColorSet_disj (r₁ r₂ : Fin 3) (s₁ s₂ : Fin 7)
    (hs₁ : 3 ≤ s₁.val) (hs₂ : 3 ≤ s₂.val) (hr : r₁ ≠ r₂) (hs : s₁ ≠ s₂) :
    Disjoint ({⟨r₁.val, by omega⟩, s₁} : Finset (Fin 7))
             ({⟨r₂.val, by omega⟩, s₂} : Finset (Fin 7)) := by
  revert r₁ r₂ s₁ s₂ hs₁ hs₂ hr hs; decide

theorem scombCapColorSet_card (r : Fin 3) (sa sd : Fin 7)
    (hsa : 3 ≤ sa.val) (hsd : 3 ≤ sd.val) (hne : sa ≠ sd) (t : Fin 3) :
    2 ≤ (scombCapColorSet r sa sd t).card := by
  revert r sa sd t hsa hsd hne; decide

theorem scombCapColorSet_disj_cap (r : Fin 3) (sa sd : Fin 7)
    (hsa : 3 ≤ sa.val) (hsd : 3 ≤ sd.val) (hne : sa ≠ sd) (t₁ t₂ : Fin 3) (ht : t₁ ≠ t₂) :
    Disjoint (scombCapColorSet r sa sd t₁) (scombCapColorSet r sa sd t₂) := by
  revert r sa sd t₁ t₂ hsa hsd hne ht; decide

theorem scombCapColorSet_disj_core (r : Fin 3) (sa sd : Fin 7)
    (hsa : 3 ≤ sa.val) (hsd : 3 ≤ sd.val) (hne : sa ≠ sd) :
    Disjoint ({⟨r.val, by omega⟩, sa} : Finset (Fin 7)) (scombCapColorSet r sa sd 0) ∧
    Disjoint ({⟨r.val, by omega⟩, sa} : Finset (Fin 7)) (scombCapColorSet r sa sd 1) ∧
    Disjoint ({⟨r.val, by omega⟩, sd} : Finset (Fin 7)) (scombCapColorSet r sa sd 2) := by
  revert r sa sd hsa hsd hne; decide

/-- Closed-form `(7 : 2)`-coloring of `𝒮_comb(H)` via `(T / (1 + ω₁)T) ⊔ (T / 2T)` (Theorem 3.2
of the companion paper): every core vertex receives `{c₁(v), q(v)}`, and every diamond cap `{e, f, g}`
receives three pairwise-disjoint 2-sets avoiding `{r, s}` at `e, f` and `{r, s'}` at `g`. -/
def scombSevenTwoColor {n k : ℕ} (core : Fin n → ℤ × ℤ) (caps : Fin k → Fin n × Fin n) :
    SCombVert n k → Finset (Fin 7)
  | .inl u => {⟨(triC1 (core u)).val, by omega⟩, triQ (core u)}
  | .inr (j, t) =>
      scombCapColorSet (triC1 (core (caps j).1)) (triQ (core (caps j).1)) (triQ (core (caps j).2)) t

/-- **Theorem 3.2(1) (Total Collapse of Pure Combinatorial Spindle Inflation on `T = ℤ[1, ω₁]`):**
For EVERY finite subgraph `H ⊆ T` and EVERY attachment of finitely many spindle caps onto
`√3`-diamonds of `H` without inter-cap edges, `𝒮_comb(H)` admits a fractional coloring of total
weight **`7 / 2`** via a `(7 : 2)`-coloring. -/
theorem scomb_triangular_lattice_le_seven_halves {n k : ℕ}
    (core : Fin n → ℤ × ℤ) (caps : Fin k → Fin n × Fin n)
    (hcaps : ∀ j : Fin k, isTriDiamondStep (core (caps j).2 - core (caps j).1)) :
    ∃ fc : FractionalColoring (SCombGraph core caps), fc.totalWeight = 7 / 2 := by
  refine ⟨FractionalColoring.ofBfoldColoring (k := 7) (b := 2) (by decide)
    (scombSevenTwoColor core caps) ?_ ?_, ?_⟩
  · intro v
    cases v with
    | inl u =>
      exact scombCoreColorSet_card _ _ (triQ_ge_three _)
    | inr jt =>
      rcases jt with ⟨j, t⟩
      exact scombCapColorSet_card _ _ _ (triQ_ge_three _) (triQ_ge_three _)
        (triDiamondStep_q_ne (hcaps j)).symm t
  · intro u v hadj
    cases u with
    | inl u' =>
      cases v with
      | inl v' =>
        simp only [SCombGraph, scombAdj] at hadj
        exact scombCoreColorSet_disj _ _ _ _ (triQ_ge_three _) (triQ_ge_three _)
          (triUnitStep_c1_ne hadj) (triUnitStep_q_ne hadj)
      | inr jt =>
        rcases jt with ⟨j, t⟩
        simp only [SCombGraph, scombAdj] at hadj
        have hcore := scombCapColorSet_disj_core
          (triC1 (core (caps j).1)) (triQ (core (caps j).1)) (triQ (core (caps j).2))
          (triQ_ge_three _) (triQ_ge_three _) (triDiamondStep_q_ne (hcaps j)).symm
        rcases hadj with ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl⟩
        · exact hcore.1
        · exact hcore.2.1
        · have hc_eq : triC1 (core (caps j).2) = triC1 (core (caps j).1) := triDiamondStep_c1_eq (hcaps j)
          simp only [scombSevenTwoColor, hc_eq]
          exact hcore.2.2
    | inr jt =>
      rcases jt with ⟨j, t⟩
      cases v with
      | inl v' =>
        simp only [SCombGraph, scombAdj] at hadj
        have hcore := scombCapColorSet_disj_core
          (triC1 (core (caps j).1)) (triQ (core (caps j).1)) (triQ (core (caps j).2))
          (triQ_ge_three _) (triQ_ge_three _) (triDiamondStep_q_ne (hcaps j)).symm
        rcases hadj with ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl⟩
        · exact hcore.1.symm
        · exact hcore.2.1.symm
        · have hc_eq : triC1 (core (caps j).2) = triC1 (core (caps j).1) := triDiamondStep_c1_eq (hcaps j)
          simp only [scombSevenTwoColor, hc_eq]
          exact hcore.2.2.symm
      | inr jt' =>
        rcases jt' with ⟨j', t'⟩
        simp only [SCombGraph, scombAdj] at hadj
        rcases hadj with ⟨rfl, hne_t⟩
        exact scombCapColorSet_disj_cap _ _ _ (triQ_ge_three _) (triQ_ge_three _)
          (triDiamondStep_q_ne (hcaps j)).symm t t' hne_t
  · rw [FractionalColoring.ofBfoldColoring_totalWeight]; norm_num

/-- **Theorem 3.2(1b):** Whenever every cap joins a diamond-step pair and at least one capped pair
`(caps j₀).1, (caps j₀).2` together with two core vertices `b, c` realizes all five unit edges of
a diamond, `M₇` embeds homomorphically into `𝒮_comb(H)`, yielding exact
**`χ_f(𝒮_comb(H)) = 7 / 2`**. -/
theorem scomb_triangular_lattice_exact_of_diamond {n k : ℕ}
    (core : Fin n → ℤ × ℤ) (caps : Fin k → Fin n × Fin n)
    (hcaps : ∀ j : Fin k, isTriDiamondStep (core (caps j).2 - core (caps j).1))
    (j₀ : Fin k) (b c : Fin n)
    (hab : isTriUnitStep (core (caps j₀).1 - core b))
    (hac : isTriUnitStep (core (caps j₀).1 - core c))
    (hbc : isTriUnitStep (core b - core c))
    (hbd : isTriUnitStep (core b - core (caps j₀).2))
    (hcd : isTriUnitStep (core c - core (caps j₀).2)) :
    HasFractionalChromaticNumber (SCombGraph core caps) (7 / 2) := by
  refine ⟨scomb_triangular_lattice_le_seven_halves core caps hcaps, ?_⟩
  intro fc
  let f : MoserSpindle →g SCombGraph core caps := {
    toFun := fun
      | 0 => .inl (caps j₀).1
      | 1 => .inl b
      | 2 => .inl c
      | 3 => .inl (caps j₀).2
      | 4 => .inr (j₀, 0)
      | 5 => .inr (j₀, 1)
      | 6 => .inr (j₀, 2)
    map_rel' := by
      intro u v huv
      have hsymm : ∀ d : ℤ × ℤ, isTriUnitStep d → isTriUnitStep (-d) := fun d h => by
        simp only [isTriUnitStep, Prod.fst_neg, Prod.snd_neg] at h ⊢; linarith
      fin_cases u <;> fin_cases v <;>
        (try exact absurd huv (by decide))
      · exact hab
      · exact hac
      · exact Or.inl ⟨rfl, Or.inl rfl⟩
      · exact Or.inl ⟨rfl, Or.inr rfl⟩
      · change isTriUnitStep _; simpa [neg_sub] using hsymm _ hab
      · exact hbc
      · exact hbd
      · change isTriUnitStep _; simpa [neg_sub] using hsymm _ hac
      · change isTriUnitStep _; simpa [neg_sub] using hsymm _ hbc
      · exact hcd
      · change isTriUnitStep _; simpa [neg_sub] using hsymm _ hbd
      · change isTriUnitStep _; simpa [neg_sub] using hsymm _ hcd
      · exact Or.inr ⟨rfl, rfl⟩
      · exact Or.inl ⟨rfl, Or.inl rfl⟩
      · exact ⟨rfl, by decide⟩
      · exact ⟨rfl, by decide⟩
      · exact Or.inl ⟨rfl, Or.inr rfl⟩
      · exact ⟨rfl, by decide⟩
      · exact ⟨rfl, by decide⟩
      · exact Or.inr ⟨rfl, rfl⟩
      · exact ⟨rfl, by decide⟩
      · exact ⟨rfl, by decide⟩
  }
  have hlb := moser_chi_f_exact.2 (fc.ofGraphHom f)
  rwa [FractionalColoring.ofGraphHom_totalWeight] at hlb

/-- **Theorem 3.2(2) (Fully Capped Mod-3 Torus `𝒮_comb(T / 3T)` Wall: exact `15 / 4`):**
The 90-vertex, 189-edge graph `SCombTorusMod3` has 9 core vertices of `T / 3T` and 27 diamond caps.
Parity modulo `2` fails to descend to `T / 3T`. Multiplication by `3` acts as the identity on `T / 2T`. The fully capped graph has value `15 / 4`. -/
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

theorem torusMod3Nbrs_symm :
    ∀ u v : Fin 90, adjListBool torusMod3Nbrs u.val v.val = adjListBool torusMod3Nbrs v.val u.val :=
  checkAdjSymm_sound (by decide)

theorem torusMod3Nbrs_irr : ∀ u : Fin 90, adjListBool torusMod3Nbrs u.val u.val = false :=
  checkAdjIrr_sound (by decide)

abbrev SCombTorusMod3 : SimpleGraph (Fin 90) :=
  graphOfAdjList 90 torusMod3Nbrs torusMod3Nbrs_symm torusMod3Nbrs_irr

def torusMod3PrimalSets : List (List Nat × Nat) := [
  ([4, 8, 9, 12, 15, 18, 21, 24, 29, 32, 35, 38, 41, 44, 50, 53, 54, 57, 60, 63, 66, 69, 74, 77, 80, 83], 1),
  ([0, 8, 11, 18, 21, 24, 29, 32, 35, 38, 41, 44, 45, 48, 51, 54, 57, 60, 63, 66, 69, 74, 77, 80, 86, 89], 1),
  ([0, 4, 14, 17, 18, 21, 24, 29, 32, 35, 38, 41, 44, 47, 54, 57, 60, 63, 66, 69, 74, 77, 80, 81, 84, 87], 1),
  ([0, 4, 8, 19, 22, 25, 28, 31, 34, 37, 40, 43, 55, 58, 61, 64, 67, 70, 73, 76, 79], 1),
  ([0, 4, 8, 19, 22, 25, 28, 31, 34, 37, 40, 43, 55, 58, 61, 64, 67, 70, 73, 76, 79], 1),
  ([3, 7, 9, 12, 15, 20, 23, 26, 27, 30, 33, 41, 44, 45, 48, 51, 56, 59, 62, 65, 68, 71, 74, 81, 84, 87], 1),
  ([2, 7, 9, 12, 15, 20, 23, 26, 29, 36, 39, 42, 45, 48, 51, 56, 59, 62, 65, 68, 71, 77, 80, 81, 84, 87], 1),
  ([2, 3, 9, 12, 15, 20, 23, 26, 32, 35, 38, 45, 48, 51, 56, 59, 62, 65, 68, 71, 72, 75, 78, 81, 84, 87], 1),
  ([2, 3, 7, 10, 13, 16, 19, 22, 25, 46, 49, 52, 55, 58, 61, 64, 67, 70, 82, 85, 88], 1),
  ([2, 3, 7, 10, 13, 16, 19, 22, 25, 46, 49, 52, 55, 58, 61, 64, 67, 70, 82, 85, 88], 1),
  ([5, 6, 11, 14, 17, 18, 21, 24, 27, 30, 33, 36, 39, 42, 47, 50, 53, 59, 62, 65, 72, 75, 78, 83, 86, 89], 1),
  ([1, 6, 11, 14, 17, 20, 27, 30, 33, 36, 39, 42, 47, 50, 53, 54, 57, 60, 68, 71, 72, 75, 78, 83, 86, 89], 1),
  ([1, 5, 11, 14, 17, 23, 26, 27, 30, 33, 36, 39, 42, 47, 50, 53, 56, 63, 66, 69, 72, 75, 78, 83, 86, 89], 1),
  ([1, 5, 6, 10, 13, 16, 28, 31, 34, 37, 40, 43, 46, 49, 52, 73, 76, 79, 82, 85, 88], 1),
  ([1, 5, 6, 10, 13, 16, 28, 31, 34, 37, 40, 43, 46, 49, 52, 73, 76, 79, 82, 85, 88], 1)
]

def torusMod3Weights (v : Nat) : Nat :=
  if v < 9 then 6 else if v < 90 then 1 else 0

def torusMod3DualTree : IndepBoundTree :=
  .branch 0
    (.cover 1 [.tri 1 4 45 46, .tri 1 4 48 49, .tri 1 4 51 52, .tri 1 8 81 82, .tri 1 8 84 85, .tri 1 8 87 88, .tri 1 18 19 20, .tri 1 21 22 23, .tri 1 24 25 26, .tri 1 27 28 29, .tri 1 30 31 32, .tri 1 33 34 35, .tri 1 36 37 38, .tri 1 39 40 41, .tri 1 42 43 44, .tri 1 54 55 56, .tri 1 57 58 59, .tri 1 60 61 62, .tri 1 63 64 65, .tri 1 66 67 68, .tri 1 69 70 71, .tri 1 72 73 74, .tri 1 75 76 77, .tri 1 78 79 80, .edge 1 4 11, .edge 1 4 86, .edge 1 4 89, .edge 1 8 14, .edge 1 8 17, .edge 1 8 47])
    (.branch 4
      (.cover 1 [.tri 1 8 81 82, .tri 1 8 84 85, .tri 1 8 87 88, .tri 1 12 13 14, .tri 1 15 16 17, .tri 1 18 19 20, .tri 1 21 22 23, .tri 1 24 25 26, .tri 1 27 28 29, .tri 1 30 31 32, .tri 1 33 34 35, .tri 1 36 37 38, .tri 1 39 40 41, .tri 1 42 43 44, .tri 1 54 55 56, .tri 1 57 58 59, .tri 1 60 61 62, .tri 1 63 64 65, .tri 1 66 67 68, .tri 1 69 70 71, .tri 1 72 73 74, .tri 1 75 76 77, .tri 1 78 79 80, .edge 1 8 47, .edge 1 9 10, .singleton 2 8, .singleton 1 50, .singleton 1 53, .singleton 1 83])
      (.branch 8
        (.cover 1 [.tri 1 9 10 11, .tri 1 18 19 20, .tri 1 21 22 23, .tri 1 24 25 26, .tri 1 27 28 29, .tri 1 30 31 32, .tri 1 33 34 35, .tri 1 36 37 38, .tri 1 39 40 41, .tri 1 42 43 44, .tri 1 48 49 50, .tri 1 51 52 53, .tri 1 54 55 56, .tri 1 57 58 59, .tri 1 60 61 62, .tri 1 63 64 65, .tri 1 66 67 68, .tri 1 69 70 71, .tri 1 72 73 74, .tri 1 75 76 77, .tri 1 78 79 80, .edge 1 12 13, .edge 1 15 16, .edge 1 45 46, .singleton 1 83, .singleton 1 86, .singleton 1 89])
        (.branch 1
          (.cover 1 [.tri 1 5 54 55, .tri 1 5 57 58, .tri 1 5 60 61, .tri 1 6 63 64, .tri 1 6 66 67, .tri 1 6 69 70, .tri 1 9 10 11, .tri 1 12 13 14, .tri 1 15 16 17, .tri 1 27 28 29, .tri 1 30 31 32, .tri 1 33 34 35, .tri 1 36 37 38, .tri 1 39 40 41, .tri 1 42 43 44, .tri 1 45 46 47, .tri 1 48 49 50, .tri 1 51 52 53, .tri 1 72 73 74, .tri 1 75 76 77, .tri 1 78 79 80, .tri 1 81 82 83, .tri 1 84 85 86, .tri 1 87 88 89, .edge 1 5 20, .edge 1 5 68, .edge 1 5 71, .edge 1 6 23, .edge 1 6 26, .edge 1 6 56])
          (.branch 5
            (.cover 1 [.tri 1 6 63 64, .tri 1 6 66 67, .tri 1 6 69 70, .tri 1 9 10 11, .tri 1 12 13 14, .tri 1 15 16 17, .tri 1 21 22 23, .tri 1 24 25 26, .tri 1 27 28 29, .tri 1 30 31 32, .tri 1 33 34 35, .tri 1 36 37 38, .tri 1 39 40 41, .tri 1 42 43 44, .tri 1 45 46 47, .tri 1 48 49 50, .tri 1 51 52 53, .tri 1 72 73 74, .tri 1 75 76 77, .tri 1 78 79 80, .tri 1 81 82 83, .tri 1 84 85 86, .tri 1 87 88 89, .edge 1 6 56, .edge 1 18 19, .singleton 2 6, .singleton 1 59, .singleton 1 62, .singleton 1 65])
            (.branch 6
              (.cover 1 [.tri 1 9 10 11, .tri 1 12 13 14, .tri 1 15 16 17, .tri 1 18 19 20, .tri 1 27 28 29, .tri 1 30 31 32, .tri 1 33 34 35, .tri 1 36 37 38, .tri 1 39 40 41, .tri 1 42 43 44, .tri 1 45 46 47, .tri 1 48 49 50, .tri 1 51 52 53, .tri 1 57 58 59, .tri 1 60 61 62, .tri 1 72 73 74, .tri 1 75 76 77, .tri 1 78 79 80, .tri 1 81 82 83, .tri 1 84 85 86, .tri 1 87 88 89, .edge 1 21 22, .edge 1 24 25, .edge 1 54 55, .singleton 1 65, .singleton 1 68, .singleton 1 71])
              (.cover 1 [.tri 1 2 27 28, .tri 1 2 30 31, .tri 1 2 33 34, .tri 1 3 36 37, .tri 1 3 39 40, .tri 1 3 42 43, .tri 1 7 72 73, .tri 1 7 75 76, .tri 1 7 78 79, .tri 1 9 10 11, .tri 1 12 13 14, .tri 1 15 16 17, .tri 1 18 19 20, .tri 1 21 22 23, .tri 1 24 25 26, .tri 1 45 46 47, .tri 1 48 49 50, .tri 1 51 52 53, .tri 1 54 55 56, .tri 1 57 58 59, .tri 1 60 61 62, .tri 1 63 64 65, .tri 1 66 67 68, .tri 1 69 70 71, .tri 1 81 82 83, .tri 1 84 85 86, .tri 1 87 88 89, .edge 1 2 41, .edge 1 2 44, .edge 1 2 74, .edge 1 3 29, .edge 1 3 77, .edge 1 3 80, .edge 1 7 32, .edge 1 7 35, .edge 1 7 38]))))))

theorem check_torusMod3Primal :
    checkPrimalCert 90 (adjListBool torusMod3Nbrs) 4 torusMod3PrimalSets = true := by
  decide

theorem check_torusMod3Dual :
    checkIndepBound (adjListBool torusMod3Nbrs) torusMod3Weights (List.range 90) 36 torusMod3DualTree = true := by
  decide

/-- **Theorem 3.2(2):** Exact fractional chromatic number **`χ_f(𝒮_comb(T / 3T)) = 15 / 4`**. -/
theorem scomb_torus_mod3_chi_f_exact : HasFractionalChromaticNumber SCombTorusMod3 (15 / 4) := by
  refine hasFractionalChromaticNumber_of_primal_dual
    (fractionalColoringOfCert (G := SCombTorusMod3) (adjListBool torusMod3Nbrs) graphOfAdjList_adj
      4 torusMod3PrimalSets check_torusMod3Primal) ?_
    (fractionalCliqueOfTree (G := SCombTorusMod3) (adjListBool torusMod3Nbrs) graphOfAdjList_adj
      torusMod3Weights 36 (by decide) torusMod3DualTree check_torusMod3Dual) ?_
  · rw [fractionalColoringOfCert_totalWeight]
    have hnum : (torusMod3PrimalSets.map Prod.snd).sum = 15 := by decide
    rw [hnum]; norm_num
  · rw [fractionalCliqueOfTree_totalWeight]
    have hsum : (∑ v : Fin 90, torusMod3Weights v.val) = 135 := by
      rw [sum_fin_nat_eq_range]; decide
    rw [hsum]; norm_num

/-- **Clique-cutset `(k : b)`-gluing lemma (Scheinerman–Ullman 1997; amalgamation step for
vertex- and edge-glued trees of Moser spindles):** If `G` is finite, `b > 0`, and `G` is covered by two vertex subsets
`V₁, V₂` with no cross-edges between `V₁ \ V₂` and `V₂ \ V₁` whose shared cutset `K = V₁ ∩ V₂`
is an arbitrary clique (no cardinality restriction), and both `G[V₁]` and `G[V₂]` admit
`(k : b)`-colorings where each vertex receives `b` colors, then the proof constructs a glued
`(k : b)`-coloring across `K` and returns an explicit `FractionalColoring G` of total weight
`(k : ℚ) / (b : ℚ)`. -/
theorem clique_cutset_bfold_gluing {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {k b : ℕ} (hb : 0 < b)
    (V₁ V₂ : Finset V) (hcov : ∀ v : V, v ∈ V₁ ∨ v ∈ V₂)
    (hcut : ∀ u ∈ V₁, ∀ v ∈ V₂, G.Adj u v → u ∈ V₂ ∨ v ∈ V₁)
    (hK_clique : ∀ u ∈ V₁ ∩ V₂, ∀ v ∈ V₁ ∩ V₂, u ≠ v → G.Adj u v)
    (col₁ : V → Finset (Fin k)) (hcard₁ : ∀ v ∈ V₁, (col₁ v).card = b)
    (hdisj₁ : ∀ u ∈ V₁, ∀ v ∈ V₁, G.Adj u v → Disjoint (col₁ u) (col₁ v))
    (col₂ : V → Finset (Fin k)) (hcard₂ : ∀ v ∈ V₂, (col₂ v).card = b)
    (hdisj₂ : ∀ u ∈ V₂, ∀ v ∈ V₂, G.Adj u v → Disjoint (col₂ u) (col₂ v)) :
    ∃ fc : FractionalColoring G, fc.totalWeight = (k : ℚ) / (b : ℚ) := by
  classical
  -- On the clique `K = V₁ ∩ V₂`, `col₁` maps `K` to pairwise disjoint `b`-subsets of `Fin k`,
  -- and `col₂` likewise maps `K` to pairwise disjoint `b`-subsets of `Fin k`.
  -- Build a bijection `σ : Equiv.Perm (Fin k)` sending `col₂ v` to `col₁ v` for EVERY `v ∈ K`!
  let K := V₁ ∩ V₂
  have hdisjK1 : (K : Set V).PairwiseDisjoint col₁ := fun u hu v hv huv =>
    hdisj₁ u (mem_inter.mp hu).1 v (mem_inter.mp hv).1 (hK_clique u hu v hv huv)
  have hdisjK2 : (K : Set V).PairwiseDisjoint col₂ := fun u hu v hv huv =>
    hdisj₂ u (mem_inter.mp hu).2 v (mem_inter.mp hv).2 (hK_clique u hu v hv huv)
  -- Match each `v ∈ K` by an equivalence `e_v : col₂ v ≃ col₁ v`, combine on the disjoint unions
  -- `U₂ = K.biUnion col₂ ≃ K.biUnion col₁ = U₁`, and extend to the complement `U₂ᶜ ≃ U₁ᶜ`!
  let U₁ : Finset (Fin k) := K.biUnion col₁
  let U₂ : Finset (Fin k) := K.biUnion col₂
  have hU1_card : U₁.card = K.card * b := by
    rw [Finset.card_biUnion hdisjK1]
    have hsum : ∑ v ∈ K, (col₁ v).card = ∑ _v ∈ K, b :=
      Finset.sum_congr rfl fun v hv => hcard₁ v (mem_inter.mp hv).1
    rw [hsum, Finset.sum_const, smul_eq_mul]
  have hU2_card : U₂.card = K.card * b := by
    rw [Finset.card_biUnion hdisjK2]
    have hsum : ∑ v ∈ K, (col₂ v).card = ∑ _v ∈ K, b :=
      Finset.sum_congr rfl fun v hv => hcard₂ v (mem_inter.mp hv).2
    rw [hsum, Finset.sum_const, smul_eq_mul]
  -- Pick `e_v : {x // x ∈ col₂ v} ≃ {x // x ∈ col₁ v}` for each `v ∈ K`:
  have hex_ev : ∀ v ∈ K, Nonempty ({x : Fin k // x ∈ col₂ v} ≃ {x : Fin k // x ∈ col₁ v}) := by
    intro v hv
    refine ⟨Fintype.equivOfCardEq ?_⟩
    rw [Fintype.card_coe, Fintype.card_coe, hcard₂ v (mem_inter.mp hv).2, hcard₁ v (mem_inter.mp hv).1]
  let ev : ∀ v (hv : v ∈ K), {x : Fin k // x ∈ col₂ v} ≃ {x : Fin k // x ∈ col₁ v} :=
    fun v hv => Classical.choice (hex_ev v hv)
  -- Complement equivalence `{x // x ∉ U₂} ≃ {x // x ∉ U₁}`:
  have hex_comp : Nonempty ({x : Fin k // x ∉ U₂} ≃ {x : Fin k // x ∉ U₁}) := by
    refine ⟨Fintype.equivOfCardEq ?_⟩
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_compl, Fintype.card_coe, Fintype.card_coe,
      hU1_card, hU2_card]
  let ecomp := Classical.choice hex_comp
  -- Unique `v ∈ K` containing `x ∈ U₂`:
  have huniq2 : ∀ x ∈ U₂, ∃! v, v ∈ K ∧ x ∈ col₂ v := by
    intro x hx
    obtain ⟨v, hvK, hxv⟩ := mem_biUnion.mp hx
    refine ⟨v, ⟨hvK, hxv⟩, ?_⟩
    rintro w ⟨hwK, hxw⟩
    by_contra hne
    exact Finset.disjoint_left.mp (hdisjK2 hwK hvK hne) hxw hxv
  have huniq1 : ∀ x ∈ U₁, ∃! v, v ∈ K ∧ x ∈ col₁ v := by
    intro x hx
    obtain ⟨v, hvK, hxv⟩ := mem_biUnion.mp hx
    refine ⟨v, ⟨hvK, hxv⟩, ?_⟩
    rintro w ⟨hwK, hxw⟩
    by_contra hne
    exact Finset.disjoint_left.mp (hdisjK1 hwK hvK hne) hxw hxv
  let toF : Fin k → Fin k := fun x =>
    if hx : x ∈ U₂ then
      let v := Classical.choose (huniq2 x hx)
      have hv := (Classical.choose_spec (huniq2 x hx)).1
      (ev v hv.1 ⟨x, hv.2⟩).val
    else
      (ecomp ⟨x, hx⟩).val
  let invF : Fin k → Fin k := fun y =>
    if hy : y ∈ U₁ then
      let v := Classical.choose (huniq1 y hy)
      have hv := (Classical.choose_spec (huniq1 y hy)).1
      ((ev v hv.1).symm ⟨y, hv.2⟩).val
    else
      (ecomp.symm ⟨y, hy⟩).val
  have htoF_mem : ∀ v (hv : v ∈ K) (x : Fin k) (hx : x ∈ col₂ v),
      toF x = (ev v hv ⟨x, hx⟩).val := by
    intro v hv x hx
    have hxU : x ∈ U₂ := mem_biUnion.mpr ⟨v, hv, hx⟩
    simp only [toF, hxU, ↓reduceDIte]
    have hveq : Classical.choose (huniq2 x hxU) = v :=
      ((Classical.choose_spec (huniq2 x hxU)).2 v ⟨hv, hx⟩).symm
    subst hveq
    rfl
  have hinvF_mem : ∀ v (hv : v ∈ K) (y : Fin k) (hy : y ∈ col₁ v),
      invF y = ((ev v hv).symm ⟨y, hy⟩).val := by
    intro v hv y hy
    have hyU : y ∈ U₁ := mem_biUnion.mpr ⟨v, hv, hy⟩
    simp only [invF, hyU, ↓reduceDIte]
    have hveq : Classical.choose (huniq1 y hyU) = v :=
      ((Classical.choose_spec (huniq1 y hyU)).2 v ⟨hv, hy⟩).symm
    subst hveq
    rfl
  let σ : Equiv.Perm (Fin k) := {
    toFun := toF
    invFun := invF
    left_inv := fun x => by
      by_cases hx : x ∈ U₂
      · obtain ⟨v, hvK, hxv⟩ := mem_biUnion.mp hx
        rw [htoF_mem v hvK x hxv]
        have hy1 : (ev v hvK ⟨x, hxv⟩).val ∈ col₁ v := (ev v hvK ⟨x, hxv⟩).2
        rw [hinvF_mem v hvK _ hy1]
        simp
      · simp only [toF, hx, ↓reduceDIte]
        have hy : (ecomp ⟨x, hx⟩).val ∉ U₁ := (ecomp ⟨x, hx⟩).2
        simp only [invF, hy, ↓reduceDIte, Subtype.coe_eta, Equiv.symm_apply_apply]
    right_inv := fun y => by
      by_cases hy : y ∈ U₁
      · obtain ⟨v, hvK, hyv⟩ := mem_biUnion.mp hy
        rw [hinvF_mem v hvK y hyv]
        have hx2 : ((ev v hvK).symm ⟨y, hyv⟩).val ∈ col₂ v := ((ev v hvK).symm ⟨y, hyv⟩).2
        rw [htoF_mem v hvK _ hx2]
        simp
      · simp only [invF, hy, ↓reduceDIte]
        have hx : (ecomp.symm ⟨y, hy⟩).val ∉ U₂ := (ecomp.symm ⟨y, hy⟩).2
        simp only [toF, hx, ↓reduceDIte, Subtype.coe_eta, Equiv.apply_symm_apply]
  }
  have hσ_agree : ∀ v ∈ K, (col₂ v).image σ = col₁ v := by
    intro v hv
    ext y
    simp only [mem_image]
    constructor
    · rintro ⟨x, hx, rfl⟩
      change toF x ∈ col₁ v
      rw [htoF_mem v hv x hx]
      exact (ev v hv ⟨x, hx⟩).2
    · intro hy
      refine ⟨((ev v hv).symm ⟨y, hy⟩).val, ((ev v hv).symm ⟨y, hy⟩).2, ?_⟩
      change toF ((ev v hv).symm ⟨y, hy⟩).val = y
      rw [htoF_mem v hv _ ((ev v hv).symm ⟨y, hy⟩).2]
      simp
  let col : V → Finset (Fin k) := fun v => if v ∈ V₁ then col₁ v else (col₂ v).image σ
  have hcol_V2 : ∀ v ∈ V₂, col v = (col₂ v).image σ := by
    intro v hv2
    by_cases hv1 : v ∈ V₁
    · simp only [col, hv1, ↓reduceIte]
      exact (hσ_agree v (mem_inter.mpr ⟨hv1, hv2⟩)).symm
    · simp only [col, hv1, ↓reduceIte]
  have hdisj_img : ∀ s t : Finset (Fin k), Disjoint s t → Disjoint (s.image σ) (t.image σ) := by
    intro s t hst
    rw [Finset.disjoint_left]
    intro y hy1 hy2
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hy1
    obtain ⟨b, hb, hab⟩ := Finset.mem_image.mp hy2
    exact Finset.disjoint_left.mp hst ha (σ.injective hab ▸ hb)
  refine ⟨FractionalColoring.ofBfoldColoring hb col ?_ ?_,
    FractionalColoring.ofBfoldColoring_totalWeight hb col _ _⟩
  · intro v
    by_cases hv1 : v ∈ V₁
    · simp only [col, hv1, ↓reduceIte, hcard₁ v hv1]; exact le_rfl
    · have hv2 : v ∈ V₂ := (hcov v).resolve_left hv1
      rw [hcol_V2 v hv2, Finset.card_image_of_injective _ σ.injective, hcard₂ v hv2]
  · intro u v hadj
    rcases hcov u with hu1 | hu2 <;> rcases hcov v with hv1 | hv2
    · simp only [col, hu1, hv1, ↓reduceIte]; exact hdisj₁ u hu1 v hv1 hadj
    · rcases hcut u hu1 v hv2 hadj with hu2 | hv1
      · rw [hcol_V2 u hu2, hcol_V2 v hv2]
        exact hdisj_img _ _ (hdisj₂ u hu2 v hv2 hadj)
      · simp only [col, hu1, hv1, ↓reduceIte]; exact hdisj₁ u hu1 v hv1 hadj
    · rcases hcut v hv1 u hu2 hadj.symm with hv2 | hu1
      · rw [hcol_V2 u hu2, hcol_V2 v hv2]
        exact hdisj_img _ _ (hdisj₂ u hu2 v hv2 hadj)
      · simp only [col, hu1, hv1, ↓reduceIte]; exact hdisj₁ u hu1 v hv1 hadj
    · rw [hcol_V2 u hu2, hcol_V2 v hv2]
      exact hdisj_img _ _ (hdisj₂ u hu2 v hv2 hadj)

end CombinatorialSpindleCollapse

end HadwigerNelson
