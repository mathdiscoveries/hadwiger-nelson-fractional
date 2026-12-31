# `HadwigerNelson` (Lean 4 Fractional Hadwiger–Nelson Library)

Standalone pure-kernel Lean 4.35 formalization (with Mathlib `v4.35.0`; `0 sorry` in `Solution.lean`
and library proofs — `../Challenge.lean` intentionally holds `71` specification
`sorry` placeholders per the Palomar Challenge/Solution convention — `0 admit`, `0 native_decide`,
`0` custom axioms, within the allowed standard Lean axiom set `{propext, Classical.choice, Quot.sound}`)
of the fractional chromatic number theorems, compact induced planar unit-distance witnesses,
finite-field residue bounds, and combinatorial spindle/torus collapse barriers for the fractional
Hadwiger–Nelson problem.

Generated and checked by AI systems. **No human mathematician has yet refereed the proof.**

---

## Coverage Summary

- **Palomar Comparator surface:** **71 compared theorems** exposed verbatim in `../Challenge.lean`,
  re-exported by `../Solution.lean`, and listed in `../comparator.json`, built on **75 frozen pure
  term-mode public definitions** (`0 by` in term-mode definition bodies; the 71 theorem
  specifications in `../Challenge.lean` intentionally use `by sorry`).
- **Axiom & Sanity audit (`Verify.lean`, `Sanity.lean`):** **1,155** `#print axioms`-verified declarations
  (`71` compared theorems + `185` named Sanity theorems: `39` hypothesis-satisfiability witnesses,
  one for each of the `39` binder-bearing compared theorems, of which `receipt.json` requires and matches `36`
  (`nonvacuous_witnesses`) and lists the other `3` theorems as `inapplicable`, + `146` affirmative and negative definition
  tests exercising the `75` frozen Palomar specification definitions + `899` supporting public library declarations, including
  the `2` retained constant-arithmetic helper lemmas `fractional_hierarchy_and_gains_extended` and
  `torus_m9_ub_eq`; non-theorem definitions are not individually queried by `#print axioms`).
- **Source digest & build status** (local pure-kernel Lean 4.35 build, `Sanity.lean`, and `Verify.lean` `#print axioms` checks passed; no completed Palomar Comparator execution report is pinned in this repository, and Palomar Comparator verification is performed through the Palomar submission pipeline):
  - Current `sources_sha256` and per-file digests are recorded in shipped `HadwigerNelson/receipt.json` (and mapped in `READER_CHECKSUMS.json` for exported reader copies).
  - Historical pre-export `packet_sha256`: `c142b88198bd1d91e8f1018041bea374d4c8ec81966c22f9bab0b6a636496186` (archived outside this standalone export at `https://mathdiscoveries.org/results/hadwiger-nelson-fractional`)
- **Trust boundary:** Two external-literature companion-paper items remain outside pure-kernel Lean 4
  and are documented in the companion claim ledger at `https://mathdiscoveries.org/results/hadwiger-nelson-fractional`:
  (1) unconditional `χ_f < 4` for `n ≤ 11` planar UDGs (requiring Pritikin 1998 `v₅ ≥ 13` and
  finite rational LP strong duality); and (2) the infinite prime tail `p ≥ 43` with `p ≡ 3 (mod 4)`
  via Weil's 1948 bound on the nontrivial Kloosterman terms in the nonconstant eigenmodes (handling
  the constant mode separately). Former barriers `E1` (exhaustive `n = 8, 9` `{K₄, K₂,₃, W₅}`-free
  census giving `Φ(8), Φ(9) ≤ 7/2` and `n* ≥ 10`, `C73`), `E4` (exact `α(Q_d) = 98` and
  `χ_f(Q_d) = 7/2` across all `8` mod-49 order-`7` quotients, `C70`), the finite `UD(𝔽₁₁²)`
  certificate (exact `α = 28` and `χ_f = 121/28 > 4`, `C71`), and `E5` (torus quotients
  `m = 4, 5, 6 ∣ m`, odd multiples of `3`) are closed in `BarrierClosures.lean`, `UD11Cert.lean`,
  `UD11Exact.lean`, `E1CertCore.lean`–`E1CertClass.lean`, and `E1Census.lean`.

---

## Module Structure (31 `.lean` Files, 26,547 Lines)

| File | Lines | Role |
|---|---:|---|
| [`../Challenge.lean`](../Challenge.lean) | 780 | Standalone Palomar Challenge specification (`75` term-mode public definitions, `71` compared theorems with intentional `by sorry` specification placeholders) |
| [`../Solution.lean`](../Solution.lean) | 16 | Palomar Solution re-exporting `HadwigerNelson` |
| [`../HadwigerNelson.lean`](../HadwigerNelson.lean) | 43 | Root module importing all library, bridge, and sanity modules |
| [`Basic.lean`](Basic.lean) | 1,339 | `FractionalColoring`, `FractionalClique`, weak LP duality, Lemma 4 (C04) (`deg ≤ 2` deletion), coset lift, unit-distance embeddings, and pure-kernel primal/dual checkers |
| [`FiniteFieldUD19.lean`](FiniteFieldUD19.lean) | 1,165 | `UD(𝔽₇²)` exact `χ_f = 7/2` (proved via a `55`-leaf dual tree) and `SO₂(𝔽₁₉)` Cauchy–Schwarz proof of `α(UD(𝔽₁₉²)) ≤ 99`, `χ_f ≥ 361/99 > 7/2` |
| [`AlgebraicUnitGraphs.lean`](AlgebraicUnitGraphs.lean) | 1,930 | `QuadExt D`, `BiquadK = ℚ(√3, √11)`, `BiquadZ ↪ ℝ²`, global `p`-adic valuation-coset colorings (`ℚ²`, `ℚ(√33)²`, `ℚ(√3)²`, `K²`), split-heptadic map from the coefficient plane over `ℚ[X]/(X² - d)` into `UD(𝔽₇²)` when `7 ∣ t² - d` and `7 ∤ t`, giving `χ_f ≤ 7/2` for finite graphs placed injectively there with formal squared distance 1 on every edge (real quadratic plane `ℚ(√d)²` for positive nonsquare `d`), unit `C₅ ⊂ ℚ(√11)²`, and benchmarks (`K₃`, `M₇`, `G₁₀`, `GeomM2`, `MRVZ G₂₇`) |
| [`FractionalCertificates.lean`](FractionalCertificates.lean) | 2,442 | Induced embeddings in `ℚ(√3, √11)² ↪ ℝ²` and pure-kernel primal-dual certificates for `G₂₆` (`39/11`), full inward `G_{FU,57}` (`311/86`), and outward `G_{FU,57}^{out}` (`32/9`). The two smaller inward layers omit unit edges and have exact values `7/2` and `32/9` |
| [`ExtremalBarriers.lean`](ExtremalBarriers.lean) | 3,190 | Planar `{K₄, K₂,₃, W₅}`-freeness, upper bounds `≤ 3` (`n ≤ 6`) and `≤ 7/2` (`n = 7`) over `ℝ²`, `G₈*`/`G₉*` exact `χ_f` & non-embeddability, Two-Circle obstruction (for a finite induced planar UDG with a proper 4-coloring, dual weight 4 forces `≥ 3` positive-weight vertices per color; `n ≤ 11` dual `< 4` under a 4-colored induced completion), `χ_f(M^(m)) = 7/2` (`m ≥ 1`), for a finite lattice core with every cap joining a diamond-step pair `𝒮_comb(H)` admits weight `7/2` (optimal `7/2` if one such capped pair and two core vertices realize all five unit edges of a diamond), fully capped mod-3 torus `15/4`, and clique-cutset `(k:b)`-fold gluing for finite graphs with `b > 0` when two vertex sets cover the graph, meet in a clique and have no edges between their exclusive parts |
| [`FiniteFieldPrimes.lean`](FiniteFieldPrimes.lean) | 1,861 | Pure-kernel `UD(𝔽₃²)` (`3`), `SO₂(𝔽_p)` Cauchy–Schwarz bounds for `UD(𝔽₁₁²)` (`α ≤ 34`, 28-vertex witness), `UD(𝔽₂₃²)` (`α ≤ 131`, `> 4`), `UD(𝔽₃₁²)` (`α ≤ 240`, `> 4`), and arithmetic Weil–Hoffman threshold `4 < 1 + (p + 1) / (2√p)` (`p ≥ 34`) |
| [`CompactExtensions.lean`](CompactExtensions.lean) | 1,763 | Pure-kernel induced embeddings in `ℚ(√3, √11)² ↪ ℝ²` and exact primal-dual certificates for `G₂₃` (`25/7`) and `G_{AS29,69}` (`202/55`), plus the extended strict rational hierarchy |
| [`SpindleTreeTorus.lean`](SpindleTreeTorus.lean) | 550 | Inductive spindle-cap extension invariant (`|col(a) ∩ col(d)| = 1`), base triangular-lattice `(7:2)`-coloring, `6 ∣ m` all-diamond torus upper bound `≤ 7/2`, odd-grid independence, and pure rational bounds for `(7m² + 18m - 9) / (2m² + 4m - 2)` (`m ≥ 9`, `180/49` at `m = 9`) |
| [`BarrierClosures.lean`](BarrierClosures.lean) | 2,877 | Odd-multiple-of-3 all-diamond fractional coloring of weight `(7m² + 18m - 9) / (2m² + 4m - 2)` (proof constructs an `(m² + 3)`-set `G_m`-mix), `m ≥ 3` one-diamond-cap lower bound `≥ 7/2`, `UD(𝔽₁₉²)` 76-vertex witness & weight-`19/4` coloring, complete mod-49 8-quotient classification and exact `α(Q_d) = 98`, `χ_f(Q_d) = 7/2` across all `8` directions (`C66`–`C67`, `C70`), and exact `T/5T` (`25/7`, all-diamond caps) and `T/4T` (`4`, universal even 4-coloring for arbitrary caps) |
| [`UD11Cert.lean`](UD11Cert.lean) | 1,316 | Zero-Mathlib (`Init`-only) pure-kernel `148`-leaf (`287`-node) Moser+triangle branch-and-bound certificate across all `9` nonzero non-unit `SO₂(𝔽₁₁)` norm shells (`50` chunks checked by `rfl` and `48` merges using branch lemmas with local checks by `rfl`) |
| [`UD11Exact.lean`](UD11Exact.lean) | 829 | Soundness of `UD11Cert`, `SO₂(𝔽₁₁)` shell rotation & `x ↦ -x` reflection symmetry breaking proving `α(UD(𝔽₁₁²)) ≤ 28`, `121`-translate primal coloring, and compared theorem `C71` (`α = 28`, `χ_f = 121/28 > 4`) |
| [`E1CertCore.lean`](E1CertCore.lean) | 294 | Zero-Mathlib (`Init`-only) `Rows9`, `Perm9`, `RepTree`, `AugCert`, `ClassCert`, and kernel-reducible bitmask/certificate checkers for the `n ≤ 9` planar UDG census |
| [`E1CertReps.lean`](E1CertReps.lean) | 159 | Zero-Mathlib balanced `RepTree Rows9` tables for the `1,323` degree-filtered canonical `{K₄, K₂,₃, W₅}`-free representatives across `n = 1..9` (unfiltered `n ≤ 6`; `δ ≥ 1` at `n = 7`; `δ ≥ 2` at `n = 8`; `δ ≥ 3` at `n = 9`), `g8StarRows`, `g9StarRows`, and kernel `rfl` validity checks |
| [`E1CertSmall.lean`](E1CertSmall.lean) | 68 | Zero-Mathlib `AugCert` shards for orders `n = 2..6` (`42` parents) |
| [`E1CertN7.lean`](E1CertN7.lean) | 104 | Zero-Mathlib `AugCert` shard for `6 → 7` (`86` parents, `δ ≥ 1`) |
| [`E1CertN8A.lean`](E1CertN8A.lean)–[`E1CertN8C.lean`](E1CertN8C.lean) | 300 | Three zero-Mathlib `AugCert` shards (`116`, `110`, `74` lines) for `7 → 8` (`262` parents, `δ ≥ 2`) |
| [`E1CertN9A.lean`](E1CertN9A.lean)–[`E1CertN9D.lean`](E1CertN9D.lean) | 368 | Four zero-Mathlib `AugCert` shards (`116`, `104`, `74`, `74` lines) for `8 → 9` (`602` parents, `δ ≥ 3`) |
| [`E1CertClass.lean`](E1CertClass.lean) | 191 | Zero-Mathlib `ClassCert` shard classifying all `602` (`n = 8`, `δ ≥ 2`) and `331` (`n = 9`, `δ ≥ 3`) degree-filtered canonical representatives via `deg < 3`, proper 3-colorings, `98` rational primal covers `≤ 7/2`, and `G₈*`/`G₉*` isomorphisms |
| [`E1Census.lean`](E1Census.lean) | 1,966 | Soundness of `AugCert`/`ClassCert`, complete `n = 1..9` enumeration induction, and compared theorems `C72` (`golomb10_indepNum_eq_4`) and `C73` (`planar_udg_chi_f_le_seven_halves_of_le_nine`) |
| [`PalomarDefs.lean`](PalomarDefs.lean) | 144 | Tactic-free public specification wrappers matching `Challenge.lean` (`75` public definitions) |
| [`PalomarBridge.lean`](PalomarBridge.lean) | 704 | Definitional bridges connecting library theorems to the compared Palomar spec signatures |
| [`Sanity.lean`](Sanity.lean) | 889 | `185` kernel-checked named Sanity theorems (`39` hypothesis-satisfiability witnesses + `146` affirmative/negative definition tests) |
| [`Verify.lean`](Verify.lean) | 1,259 | `#check @...` (71 compared theorems and two supporting lemmas) and `#print axioms ...` audit of `1,155` queried declarations (`71` compared + `185` Sanity + `899` supporting public library declarations; non-theorem definitions not individually queried) |

---

## Attribution Fences

- **Subfield valuation-coset colorings:** Woodall (1973) for `ℚ²`; Fischer (1990, 1994) for `ℚ(√33)²`, `ℚ(√3)²`, and `ℚ(√3, √11)²`.
- **Split-heptadic `χ_f ≤ 7/2` for finite graphs with an injective unit-edge-preserving placement over `ℚ[X]/(X² - d)` when `7 ∣ t² - d` and `7 ∤ t` (`ℚ(√d)²` for positive nonsquare `d`):** Prior work in `kooshi/hadwiger-nelson` (Sept 2026) and independently by S. Galán (`decalion89/chromatic-number-of-the-plane`, note `notes/circular_planes.md` of 4 October 2026 in the repository; archived releases: Zenodo `10.5281/zenodo.22976635`); formalized in Lean 4 via Mathlib `Padic` / `PadicInt` Hensel lifting (`C15` map over `ℚ[X]/(X² - d)` + `C16`–`C17` finite-graph pullback, giving the real quadratic plane `ℚ(√d)²` when `d` is positive nonsquare, including `d = 11`).
- **57-vertex graph `G_{FU,57}`:** Inward-hinge geometry and `32/9` lower bound due to Fisher & Ullman, published in Scheinerman & Ullman (1997) according to Cranston & Rabern (arXiv:1501.01647); this package proves the exact 3-layer ablation `7/2 → 32/9 → 311/86` and outward-hinge dichotomy `32/9`.
- **27-vertex Moser-lattice graph `G₂₇`:** Point configuration originates in Matolcsi–Ruzsa–Varga–Zsámboki (`arXiv:2311.10069`, establishing geometric `χ_{gf}(G₂₇) = 4`), with background geometric 4-colorings of the surrounding Moser lattice due to Á. Dúcz (`arXiv:2606.12325`); this package reuses the 27-point configuration to certify its induced embedding in `ℚ(√3, √11)²` (`C10`) and contrasting ordinary `χ(G₂₇) = χ_f(G₂₇) = 3` (`C11`).
- **Clique-cutset gluing (`clique_cutset_bfold_gluing`):** C62 extends the clique-amalgamation principle of Scheinerman & Ullman (1997) to two `(k:b)`-fold colorings with `b > 0` on two induced subgraphs covering a finite graph, with clique intersection and no edge between the exclusive parts.
