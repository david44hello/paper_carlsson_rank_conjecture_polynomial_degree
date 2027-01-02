# What to read — `ChernPoly` (Lean 4 formalization, version 1)

This guide explains the structure, verification runs, and exact scope of the Lean 4.37.1 formalization accompanying version 1 of *Carlsson's (1986) Rank Conjecture Holds in Polynomial-Degree Bounded-Norm Cases* ([doi:10.5281/zenodo.25835152](https://doi.org/10.5281/zenodo.25835152)).

Theorem numbers follow version 1 of the paper.

The comments above the compared theorems summarize their hypotheses, and the Lean statement below each comment is authoritative (in particular, `two_deg_sharp_divisibility` and `twoblock_both_ends_width` assume `m % 2 = 1`, and `hier_elim_general_cases` assumes `1 ≤ a₁ ≤ t - c`, `a₁ + c - 1 ≤ β_max ≤ min(a₁ + a₂, t)`, `a₂ ≤ β_max`, and `s₂ ≤ a₁^2/4 + a₂^2/4`). All other comments of the library, also those at the head of a file, are short descriptions. They do not always repeat each hypothesis. What is proved is the Lean statement below the comment.

## Scope summary

- **26 compared declarations** (in [RegistryChallenge.lean](RegistryChallenge.lean) and [comparator.json](comparator.json)) across 16 claim rows covering all 15 numbered environments (Sections 2–7) of version 1 of the paper:
  - **Proved in full (verbatim):** **Lemma 5.3 (`porteous:det`)** (`porteous_det_exact_rat` and `porteous_det_complete`).
  - **Algebraic, linear-algebraic, and combinatorial cores proved (partial relative to full geometric/topological statements):** **Theorem 2.1**, **Theorem 3.1**, **Theorem 3.2**, **Corollary 3.3**, **Theorem 4.1**, **Theorem 4.2**, **Corollary 4.3**, **Proposition 4.4**, **Proposition 5.1**, **Theorem 5.2**, **Theorem 5.4**, **Theorem 6.1**, **Theorem 6.2**, **Remark 6.3**, and **Theorem 7.1**.
- **Zero custom axioms:** all 26 compared proofs and all supporting modules use only Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`). Every compared theorem's hypotheses are stated explicitly in [RegistryChallenge.lean](RegistryChallenge.lean).
- **Explicitly out of scope:** scheme-theoretic Chow localization `CH^k(P(V)_K)/p -> CH^k(Omega_0)/p` (Stacks Project Tag 02RX), smooth quasi-projective vector bundles and geometric Chow rings `CH^j(Omega)`, global bundle morphisms on `Omega_2`, Fulton localized Porteous and top-Chern pushforwards, Borel spectral sequences of free `(ℤ/p)^h`-CW complexes, and the topological Carlsson rank conclusions (`dim_k M >= 2^h`). These boundaries are recorded explicitly on every `PARTIAL` row of [CLAIM_MAP.tsv](CLAIM_MAP.tsv).

## Module-by-module reading guide

1. **`ChernPoly/Defs.lean`** — Single source of truth for all definitions referenced by the 26 compared declarations (with pure term-mode definitions throughout).

2. **`ChernPoly/PolyDimension.lean`**, **`ChernPoly/UniversalDeriv.lean`**, **`ChernPoly/ModPChow.lean`**, and **`ChernPoly/UniversalModPChow.lean`** — Full unconditional commutative-algebraic engine of **Theorem 2.1 (`nilp:modp`)**:
   - Adapted from the signed Lean 4.37.1 formalization of the companion paper *Arbitrary-Width and Norm-Free Cases of Carlsson's (1986) Rank Conjecture Hold* ([doi:10.5281/zenodo.25840840](https://doi.org/10.5281/zenodo.25840840)) and extended in `UniversalModPChow.lean` with `nilp_modp_ideal_and_length` for arbitrary homogeneous ideals `I` with `universalPolyP ∈ sqrt(I)` and minimal primes `P ∈ I.minimalPrimes`.
   - Concrete non-prime homogeneous ideal witness: `nilp_modp_ideal_witness` (`p = 3`, `I = ((P_y|_V)^2)`, `F_i = X_i^2`).

3. **`ChernPoly/FqXYChern.lean`** — **Theorem 3.1 (`fqxy:chern`)**, **Corollary 3.3 (`two:deg:sharp`)**, **Theorem 4.1 (`width4:alln`)**, and **Proposition 4.4(c)**:
   - Whitney sum factorization in `𝔽_q[X, Y]` (`homogChernPoly_mul_of_whitney`), filtration induction (`homogChernPoly_filtration`), UFD root-matching obstruction (`fqxy_chern_obstruction`), constant-twist radical divisibility (`fqxy_chern_constant_twist`), sharp two-degree divisibility (`two_deg_sharp_divisibility`), width-`4n` core (`width4_alln_chern_core`), and four-term twist prime divisibility (`four_term_twist_prime_dvd`).
   - Concrete witnesses: `fqxy_chern_witness`, `two_deg_sharp_witness`.

4. **`ChernPoly/CyclicComplex.lean`** — **Proposition 5.1 (`jump:phi`)**, **Theorem 3.2(c) (`delta:zero`)**, **Theorem 4.2 (`three:deg`)**, **Corollary 4.3 (`width5:arbb`)**, and **Proposition 4.4(b)–(c)**:
   - Coordinate-free linear algebra over `A_u = κ[t]/(t^p)` (`CyclicFree κ p r`, `cyclicT`), proving `jump_phi_pointwise_rank`, `delta_zero_pointwise_rank_le`, `three_deg_pointwise_impossible`, `width5_arbb_threshold_arithmetic`, `sparse_four_interior_gap_impossible`, and `four_term_euler_symmetry`.
   - Concrete witness: `jump_phi_pointwise_witness`.

5. **`ChernPoly/PorteousDet.lean`** — **Lemma 5.3 (`porteous:det`, full verbatim proof)** and **Theorem 5.4 (`porteous:sum`)**:
   - Pascal column-addition sweeps, monic falling-factorial Vandermonde factorization over `ℚ`, exact closed product (`porteous_det_exact_rat`), cleared integer identity, strict positivity, and `v = a_1` case (`porteous_det_complete`); exact `p`-scaling determinant (`porteous_scaled_det`) and universal `p`-independent threshold obstruction (`porteous_sum_obstruction`).
   - Concrete witness: `porteous_det_witness`.

6. **`ChernPoly/HierBounds.lean`** — **Theorem 5.2 (`strict:en`)**, **Theorem 6.1 (`j0:chern`)**, **Theorem 6.2 (`hier:elim`)**, and **Remark 6.3 (`hier:compare`)**:
   - Strict Eagon–Northcott Picard contradiction (`strict_en_picard_contradiction`), exact truncated negative-binomial polynomial identity (`j0_chern_negbinom_identity`), localized top-Chern pushforward bounds (`j0_chern_bounds`), all three hierarchical elimination cases (`hier_elim_general_cases`), exact linear-in-`p` `m = 1` specialization (`hier_elim_linear_m1`), and exact numerical evaluation at `B = 6, p = 11` (`hier_compare_B6_p11`).
   - Concrete witness: `j0_chern_witness`.

7. **`ChernPoly/TwoBlockProp.lean`** — **Theorem 7.1 (`twoblock:prop`)**:
   - Unconditional even-step (`twoblock_even_step_elim`) and odd-step (`twoblock_odd_step_elim`) four-branch divisibility elimination without `p ∤ d_0`, two-ended meeting bound (`twoblock_both_ends_width`), and `L = 1` width-`8n` specialization (`twoblock_width_8n_L1`).
   - Concrete `p ∣ d_0` witness: `twoblock_prop_pdiv_witness` (`p = 3`, `n = 17`, `d_0 = 9`, `L = 1`).

## Verification runs and commands

All seven kernel runs passed on the frozen package (Lean 4.37.1, commit `6be762c4573d467cf3159beda61a8e74cc269a36`):
1. **Lean 4.37.1 (`./scripts/check.sh`):** verifies `FROZEN_STATEMENTS_SHA256SUMS`, scans all Lean sources for forbidden constructs, builds `ChernPoly`, `RegistrySolution`, and `RegistryChallenge`, checks `PrintAxioms.lean`, and verifies `AUDIT.md` matches the kernel axiom reports (all 26 compared declarations use only `propext`, `Classical.choice`, and `Quot.sound`).
2. **Module replay (`leanchecker` and `leanchecker-paranoid`):** both accepted `ChernPoly` and `RegistrySolution`.
3. **Standard Comparator (`lake --no-cache comparator --config=comparator.json`):** matched all 26 compared declarations in `RegistrySolution` against their standalone statements in `RegistryChallenge` (`Your solution is okay!`) using Lean's default kernel and bundled NanoDa (`nanoda_bin 0.4.31`).
4. **Bounded seven-kernel paranoid Comparator run:** accepted the exported solution (`40,192` exported records) across all seven kernel runs:
   - `con-leche --jobs=4` (`40,192` records, `0.40 GiB` peak RSS, `13.2s`)
   - `con-ron --jobs=4` (`40,192` records)
   - `lean4lean --import` (`40,189` declarations)
   - `leanchecker-paranoid --from-export`
   - bundled `nanoda_bin` (`0.4.31`)
   - standalone `nanoda_bin` (`0.4.32`)
   - Lean 4.37.1 default kernel

```sh
./scripts/check.sh
export PATH="$(lean --print-prefix)/bin:$PATH"
lake --no-cache comparator --config=comparator.json
```
