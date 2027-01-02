<!-- LIVE-LINKS-START -->
**Lean 4, bundled NanoDa, standalone NanoDa, con-leche, con-ron, lean4lean, leanchecker-paranoid, and Comparator checked all 26 compared declarations (all seven kernel runs passed).**

**Partial formalization.** Of the 16 claim rows in [CLAIM_MAP.tsv](CLAIM_MAP.tsv) covering all 15 numbered environments (Sections 2–7) of version 1 of the paper, this package proves **Lemma 5.3** (`porteous:det`, Pascal–Vandermonde Porteous determinant) in full and proves the complete commutative-algebraic, Frobenius-derivation, homogeneous `𝔽_q[X, Y]` Chern-polynomial, pointwise minimal free `A_u = κ[t]/(t^p)`-complex, `p`-scaled Porteous, negative-binomial pushforward, hierarchical bound, and unconditional two-block divisibility engines underlying **Theorems 2.1, 3.1, 3.2, 4.1, 4.2, 5.2, 5.4, 6.1, 6.2, 7.1**, **Corollaries 3.3, 4.3**, **Propositions 4.4, 5.1**, and **Remark 6.3**. Scheme-theoretic Chow localization (`Stacks Project Tag 02RX`), smooth quasi-projective Chern classes, global bundle morphisms on `Ω_2`, Fulton localized Porteous and top-Chern pushforwards, Borel spectral sequences, and the topological Carlsson rank conclusions (`dim_k M ≥ 2^h`) are outside the scope of this package.

All 26 compared proofs use only Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`) and declare zero custom axioms; all hypotheses of each compared theorem are stated explicitly in [RegistryChallenge.lean](RegistryChallenge.lean).

| Check | What it tells the reader | Result |
| --- | --- | --- |
| Lean 4 | Lean 4.37.1 verified all 26 compared proofs and their supporting modules. | Passed |
| Bundled NanoDa | Independent kernel checker (`nanoda_bin 0.4.31`) accepted the exported solution. | Passed |
| Standalone NanoDa | Standalone kernel checker (`nanoda_bin 0.4.32`) accepted the exported solution (40,192 exported records, no typechecker errors). | Passed |
| Additional kernels | `con-leche`, `con-ron` (40,192 records each), `lean4lean` (40,189 declarations), and `leanchecker-paranoid` all accepted the exported solution. | Passed |
| Comparator | All 26 compared theorems match their standalone Lean statements in `RegistryChallenge.lean`. | Passed |

Blog & proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_carlsson_rank_conjecture_polynomial_degree/
<!-- LIVE-LINKS-END -->

# Algebraic, Chern-polynomial, and Porteous foundations for polynomial-degree bounded-norm cases of Carlsson's rank conjecture

Dave Goel · The paper's link is on the [front page of this repository](https://github.com/david44hello/paper_carlsson_rank_conjecture_polynomial_degree).

The [claim map](CLAIM_MAP.tsv) tracks all 16 claim rows across Sections 2–7 of version 1 of the paper (1 full verbatim proof of Lemma 5.3 and 15 partial rows formalizing the algebraic, linear-algebraic, and combinatorial cores of the remaining 14 numbered environments).

Theorem numbers as in version 1 of the paper.

## Formalized and compared results (26 declarations across Sections 2–7)

### Section 2 · Theorem 2.1 (`nilp:modp`) — Unconditional mod-`p` universal Frobenius-root nilpotency and Artinian local length

- `ChernPoly.nilp_modp_ideal_and_length`: over any perfect field `k` of prime characteristic `p` (without requiring `p ∤ d_0`), given homogeneous forms `F_0, …, F_{N-1} ∈ k[u_0, …, u_{h-1}]` of degree `d_0 ≥ 1` generating an ideal of height `≥ r`, a prime `p_Z ⊂ k[T_0, …, T_{N-1}]` of height `c`, `K = Frac(k[T] / p_Z)`, a codimension-`s` subspace `V ⊆ K^h` (`e + s = h`) with basis `b`, any homogeneous ideal `I ⊂ K[ξ_0, …, ξ_{e-1}]` with `universalPolyP ∈ sqrt(I)`, and any minimal prime `P ∈ I.minimalPrimes` with `P.height < r - c - s`, proves unconditionally for `φ = MvPolynomial.map (frobenius K p)` and `Q_2 = sqrt(P.map φ)` that:
  1. `Q_2` is prime with `Q_2.comap φ = P`, `Q_2.height = P.height`, and `universalPolyQ ∈ Q_2`;
  2. `(universalPolyQ)^M ∉ (I.map φ) R_{0, Q_2}` for every `1 ≤ M ≤ p - 1` (Part a);
  3. in `A = R_{0, Q_2} / (P.map φ) R_{0, Q_2}`, `p ≤ Module.length A A < ⊤` and `p ∣ (Module.length A A).toNat` (Part b).

The scheme-theoretic Chow localization isomorphism `CH^k(P(V)_K)/p -> CH^k(Omega_0)/p` (Stacks Project Tag 02RX) is outside this package.

### Section 3 · Theorem 3.1 (`fqxy:chern`), Theorem 3.2 (`delta:zero`), and Corollary 3.3 (`two:deg:sharp`)

- `ChernPoly.fqxy_chern_obstruction` and `ChernPoly.fqxy_chern_constant_twist`: Whitney-sum factorization of homogeneous Chern polynomials `C_q(ℰ; X, Y) ∈ 𝔽_q[X, Y]`, UFD root-matching bound `δ ≤ modMatchCount q r s` for every prime `q ∣ D`, and constant-twist radical divisibility `rad(D) ∣ (m_1 - m_2)`.
- `ChernPoly.delta_zero_pointwise_rank_le`: pointwise minimal free `A_u = κ[t]/(t^p)`-complex (`p ≥ 3`) rank lower bound `β ≤ γ` when `δ = a_1 + a_2 - β = 0`.
- `ChernPoly.two_deg_sharp_divisibility`: for odd `n ≥ 3`, odd `m` (`m % 2 = 1`), `d_0 = (n + 1)/2`, `p ∤ d_0`, and `a ≥ 1`, derives `d_0 ∣ binom(a, j) ((m + 1)/2)^j`, `d_0 ∣ ((m + 1)/2)^a`, `rad(d_0) ∣ (m + 1)/2`, and impossibility at `m = 1` from equality of constant-twist Chern sequences in `ZMod (p d_0)`.

### Section 4 · Theorem 4.1 (`width4:alln`), Theorem 4.2 (`three:deg`), Corollary 4.3 (`width5:arbb`), and Proposition 4.4 (`sparse:four`)

- `ChernPoly.width4_alln_chern_core`: height threshold `r - c - s ≥ 2b + 1 ≥ 2q + 1 ≥ 3` and non-divisibility `¬ (p d_0 ∣ p^q)`.
- `ChernPoly.three_deg_pointwise_impossible`: minimal 3-term free `A_u`-complex (`p ≥ 3`) exact dimension identity `a_2 + (p - 1)(a_1 + a_3) = p β_2` and impossibility of `β_2 = a_1 + a_2` with `a_1 ≥ 1`.
- `ChernPoly.width5_arbb_threshold_arithmetic`: quadratic width-`5n` height threshold inequalities.
- `ChernPoly.sparse_four_interior_gap_impossible`, `ChernPoly.four_term_euler_symmetry`, and `ChernPoly.four_term_twist_prime_dvd`: 4-term minimal `A_u`-complex interior-gap impossibility (`a_2 = 0`), Euler characteristic and symmetry `β_2 = β_3, a_1 = a_4, a_2 = a_3`, and prime-factor twist obstruction `q ∣ (p + 1)`.

### Section 5 · Proposition 5.1 (`jump:phi`), Theorem 5.2 (`strict:en`), Lemma 5.3 (`porteous:det`), and Theorem 5.4 (`porteous:sum`)

- `ChernPoly.jump_phi_pointwise_rank`: canonical pointwise jump-locus map `Φ : (ker d_1 / im d_0) → (V_1 / t V_1)` on minimal free `A_u`-complexes (`p ≥ 2`), proving `ker d_1 ∩ t V_1 = im d_0 ⊔ t^{p-1} V_1`, `dim ker Φ = β - a_1`, `dim range Φ = a_1 + a_2 - β`, `max(a_1, a_2) ≤ β ≤ a_1 + a_2`, and `Φ = 0 ↔ β = a_1 + a_2`.
- `ChernPoly.strict_en_picard_contradiction`: strict Eagon–Northcott Part (a) Picard divisibility contradiction `¬ (p d_0 ∣ a_1 + b')` (assuming `a_1 + a_2 = t`, `a_1, a_2 ≥ 1`, `b' ≤ t (p - 1)`, `n ≥ 2B - 1`), height bound `r - c - 2 s_2 ≥ 2B + 1`, and Part (b) `c = 1` bound `d_0 > t` for odd `n ≥ 2B + 1` (without assuming `a_1 + a_2 = t` or `a_2 ≥ 1`).
- `ChernPoly.porteous_det_exact_rat` and `ChernPoly.porteous_det_complete` (**Lemma 5.3 proved in full**): unconditional Pascal–Vandermonde closed product formula `C(a_1, u, v) = ∏_{i=0}^{u-1} ((a_1 + i)! i!) / ((v + i)! (a_1 - v + i)!)`, cleared integer identity, strict positivity `C(a_1, u, v) ≥ 1`, and `C(a_1, u, a_1) = 1`.
- `ChernPoly.porteous_scaled_det` and `ChernPoly.porteous_sum_obstruction`: exact `p`-scaling determinant identity `det(binom(a_1, v + j - i) p^{v + j - i}) = p^{uv} C(a_1, u, v)`, divisibility `d_0 ∣ C(a_1, u, v)`, codimension bound `u v ≤ (B + 1)^2 / 4`, and contradiction above `2 * porteousMaxThreshold B`.

### Section 6 · Theorem 6.1 (`j0:chern`), Theorem 6.2 (`hier:elim`), and Remark 6.3 (`hier:compare`)

- `ChernPoly.j0_chern_negbinom_identity` and `ChernPoly.j0_chern_bounds`: exact truncated negative-binomial identity `(1 - X)^{a_1} ∑ binom(a_1 + j - 1, j) X^j ≡ 1 (mod X^{k+1})`, pushforward bounds `binom(a_1 + k - 1, k) ≤ M_{a_1, k} ≤ S(t, a_1, k, p)`, `k = 1` refinement `M_{a_1, 1} = a_1 + N_1 ≤ t p - a_2`, and Parts (a)–(b) divisibility bounds.
- `ChernPoly.hier_elim_general_cases` and `ChernPoly.hier_elim_linear_m1`: for `B ≥ 3`, `1 ≤ m ≤ B - 2`, `p ≥ 1`, assuming Theorem 5.2(a)'s jump bound `1 ≤ a_1 ≤ t - c`, Eagon–Northcott bound `a_1 + c - 1 ≤ β_max ≤ min(a_1 + a_2, t)` (`a_2 ≤ β_max`), and Schur–Jacobson `s_2 ≤ ⌊a_1^2/4⌋ + ⌊a_2^2/4⌋`, derives `s_2 ≤ ⌊m^2/4⌋ + ⌊B^2/4⌋` and proves all three hierarchical elimination cases, plus the exact linear-in-`p` `m = 1` specialization `D_hier(B, 1, p) ≤ binom(B, 2) p`, `R_hier(B, 1) = 3B + 2 + 2⌊B^2/4⌋`.
- `ChernPoly.hier_compare_B6_p11`: exact numerical verification `D_hier(6, 0, 11) = 5`, `D_hier(6, 1, 11) = 141`, `D_hier(6, 2, 11) = 1960`, and `D_hier(6, 3, 11) = 21561`.

### Section 7 · Theorem 7.1 (`twoblock:prop`) — Unconditional two-block width propagation without `p ∤ d_0`

- `ChernPoly.twoblock_even_step_elim`, `ChernPoly.twoblock_odd_step_elim`, `ChernPoly.twoblock_both_ends_width`, and `ChernPoly.twoblock_width_8n_L1`: unconditional divisibility elimination across all four branches at every even and odd inductive step (with no `p ∤ d_0` assumption), two-ended meeting bound `4L + 4 ≤ m` (for odd `m ≥ 1`), and `L = 1` width-`8n` specialization.

The [standalone statements](RegistryChallenge.lean) give all hypotheses. The [audit](AUDIT.md) lists the kernel axioms used by each proof.

## What to read

- [Defs.lean](ChernPoly/Defs.lean): single source of truth for all definitions referenced by the 26 compared statements.
- [PolyDimension.lean](ChernPoly/PolyDimension.lean), [UniversalDeriv.lean](ChernPoly/UniversalDeriv.lean), [ModPChow.lean](ChernPoly/ModPChow.lean), and [UniversalModPChow.lean](ChernPoly/UniversalModPChow.lean): polynomial Krull dimension, flat base change, subspace restriction height bounds, Frobenius-transported `K[ξ]`-killing derivations, Artinian local length–dimension identity, and unconditional Theorem 2.1 (`nilp_modp_ideal_and_length`) with non-prime homogeneous ideal witness (`nilp_modp_ideal_witness`). Adapted from the signed Lean formalization of the companion paper *Arbitrary-Width and Norm-Free Cases of Carlsson's (1986) Rank Conjecture Hold* ([doi:10.5281/zenodo.25840840](https://doi.org/10.5281/zenodo.25840840)) and extended to arbitrary homogeneous ideals `I`.
- [FqXYChern.lean](ChernPoly/FqXYChern.lean): Theorem 3.1 (`fqxy_chern_obstruction`, `fqxy_chern_constant_twist`), Corollary 3.3 (`two_deg_sharp_divisibility`), Theorem 4.1 (`width4_alln_chern_core`), Proposition 4.4(c) (`four_term_twist_prime_dvd`), and witnesses.
- [CyclicComplex.lean](ChernPoly/CyclicComplex.lean): Proposition 5.1 (`jump_phi_pointwise_rank`), Theorem 3.2(c) (`delta_zero_pointwise_rank_le`), Theorem 4.2 (`three_deg_pointwise_impossible`), Corollary 4.3 (`width5_arbb_threshold_arithmetic`), Proposition 4.4(b)–(c) (`sparse_four_interior_gap_impossible`, `four_term_euler_symmetry`), and witness.
- [PorteousDet.lean](ChernPoly/PorteousDet.lean): full Lemma 5.3 (`porteous_det_exact_rat`, `porteous_det_complete`), Theorem 5.4 (`porteous_scaled_det`, `porteous_sum_obstruction`), and witness.
- [HierBounds.lean](ChernPoly/HierBounds.lean): Theorem 5.2 (`strict_en_picard_contradiction`), Theorem 6.1 (`j0_chern_negbinom_identity`, `j0_chern_bounds`), Theorem 6.2 (`hier_elim_general_cases`, `hier_elim_linear_m1`), Remark 6.3 (`hier_compare_B6_p11`), and witness.
- [TwoBlockProp.lean](ChernPoly/TwoBlockProp.lean): Theorem 7.1 (`twoblock_even_step_elim`, `twoblock_odd_step_elim`, `twoblock_both_ends_width`, `twoblock_width_8n_L1`) and `p ∣ d_0` witness.
- [Guide](WHAT_TO_READ.md): proof architecture, verification details, and exact scope notes for every module.

## How to verify

Use Lean 4.37.1 (`elan` reads `lean-toolchain`) with the pinned Mathlib revision in `lake-manifest.json`. Run these commands from this directory, keeping the repository layout intact:

```sh
./scripts/check.sh
export PATH="$(lean --print-prefix)/bin:$PATH"
lake --no-cache comparator --config=comparator.json
```

Expected final output: `PASS Build, source scan and mapped declaration audit.` from `./scripts/check.sh`, and `Your solution is okay!` from `comparator`. The template in `RegistryChallenge.lean` deliberately leaves the 26 compared proofs open; `RegistrySolution.lean` imports `ChernPoly` and never imports the template.

## Rights

Copyright (C) Dave Goel 2026–now. All rights reserved. See [LICENSE](../LICENSE).
