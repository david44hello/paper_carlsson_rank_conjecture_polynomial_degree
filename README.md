# Carlsson's (1986) Rank Conjecture Holds in Polynomial-Degree Bounded-Norm Cases

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v1` (2026-12-31)  
**Permanent record:** https://mathpreprints.org/VJLFQ.FXGFL  
**Preprint (Zenodo, v1):** https://doi.org/10.5281/zenodo.25835152  
**All versions (Zenodo):** https://doi.org/10.5281/zenodo.25835151

## Abstract

Let p be an odd prime, let h ≥ 4, and let E = (ℤ/p)^h with basis g_1, ..., g_h act freely on a connected nonempty finite E-CW complex X with ordinary cohomology M = H*(X; k) over k = 𝔽̄_p. Carlsson's (1986) rank conjecture predicts that dim_k M ≥ 2^h. Under ordinary cohomological Borel vanishing d_2 = ... = d_n = 0 for an odd integer n > 0, let U = (M^n)^E, let P_y(u) be the projected transgression polynomial of degree D_n = p d_0 (d_0 = (n + 1)/2), let r = ht(P_y : y ∈ U), let Z = {y ∈ U : H(M, m_y) ≠ 0}, and let b_j = max_(u ∈ k^h) rank((Σ_(i=1)^h u_i (g_i − 1))^(p−1) |_(M^j)). Prior work settled Carlsson's rank bound for arbitrary fixed cyclic norm bounds b_j ≤ B only above an exponential-in-B degree threshold n > 2 max_(1 ≤ k ≤ B) C(B, k) p^(k−1) (p ∤ d_0), while uniform-in-p width-4n bounds required n ≥ 2b + 1 and width-5n bounds were known only for b ≤ 2. We introduce three new geometric mechanisms on the cyclic-restriction complement Ω_0 = ℙ(V)_K ∖ {P_y|_V = 0}: (1) a Frobenius-transported p-th power nilpotency theorem yielding CH^k(ℙ(V)_K)/p ≅ CH^k(Ω_0)/p for every 1 ≤ k < r − c − s and every odd n ≥ 1 (including p | d_0), paired with a homogeneous 𝔽_q[X, Y] Chern-polynomial obstruction in truncated cyclic Chow rings that forces δ = a_1 + a_2 − β = 0 on constant-rank cyclic resolutions above the height threshold and, together with higher-codimension Chern-class matching, upgrades two-degree homology divisibility from d_0 | a(m + 1)/2 to rad(d_0) | (m + 1)/2 and d_0 | ((m + 1)/2)^a (eliminating adjacent two-degree homology above the height threshold for all odd n ≥ 3 with p ∤ d_0, arbitrary a, b_j); (2) the strict Eagon–Northcott jump a_1 ≤ b_(d+n) − c ≤ B − c for components of codimension 2 ≤ c < r at linear n ≥ 2·B − 1 (p ∤ d_0), together with a canonical global jump-locus bundle morphism Φ : O_(Ω_2)^(⊕ a_2) → O_(Ω_2)(p)^(⊕ a_1) of fibrewise rank a_1 + a_2 − β_(d+n)(u) yielding a universal p-independent Porteous bound forcing a_1 + a_2 = β_max ≤ B and a localized top-Chern pushforward obstruction on the preimage of the maximal-rank jump locus J_0 = {Φ = 0}; and (3) an inductive two-block degree-propagation argument in CH^2/D_n requiring no p ∤ d_0 hypothesis. As applications, we remove n ≥ 2b + 1 completely from the width-4n theorem (r ≤ b^2 + 2b for b ≥ 1, r ≤ 3 for b = 0, at all odd n ≥ 3 with p ∤ d_0), prove the impossibility of three-consecutive-degree homology above the quadratic height threshold and establish the arbitrary-b uniform-in-p width-5n bound r ≤ 6⌊b^2/4⌋ + 2b + 4 (b ≥ 1, r ≤ 4 for b = 0) whenever dim X < 5n (n ≥ 3 odd, p ∤ d_0), prove a hierarchical codimension-deficit elimination theorem that eliminates every component of Z of codimension B − m ≤ c < r (0 ≤ m ≤ B − 2) at polynomial-in-p degree n = O_B(p^m) (p ∤ d_0)—settling Carlsson's rank bound dim_k M ≥ 2^h whenever codim_U Z ≥ B − m and r ≥ max(R_hier(B, m), h − 3) at degree n = O_B(p^m) (in particular at linear-in-p degree n ≥ B(B − 1)p + 1 when codim_U Z ≥ B − 1, B ≥ 3, with height r ≥ max(3·B + 2 + 2⌊B^2/4⌋, h − 3))—and for b_j ≤ 2 and any L ≥ 1 with d_0 > 2L + 2 dividing none of the integers in {ℓ(ℓp + 1), (ℓ + 1)(ℓp + 1), (ℓ + 1)^2 p : 1 ≤ ℓ ≤ L} (without requiring p ∤ d_0), we prove that every space with U-connected segments of length ≤ 4L + 4 (in particular dim X < (4L + 4)n) satisfies r ≤ 4L + 3 (giving r ≤ 7 for width-8n at n ≥ 9 with d_0 ∤ 2(p + 1), 4p) and, whenever r ≥ max(8, h − 3), Carlsson's rank bound dim_k M ≥ 2^h. The unrestricted odd-prime topological Carlsson conjecture remains open.

## Contents

- `paper/carlsson_rank_conjecture_polynomial_degree_v1.pdf`: the paper (v1, 21 pages).
- `paper/carlsson_rank_conjecture_polynomial_degree_v1.tex`: its LaTeX source.
- `SHA256SUMS`: checksums of the files.

## License

- The paper (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.
- The Lean 4 files and the documentation of this repository: Copyright (C) Dave Goel 2026–now. All rights reserved.

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v1`** — [`timestamps/v1/TIMESTAMP_PROOF.md`](timestamps/v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v1/SHA256SUMS.txt`](timestamps/v1/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-31 13:50:06 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #982480** (`2026-12-31 15:56:53 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
