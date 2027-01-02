# Kernel axiom audit

Lean reported dependencies for 26 distinct declarations in 16 mapped rows of CLAIM_MAP.tsv. Rows without a declaration: 0.

The permitted kernel axioms are `propext`, `Classical.choice` and `Quot.sound`. CLAIM_MAP.tsv describes the scope of each statement.

| Lean declaration | CLAIM_MAP.tsv lines | Kernel axioms |
| --- | --- | --- |
| `ChernPoly.delta_zero_pointwise_rank_le` | 4 | `Classical.choice`, `Quot.sound`, `propext` |
| `ChernPoly.four_term_euler_symmetry` | 9 | `Classical.choice`, `Quot.sound`, `propext` |
| `ChernPoly.four_term_twist_prime_dvd` | 9 | `Classical.choice`, `Quot.sound`, `propext` |
| `ChernPoly.fqxy_chern_constant_twist` | 3 | `Classical.choice`, `Quot.sound`, `propext` |
| `ChernPoly.fqxy_chern_obstruction` | 3 | `Classical.choice`, `Quot.sound`, `propext` |
| `ChernPoly.hier_compare_B6_p11` | 16 | `Classical.choice`, `Quot.sound`, `propext` |
| `ChernPoly.hier_elim_general_cases` | 15 | `Classical.choice`, `Quot.sound`, `propext` |
| `ChernPoly.hier_elim_linear_m1` | 15 | `Classical.choice`, `Quot.sound`, `propext` |
| `ChernPoly.j0_chern_bounds` | 14 | `Classical.choice`, `Quot.sound`, `propext` |
| `ChernPoly.j0_chern_negbinom_identity` | 14 | `Classical.choice`, `Quot.sound`, `propext` |
| `ChernPoly.jump_phi_pointwise_rank` | 10 | `Classical.choice`, `Quot.sound`, `propext` |
| `ChernPoly.nilp_modp_ideal_and_length` | 2 | `Classical.choice`, `Quot.sound`, `propext` |
| `ChernPoly.porteous_det_complete` | 12 | `Classical.choice`, `Quot.sound`, `propext` |
| `ChernPoly.porteous_det_exact_rat` | 12 | `Classical.choice`, `Quot.sound`, `propext` |
| `ChernPoly.porteous_scaled_det` | 13 | `Classical.choice`, `Quot.sound`, `propext` |
| `ChernPoly.porteous_sum_obstruction` | 13 | `Classical.choice`, `Quot.sound`, `propext` |
| `ChernPoly.sparse_four_interior_gap_impossible` | 9 | `Classical.choice`, `Quot.sound`, `propext` |
| `ChernPoly.strict_en_picard_contradiction` | 11 | `Classical.choice`, `Quot.sound`, `propext` |
| `ChernPoly.three_deg_pointwise_impossible` | 7 | `Classical.choice`, `Quot.sound`, `propext` |
| `ChernPoly.two_deg_sharp_divisibility` | 5 | `Classical.choice`, `Quot.sound`, `propext` |
| `ChernPoly.twoblock_both_ends_width` | 17 | `Classical.choice`, `Quot.sound`, `propext` |
| `ChernPoly.twoblock_even_step_elim` | 17 | `Classical.choice`, `Quot.sound`, `propext` |
| `ChernPoly.twoblock_odd_step_elim` | 17 | `Classical.choice`, `Quot.sound`, `propext` |
| `ChernPoly.twoblock_width_8n_L1` | 17 | `Classical.choice`, `Quot.sound`, `propext` |
| `ChernPoly.width4_alln_chern_core` | 6 | `Classical.choice`, `Quot.sound`, `propext` |
| `ChernPoly.width5_arbb_threshold_arithmetic` | 8 | `Classical.choice`, `Quot.sound`, `propext` |
