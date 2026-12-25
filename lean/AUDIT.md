# Kernel axiom audit

Lean reported dependencies for 42 distinct declarations in 42 mapped rows of CLAIM_MAP.tsv. Rows without a declaration: 6.

The permitted kernel axioms are `propext`, `Classical.choice` and `Quot.sound`. CLAIM_MAP.tsv describes the scope of each statement.

| Lean declaration | CLAIM_MAP.tsv lines | Kernel axioms |
| --- | --- | --- |
| `Anderson3DGOE.Concrete.external_interfaces_nonvacuous` | 48 | `Classical.choice`, `Quot.sound`, `propext` |
| `Anderson3DGOE.Concrete.integrable_fallingFactorial_unfoldedMinorCount` | 15 | `Classical.choice`, `Quot.sound`, `propext` |
| `Anderson3DGOE.Concrete.main_corollary_1_2_a` | 4 | `Classical.choice`, `Quot.sound`, `propext` |
| `Anderson3DGOE.Concrete.main_corollary_1_2_b` | 5 | `Classical.choice`, `Quot.sound`, `propext` |
| `Anderson3DGOE.Concrete.main_lemma_5_2_aux_gaussian_limit` | 13 | `Classical.choice`, `Quot.sound`, `propext` |
| `Anderson3DGOE.Concrete.main_lemma_6_1_factorial_counts` | 14 | `Classical.choice`, `Quot.sound`, `propext` |
| `Anderson3DGOE.Concrete.main_theorem_1_1_a` | 2 | `Classical.choice`, `Quot.sound`, `propext` |
| `Anderson3DGOE.Concrete.main_theorem_1_1_and_corollary_1_2` | 6 | `Classical.choice`, `Quot.sound`, `propext` |
| `Anderson3DGOE.Concrete.main_theorem_1_1_b` | 3 | `Classical.choice`, `Quot.sound`, `propext` |
| `Anderson3DGOE.anderson_theory_nonvacuous` | 49 | `Classical.choice`, `Quot.sound`, `propext` |
| `Anderson3DGOE.cor_1_2_length_bias_integral` | 47 | `Classical.choice`, `Quot.sound`, `propext` |
| `Anderson3DGOE.sec_1_1_exists_residual_index` | 21 | `Classical.choice`, `Quot.sound`, `propext` |
| `Anderson3DGOE.sec_1_1_gauss_mixture_density_bound` | 26 | `Classical.choice`, `Quot.sound`, `propext` |
| `Anderson3DGOE.sec_1_1_gaussian_evolution_room` | 24 | `Classical.choice`, `Quot.sound`, `propext` |
| `Anderson3DGOE.sec_1_1_replacement_scale_bound` | 22 | `Classical.choice`, `Quot.sound`, `propext` |
| `Anderson3DGOE.sec_1_1_replacement_scale_tendsto_zero` | 23 | `Classical.choice`, `Quot.sound`, `propext` |
| `Anderson3DGOE.sec_1_1_uniform_residual_moments` | 25 | `Classical.choice`, `Quot.sound`, `propext` |
| `Anderson3DGOE.sec_1_I3_subset_free_band` | 20 | `Classical.choice`, `Quot.sound`, `propext` |
| `Anderson3DGOE.sec_1_anderson_isSymm` | 19 | `Classical.choice`, `Quot.sound`, `propext` |
| `Anderson3DGOE.sec_1_hopping_diag_zero` | 17 | `Classical.choice`, `Quot.sound`, `propext` |
| `Anderson3DGOE.sec_1_hopping_isSymm` | 18 | `Classical.choice`, `Quot.sound`, `propext` |
| `Anderson3DGOE.sec_1_torus3_card` | 16 | `Classical.choice`, `Quot.sound`, `propext` |
| `Anderson3DGOE.sec_2_prop_2_2_exponents` | 28 | `Classical.choice`, `Quot.sound`, `propext` |
| `Anderson3DGOE.sec_2_retained_variance_ratio` | 27 | `Classical.choice`, `Quot.sound`, `propext` |
| `Anderson3DGOE.sec_3_eigenvector_deloc_from_resolvent` | 30 | `Classical.choice`, `Quot.sound`, `propext` |
| `Anderson3DGOE.sec_3_rect_schur_lift` | 29 | `Classical.choice`, `Quot.sound`, `propext` |
| `Anderson3DGOE.sec_4_2_physical_comparison_scalar` | 31 | `Classical.choice`, `Quot.sound`, `propext` |
| `Anderson3DGOE.sec_4_2_physical_comparison_trace` | 32 | `Classical.choice`, `Quot.sound`, `propext` |
| `Anderson3DGOE.sec_4_3_cov_mixing_cancellation` | 34 | `Classical.choice`, `Quot.sound`, `propext` |
| `Anderson3DGOE.sec_4_3_cov_tensor_site_expansion` | 33 | `Classical.choice`, `Quot.sound`, `propext` |
| `Anderson3DGOE.sec_5_2_hellinger_affinity_1d` | 35 | `Classical.choice`, `Quot.sound`, `propext` |
| `Anderson3DGOE.sec_5_2_hellinger_affinity_prod` | 36 | `Classical.choice`, `Quot.sound`, `propext` |
| `Anderson3DGOE.sec_5_3_free_convolution_uhp_unique` | 37 | `Classical.choice`, `Quot.sound`, `propext` |
| `Anderson3DGOE.sec_6_exp_neg_deriv_bounds` | 44 | `Classical.choice`, `Quot.sound`, `propext` |
| `Anderson3DGOE.sec_6_falling_factorial_interlacing` | 38 | `Quot.sound`, `propext` |
| `Anderson3DGOE.sec_6_poisson_resolvent_identity` | 39 | `Classical.choice`, `Quot.sound`, `propext` |
| `Anderson3DGOE.sec_6_rank_one_uniform_bound` | 42 | `Classical.choice`, `Quot.sound`, `propext` |
| `Anderson3DGOE.sec_6_resolvent_vertical_lipschitz_scalar` | 40 | `Classical.choice`, `Quot.sound`, `propext` |
| `Anderson3DGOE.sec_6_resolvent_ward_sq_bound` | 43 | `Classical.choice`, `Quot.sound`, `propext` |
| `Anderson3DGOE.sec_6_sherman_morrison_diag` | 41 | `Classical.choice`, `Quot.sound`, `propext` |
| `Anderson3DGOE.sec_6_taylor_two_moment_matching_measure` | 45 | `Classical.choice`, `Quot.sound`, `propext` |
| `Anderson3DGOE.sec_6_telescopic_replacement_bound` | 46 | `Classical.choice`, `Quot.sound`, `propext` |
