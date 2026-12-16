# Theorems

Every theorem below is proved and rests only on Lean's standard axioms (`propext`,
`Classical.choice`, `Quot.sound`); `lake env lean scripts/Axioms.lean` checks this. Rows that name
a definition taken from standard physics (`lienard`, `diracDarwin`) say so. All names live in the
`Zitter` namespace.

## Free matrix equation — `FreeDirac.lean`

This derivation imports only the Minkowski coordinates and metric from the project. Assume a
constant-coefficient first-order Hamiltonian on a nonzero finite-dimensional complex amplitude space,
complete energy modes on the relativistic mass shell, and the quantum energy and momentum
substitutions. The necessity argument uses one fixed nonzero mass.

| Theorem | Meaning |
| --- | --- |
| `derive_free_dirac` | The free equation has Dirac form, its matrices obey the Minkowski Clifford relations, and at least four components are required |
| `onShellModes_iff` | On-shell modes span at each momentum iff `H(p)² = (m² + ∑ pᵢ²) 1` |
| `Relativistic.relations`, `DiracRelations.relativistic` | The dispersion identity forces four pairwise anticommuting involutions. These suffice at every mass |
| `Relativistic.four_dvd`, `scalar_not_relativistic` | The dimension is a multiple of four, excluding scalar Hamiltonians |
| `Relativistic.clifford`, `Relativistic.dirac_iff` | `γ⁰ = β`, `γⁱ = βαᵢ` have signature `(+−−−)` and turn Hamiltonian evolution into the Dirac equation in both directions |
| `standard_relations`, `standard_relativistic`, `gammaOf_standard`, `standard_dirac_iff` | Four components suffice and give exactly the project's Dirac–Pauli equation |
| `massless_beta_free` | At zero mass, replacing the standard β by zero preserves dispersion and breaks the relations |
| `column_deriv`, `columnWave_iff` | For `ħ ≠ 0`, a plane wave solves the evolution equation iff `E v = H(p) v` |
| `standard_rest_iff` | For `m, ħ ≠ 0`, the standard spin-up rest wave solves the matrix equation iff `E = m` |

## Electron magnetic moment

The [paper](paper/moment.pdf) states the conventions and scope. The vertices use the free
matrix theory, independently of P1–P5. The Feynman rules, electromagnetic coupling, charge prescription and
analytic continuation for the photon line are physical inputs. All displayed decimals in the proofs are exact rationals.
The names below are grouped by namespace.

### Spin and one loop in `Vertex`

| Names | Result |
| --- | --- |
| `photon_reduce`, `magnetic_gordon` | Contract the two internal vector indices and express the magnetic tensor between on-shell spin sums |
| `pauli_read`, `pauli_transfer`, `static_tensor_zero` | The two-trace formula returns the Pauli coefficient at spacelike transfer, kills a pure transfer term and loses discrimination at zero |
| `ward_shell`, `pauli_gauge` | Longitudinal photon numerators and real Dirac counterterms leave this projection unchanged |
| `angular_triangle`, `loop_pauli`, `center_pauli` | The projected numerator at the shifted center is −4m²r(1−r), before or after symmetrizing the two parameters |
| `three_propagators`, `vertex_shift`, `offset_pos` | Combine three complex denominators with common positive imaginary part, translate and prove strict positivity inside the parameter domain |
| `radial_quadratic`, `wick_cancel`, `four_ball` | Reflections and permutations remove the unwanted Wick numerator terms on each ball, with an exact radial integral |
| `cutoff_kernel`, `cutoff_band`, `cutoff_removed` | Finite-radius kernel and explicit error control up to infinite Euclidean radius |
| `vertex_radial`, `vertex_kernel`, `vertex_shape` | Reduce to two parameters for any vector mass and one for the photon |
| `shape_derivative`, `shape_bounds` | The photon response at spacelike x equals 1 − x(1 − xL′(x))/6, between 1 − x/6 and 1 |
| `schwinger_limit`, `schwinger_iff`, `schwinger_nonzero` | The static correction is α/(2π), with an explicit nonzero Breit realization for positive coupling |
| `joint_limit`, `schwinger_four_ball`, `schwinger_path` | The ball radius, vector mass and spacelike transfer can vary together |
| `breit_reference`, `spin_response`, `schwinger_spin` | An explicit transverse matrix element reads F₁ + F₂ in Dirac units. The limit uses F₁(0) = 1 |
| `schwinger_separation`, `classical_vs_quantum`, `schwinger_test` | For 0 < α ≤ 1/137 the leading quantum term exceeds 43 times any positive excess allowed by the stationary estimate. Compare separately with recoil and trap data |

### Normalized spin measurements in `Breit`

Use the standard four-component matrices at spatial momenta ±b along x with b > 0.
The [measurement definitions](Zitter/BreitMeasurement.lean) use matrix elements
between the [external states](Zitter/BreitStates.lean). Charge and spin amplitudes
are combined pointwise, before either integration. The same QED inputs and order
of limits as in `Causal` and `Dressed` apply.

| Names | Result |
| --- | --- |
| `states_dirac`, `states_mass`, `states_energy`, `states_sum` | Construct the two positive-energy states, verify their Dirac and Euclidean normalizations 2m and 2E, and derive the external spin sum |
| `transition_eq`, `y_difference`, `transverse_free` | Extract spin amplitudes from the external legs and fix both transverse signs and scales |
| `read_currents` | For any four complex matrices, the magnetic projector equals (m²/E²)(Gₘ − Gₑ) with Gₘ the mean transverse spin response and Gₑ the charge response |
| `electric_basis`, `transverse_basis`, `excess_basis` | For complex Dirac and Pauli factors F and H the three readings give F − b²H/m², F + H and H respectively |
| `measured_ward`, `sample_eq`, `reading_eq` | Longitudinal and charge terms drop out. The explicit spin and charge prescription matches the causal diagram for any photon function before taking either limit |
| `schwinger_reading_iff`, `nested_reading_iff` | Existence and uniqueness of the successive limits using the direct readings, both for Schwinger's term and for a single lepton polarization loop |

The [one-direction calculation](Zitter/BreitAxis.lean) goes further. In the next rows
G_z uses spin along z and current in y, and G_y uses spin along y and current in z.
Either choice still uses the charge amplitude.

| Names | Result |
| --- | --- |
| `channels_basis`, `directional_basis` | Both magnetic readings give F + H on a Dirac plus Pauli vertex. Each returns H after combining with charge |
| `triangle_difference`, `triangle_not_two_terms` | The difference G_z − G_y in the actual loop numerator is 4(ℓ_y² − ℓ_z²). At a unit y-directed momentum, no two complex form factors fit the on-shell numerator |
| `directional_split`, `difference_integrable`, `difference_cancels` | For spectral masses squared bounded below by a positive constant and finite absolute inverse moment the extra term is integrable in the stated order and cancels by exchanging the transverse coordinates |
| `axis_spectrum`, `axis_vector`, `axis_bubble` | Either direction gives the same answer at finite causal regulator with one ultraviolet subtraction, including the continued polarization loop |
| `axis_schwinger`, `axis_nested` | The successive limits exist uniquely with just one spin direction and the charge, for the leading term and the nested two-loop contribution |

### Real-energy integral in `Causal`

| Names | Result |
| --- | --- |
| `pole_free`, `opposite_pole`, `rotate`, `wick_energy` | Contour for a quadratic numerator over a cubed propagator, with a pole in the wrong prescription |
| `project_real`, `time_quadratic`, `real_time`, `imaginary_time` | One complex polynomial continues the actual projected spin product to imaginary loop energy |
| `combine`, `point_integral`, `line_formula`, `rotated_line` | At fixed spatial momentum combine the original three propagators, exchange parameters and energy, shift and rotate |
| `numerator_growth`, `pv_bound`, `spatial_fubini` | Quadratic growth, uniform integrable majorant after one subtraction and justified spatial translation |
| `rotate_triangle`, `causal_limit`, `feynman_vertex` | The subtracted real-energy integral exists. Its +iε boundary value is the difference of two reduced vertices |
| `boundary_eq`, `regulator_error`, `causal_moment` | Error ≤ α/(2π) times 2/(2+3U) for regulator increment U in mass-squared units of m². The static answer is αK(s)/(2π) |
| `schwinger_causal`, `causal_spin` | Unique Breit limit from three real-time propagators, with normalized g/2 equal to 1 + α/(2π) |
| `spectrum_limit` | After the boundary value, pass the joint limit through a spectral integral with integrable weighted static kernel |
| `causal_lepton`, `causal_lepton_iff`, `causal_pair`, `causal_muon` | Fold that vertex against the pair spectrum. Obtain the general coefficient, exact equal-mass answer and muon interval |
| `causal_hadron` | Three central moments bound the full static limit of the spectral integral of the regulated vertex |

### The lepton pair in `ElectronLoop` and `Vertex`

| Names | Result |
| --- | --- |
| `pair_trace`, `pair_transverse` | The contracted crossed spin sum is n(s + 2M²) and the pair current is transverse |
| `phase_closed`, `phase_derivative`, `outgoing_shell` | Differentiate two-particle phase volume in the center-of-mass energy, obtaining z/(8π) for unit weight |
| `no_pair`, `pair_open`, `density_cut`, `density_weight` | Threshold and spin-weighted density with the optical normalization and logarithmic Jacobian |
| `pair_invariant`, `jacobian`, `pair_cut`, `pair_weight` | At speed z the weight per dz is α/(3π) times z²(3−z²)/(1−z²) |
| `spacelike_log`, `logarithm_closed`, `logarithm_cut`, `optical_check` | The complex logarithm has the same absorptive density above threshold and no cut below |
| `polarization_dispersion`, `spectral_log`, `pair_integrable` | Prove the dispersion identity, Fubini step and endpoint integrability for all positive squared mass ratios |
| `polarization_series`, `series_sum`, `insertion_exact`, `spectral_exact` | Both integrals give 119/36 − π²/3 for equal masses |
| `two_loop_lepton`, `two_loop_pair`, `lepton_iff`, `pair_iff`, `pair_nonzero`, `cut_lepton_limit` | Unique static limits for the parameter and four-ball vertices, with a nonzero pair term |
| `lepton_reduced`, `weight_remainder`, `log_profile_values` | Express the coefficient through the hadronic weight and evaluate the moments of the logarithm |
| `heavy_bound`, `below_leading` | For 0 < d = (m/M)² ≤ 1/4 the coefficient lies below d/45. Adding d²(log d/140 + 9/19600) gives an upper bound with error ≤ d³(2 − log d)/125 |
| `muon_coefficient`, `muon_central`, `tau_coefficient` | CODATA mass-ratio intervals and a relative muon truncation error below 2.5 parts per billion |
| `muon_prediction`, `tau_prediction`, `muon_scale` | Shifts in 10⁻¹² for recoil α are [2.80424483, 2.80424511] and [0.0099149, 0.0099177]. The muon term is 21.57 to 21.58 times the quoted uncertainty on the measured total |

### Four-dimensional inner loop in `Polarization`

| Names | Result |
| --- | --- |
| `bubble_trace`, `translated_trace` | Reduce the signed spin trace of the two Euclidean propagators for any test vectors |
| `radial_surface`, `radial_log`, `finite_bubble` | Separate a nontransverse surface term and a transverse logarithm on each centered ball |
| `single_surface`, `double_surface`, `double_log` | A first mass difference leaves a surface term. A second cancels it and retains the logarithmic difference |
| `centered_bound`, `centered_int`, `regulated_formula`, `bubble_fubini` | Prove convergence, parameterization and translation for the regulated unshifted integral |
| `bubble_tensor`, `bubble_ward` | Exact transverse tensor and both Ward contractions at finite regulator |
| `reference_limit`, `charge_subtraction`, `polarization_limit` | Subtract the measured scalar reference at zero and remove both auxiliary masses |
| `screening_limit`, `cut_representation`, `screening_positive` | The resulting spacelike scalar is the integral of the independently calculated pair density |
| `folded_value`, `folded_limit`, `insertion_iff`, `muon_both` | The spacelike fold and dispersive vertex give the same unique limit at every positive mass ratio and the same muon enclosure |

### Analytic continuation and nested vertex in `Dressed`

The starting point of [the nested calculation](Zitter/DressedMoment.lean) is `IsShift`.
Its definition asks for a continuation matching the regulated Euclidean loop after charge
subtraction and regulator removal, and for actual iterated limits of the real-energy
diagram. The incoming and outgoing momenta are on shell in the standard Breit frame.

| Names | Result |
| --- | --- |
| `complex_read`, `complex_ward`, `tensor_insertion` | Project arbitrary complex Dirac and Pauli coefficients. A longitudinal tensor and a charge counterterm with complex coefficients drop out at each real loop momentum |
| `connected_domain`, `Continues.unique`, `Continues.shift_fails` | Agreement at all negative real invariants fixes the analytic line on the union of the left and upper half-planes. Adding one violates the condition |
| `analytic_resolvent`, `continues_resolvent` | The mass integral is analytic if its first inverse moment is absolutely integrable, even with infinite total spectral weight |
| `fermions_bound`, `energy_decay`, `energy_exchange` | At fixed spatial momentum, the absolute energy integral falls at least as fast as the inverse squared spectral mass. Interchange with the spectrum is valid before rotation |
| `Causal.radial_value`, `Causal.pv_mass_bound`, `Causal.spatial_norm`, `Causal.spatial_decay` | The integrated absolute bound after rotation has the same mass decay, uniformly in the causal regulator for masses above a positive threshold |
| `spatial_exchange`, `diagram_limit` | The inserted photon line gives the spectral integral of regulated vertices at each ε > 0. The limit ε → 0⁺ can follow the spectral integral |
| `mass_threshold`, `inverse_moment`, `photon_continues`, `zero_line_fails` | Construct a continuation of the four-dimensional charge-subtracted loop and exclude the zero line for positive coupling |
| `diagram_eq`, `from_bubble` | The causal integral is independent of continuation and its boundary is the pair-density fold at every spacelike transfer |
| `nested`, `shift_iff` | Any on-shell spacelike approach gives the common coefficient. In the standard frame the nested prescription admits exactly this answer |
| `electron_shift`, `zero_excluded`, `muon_shift` | Recover the equal-mass coefficient, exclude a zero result at positive coupling and certify the muon term from the two original loops |

### One spacelike reading in `VectorMoment`

| Names | Result |
| --- | --- |
| `moment_factor`, `ratio_continuous`, `ratio_heavy`, `moment_tail` | Compactify the vector mass and control both extremes of the normalized kernel K |
| `vector_limit`, `spacelike_band`, `spectral_band`, `spectral_limit`, `cut_spectrum_limit` | Transfer suppression is at most the photon fraction, including positive superpositions. The finite-radius version has the same static limit |
| `light_check`, `heavy_check`, `upper_check`, `ratio_lower`, `ratio_test` | Exact rational areas of three polynomials certify the uniform lower and sample upper bounds |
| `best_attained`, `best_bracket`, `one_probe` | C P ≤ K ≤ P with P = 2/(2+3s) and sharp 0.5096691413 < C < 0.5096691414 |
| `unique_probe`, `spectral_probe`, `point_probe`, `signed_counterexample` | Q²/m² = 2/3 uniquely maximizes the worst-case ratio among proportional bounds. The estimate integrates over every positive spectrum with finite reading and can fail for a signed difference |

### Three moments in `Hadronic`

| Names | Result |
| --- | --- |
| `weight_moment`, `weight_formula`, `lower_line`, `upper_parabola` | H(y) = 3K(1/y)/(2y) = 1 − yJ(y) has a tangent lower bound and quadratic upper bound for y > 0 |
| `moments_iff`, `two_atoms`, `three_moments` | For a probability law on y ≥ 0 with positive mean a and second moment ac, 0 < a ≤ c and 1 − aJ(a) ≤ E H ≤ 1 − aJ(c) |
| `sharp_interval`, `interior_attained` | At 0 < a < c this is the exact closure for y > 0, and every interior value has a two-point realization |
| `spectrum_reduction`, `spectrum_realization`, `box_realized` | Pass between the raw dispersion measure and a normalized law in both directions. Each triple in the benchmark box has a positive realization |
| `correction_log`, `correction_bounds`, `input_region`, `shape_ppm` | Certified logarithmic estimates give less than 0.86 ppm relative spread at any one fixed triple in the box |
| `electron_hvp`, `electron_central`, `electron_box` | Leading electron contribution in 10⁻¹² lies in [1.8619212, 1.8619229] for the central moments, [1.85517, 1.86867] over the full input box |
| `hvp_limit`, `electron_diagram` | Same central enclosure from the spacelike vertex followed to the static limit |

For the comparison below impose 0 < x ≤ 1 in both classes, with x the two-pion
threshold squared divided by the spectral mass squared. The masses and coupling
are fixed. Widths are suprema minus infima in units of 10⁻¹².

| Names | Result |
| --- | --- |
| `bell_de_rafael`, `first_bounds`, `first_extremes` | For the first interval alone, the minimum occurs at threshold. A single mass tending to infinity approaches the supremum |
| `first_minimum`, `threshold_excluded` | The one-interval minimum is positive and impossible with all three intervals |
| `central_spectrum`, `normalization_band`, `normalization_floor` | Two finite masses realize the central data. Scaling the weights by 275/276 through 277/276 stays inside all three intervals and spans more than 0.01349218 |
| `first_width`, `three_width` | 0.013688 < D₁ < 0.013690 and 0.01349218 < D₃ ≤ 0.0135 for the independent 2018 error intervals |
| `extra_moments_gain`, `gain_vs_trap` | 1.37% < 1 − D₃/D₁ < 1.45%. The decrease in full width is less than 0.153% of the 2023 quoted uncertainty on the total g/2 |

## Vacuum-polarization chains

See [the diagram and large-order analysis](paper/chains.pdf) and
[the conditioning paper](paper/dispersion.pdf). The namespace is
`Zitter.BubbleChain` with subnamespaces `Diagram`, `ChargeReversal`, `Cut`,
`Mixed` and `Static`. Here m counts insertions, so the power of α is m + 1.
For spectral reweighting m ≥ 1 and n = m − 1. The external electron has
positive mass. Set dᵢ = (mₑ/Mᵢ)² ∈ (0,1], x = Q²/mₑ² and v = mₑ²/s.
The Euclidean response P includes α/(3π) and the sum over all species.

### From the diagram to a positive spacelike power

| Theorem | Meaning |
| --- | --- |
| `component_bound`, `saturated`, `placement`, `maximal_chain` | A proper trivalent vertex with 2L + 1 vertices and L > 0 has at most L − 1 closed fermion components. At equality, excluding a closed triangle, the external photon is between the open ends and an alternating traversal visits every fermion component once |
| `example_proper`, `sharp`, `disconnected` | Cyclic chains realize the bound at every order. Matching the vertex counts does not imply the graph passes the cut test |
| `triangle_cancel`, `triangle_nonzero` | Matched triangle orientations cancel for equal scalar weights and reversed momenta. One oriented numerator can be nonzero |
| `transverse_product`, `tensor_chain`, `euclidean_eq` | Contracting the regulated, subtracted tensors in series and taking their common regulator limit gives P(x)ᵐ |
| `speed_range`, `pair_ends`, `pair_modulus`, `pair_area`, `pair_dispersion` | The inverse-mass pair density is half-Hölder, ends at d/4, has area d/5 and gives the subtracted logarithm |
| `split_product`, `face_limit`, `cauchy_bound`, `envelope_int`, `power_formula`, `dispersion` | Split Cauchy factors at distinct heights, control both boundary values and pass to the coincident limit for every positive integer power |
| `linear_dispersion`, `chain_dispersion`, `spectral_int`, `spectral_support` | P(x)ᵐ is the integral of sₘ(v)/(v + 1/x). The signed jump sₘ is integrable and vanishes from v = 1/4 onwards |
| `inverse_moment`, `line_continues`, `chain_boundary`, `spectral_moment` | The continued photon line has mass squared mₑ²/v and weight sₘ/v. Absolute estimates justify the two outer integrations, causal limit and static fold |
| `causal_chain`, `diagram_iff`, `axis_chain`, `reading_iff`, `reading_examples` | Either spin projection with charge has the unique prescribed limit for every finite chain. A shifted answer fails |
| `magnetic_integral`, `chain_rule`, `bare`, `single_bubble`, `electron_bubble` | Tₘ = (α/π)∫(1−r)P(r²/(1−r))ᵐ dr. At m = 0 this gives Schwinger. At m = 1 it gives the sum of the individual lepton corrections |

### Growth, smallest term and a finite comparison

Write t = −log(1−r), g = Nα/(3π), P = gL, Mₘ = ∫ exp(−2t)L(t)ᵐ dt.
The profile constants are b = 5/3 − mean(log dᵢ), C = 6 mean(1/dᵢ).
These results are restricted to the specified chain contribution.

| Theorem | Meaning |
| --- | --- |
| `ratio_exclusions`, `mean_bounds`, `curve_step` | L is between (t−b)₊ and t, differs from the lower curve by at most C exp(−t), and increases by at most h over a positive step h |
| `moment_int`, `moment_pos`, `moment_band` | At m ≥ 1 the excess of Mₘ over exp(−2b)m!/2ᵐ⁺¹ lies between zero and C m!/3ᵐ |
| `moment_log_convex`, `moment_step`, `ratio_mono`, `ratio_bounds` | The successive ratios increase weakly. Twice Mₘ₊₁ is at most (m+1)Mₘ. A relative bound pins down the late ratios |
| `tail_constant`, `turn`, `global_turn`, `unique_minimum`, `electron_turn`, `three_turn` | At the benchmark coupling the unique least term is m = 2583 for electron loops or m = 861 for three species with every dᵢ ≥ 10⁻⁸ |
| `terms_grow`, `no_sum`, `vanishing_coupling` | At every strictly positive coupling the terms grow without bound. They vanish at zero coupling |
| `borel_series`, `borel_exact_disk`, `regular_analytic`, `first_pole` | The series ∑ Mₘ zᵐ/m! converges exactly for ‖z‖ < 2. Subtracting exp(−2b)/(2−z) leaves a function analytic for ‖z‖ < 3 |
| `electron_profile`, `polynomial_integral`, `fifth_electron`, `fifth_leptons`, `order_six` | Elementary functions sandwich the profile. Exact rational quadrature and the heavy-species bound give 5.09 < 10²⁰ T₅ < 5.93 |
| `lepton_step`, `after_five` | The full block T₅ through T₈₆₁ has sum strictly between 5 and 6 times 10⁻²⁰ |
| `pole_location`, `pole_divergence`, `cutoff_series`, `cutoff_comparison`, `cutoff_after_five` | The geometric replacement has one pole and fails integrability from below. At 24 ≤ T ≤ 400 the series cut at t = T converges and exceeds the first five uncut terms by between 5 and 6 times 10⁻²⁰ |
| `electron_certificate`, `three_lepton_certificate` | Connect those statements to the same spin readings at the physical inputs. No uncut infinite sum or estimate on the complete QED remainder follows |

### Signed spectra, conditioning and the exact powers

A universal weight must preserve the answer for every integrable density
supported on [0,1/4] with n prescribed zero moments. The condition number
is the integral of the absolute value divided by the magnitude of the result.
The static optimization tests the final integral only.

| Theorem | Meaning |
| --- | --- |
| `cancellations`, `combined_area`, `inverse_rules`, `signed_moments`, `both_signs` | Every representing density has moments zero below n and moment n equal to (−1)ⁿ Aᵐ, where A = lim(x→0⁺) P(x)/x = α∑dᵢ/(15π). For m > 1 both signs occur on sets of positive measure |
| `at_polynomial`, `annihilator`, `forced_polynomial`, `exact_iff` | The universal multipliers at x > 0 are exactly the polynomials of degree at most n normalized at −1/x, up to null sets on the pair interval |
| `condition_lower`, `fifth_condition`, `filter_identity`, `filtered_dispersion`, `minimax`, `exact_minimum` | The optimal essential bound is 1/Tₙ(1+8/x), attained by normalizing the Chebyshev polynomial Tₙ(1−8v). Its reciprocal lower-bounds the raw condition |
| `worst_error`, `variation_reduction`, `gain`, `fifth_gain` | Attained worst-case error under pointwise relative perturbations. At m = 5 the Chebyshev multiplier reduces this bound by at least 51,841 at x = 1 and 3,293,209,612,801 at x = 0.01 |
| `jump`, `power_im`, `signed_phase`, `level_product` | The jump is the imaginary part of a power divided by π. Its interior sign comes from the Chebyshev polynomial Uₙ of the cosine of the boundary phase |
| `hilbert_order`, `phase_order`, `pair_order`, `align_sign_at`, `sign_free`, `sign_free_pair`, `electron_condition_one` | Ordered translation ratios suffice for cancellation removal at every power. In particular this holds for any single pair threshold |
| `active`, `inactive_floor`, `inactive_step`, `inactive_secant`, `hilbert_cont`, `phase_ends` | Closed real part above the pair threshold, one-sided bounds below it, continuity and both limiting phases |
| `early`, `late`, `ordered`, `below_high_level`, `high_order`, `eleven_ordered` | For all physical mass ratios in the input box, the relevant phase levels are ordered at powers 1–5 and 11 even though the full phase reverses |
| `muon_window`, `tau_window`, `muon_level`, `tau_level`, `passage`, `root_injective`, `no_multiplier` | Explicit reversals force too many distinct polynomial roots at every other positive power, including the whole infinite tail |
| `condition_one`, `classification`, `exact_classification` | Complete list for the three-lepton mixture at any x > 0, any α > 0 and every mass triple in the box, including non-polynomial candidates and null-set exceptions |
| `least_monic`, `best_all`, `optimum`, `strict_gap` | One weighted L¹ extremal polynomial minimizes actual conditioning at all positive momenta after normalization. For excluded powers the minimum strictly exceeds one |
| `dual_test`, `dual_moments`, `exterior`, `exterior_floor` | The sign of an extremal polynomial times the absolute spectrum has the required zero moments. Orient the polynomial strictly positive on the closed negative axis |
| `Static.integrate`, `Static.magnetic`, `Static.value`, `Static.lower`, `static_best` | Fold through the full static magnetic integral. The second signed density bounds every admissible kernel from below and the folded extremizer reaches that bound |
| `Static.dual_bound`, `Static.certify`, `simultaneous` | Any test density with the same zero moments and bounded by the absolute spectrum gives a lower bound. One polynomial attains the minimum simultaneously at every positive momentum and after magnetic integration |
| `cost_least`, `magnetic_iff`, `electron_static`, `magnetic_classification`, `magnetic_strict` | The same classification holds when only the integrated observable must be preserved. There is an attained, strictly larger condition off the list. One mass works at every order |
| `interior_nodes`, `interpolation`, `subtraction_iff`, `any_samples`, `optimal_nodes` | Subtract the interpolant of the magnetic kernel at n distinct interior roots of an optimal polynomial. Polynomial subtractions are exact precisely below degree n |
| `linear_bound`, `indistinguishable`, `point_recovery`, `static_recovery`, `universal_recovery` | With observations corrupted within a fixed envelope, a single polynomial supplies minimax estimators for every positive momentum and the magnetic kernel. Opposite inputs with identical data force the error even for nonlinear algorithms |
| `extra_moments`, `one_more` | For the same envelope, k further exact moments reduce the optimal pointwise error by at least a factor Tₖ(1+8/x) at x > 0 |
| `ignore_optimal`, `threshold_eq`, `tilted_polynomial`, `tilted_exterior`, `new_nodes` | An observation of moment n with absolute uncertainty τ leaves the optimum unchanged at or above the magnitude of that moment on the extremal input. Below it, a tilted weighted absolute error problem selects an updated polynomial |
| `add_sample_point`, `add_sample_static`, `calibrated_point`, `calibrated_static`, `when_useful`, `decision_examples` | The updated estimators add a multiple of the new observation. Their sharp worst-case errors improve strictly below the same threshold for every target. Both decisions occur |

## Spacetime algebra — `Minkowski.lean` and `STA.lean`

| Theorem | Meaning |
| --- | --- |
| `Q_apply` | `Q(x) = x₀² − x₁² − x₂² − x₃²` |
| `γ_clifford` | `γ_μγ_ν + γ_νγ_μ = 2η_μν` |
| `γ_anticomm` | Distinct frame vectors anticommute |
| `vec_injective`, `γ_ne_zero` | Vectors embed faithfully; the algebra is not trivial (scalars embed by Mathlib's `(algebraMap ℝ STA).injective`) |
| `vec_eq` | `x = x⁰γ₀ + x¹γ₁ + x²γ₂ + x³γ₃` |
| `I_mul_I` | `I² = −1` |
| `γ_mul_I`, `vec_mul_I` | `I` anticommutes with vectors |
| `γγ_mul_I` | `I` commutes with bivectors |
| `reverse_I` | `Ĩ = I` |

## The spin-plane rotor — `Rotor.lean`

| Theorem | Meaning |
| --- | --- |
| `B_eq_Iσ3`, `B_mul_B` | `B = γ₂γ₁ = iσ₃`, and `B² = −1` |
| `rotor_mul_reverse`, `reverse_mul_rotor` | `RR̃ = R̃R = 1` |
| `rotor_γ1`, `rotor_γ2` | `R(θ)` turns `γ₁, γ₂` through `θ` |
| `rotor_γ0`, `rotor_γ3`, `rotor_B` | …and fixes `γ₀`, `γ₃` and the spin plane |

## Zitter kinematics at rest — `Kinematics.lean`

Postulates P1 and P2 are definitions here; P3 is a hypothesis where used. Reading `m r ∧ ṙ` as
the electron's angular momentum is postulate P5.

| Theorem | Meaning |
| --- | --- |
| `vec_zitterVel` | The helix velocity is exactly `u = e₀ + e₂` |
| `Q_zitterVel`, `zitterVel_sq` | `u` is lightlike: `u² = 0` |
| `hasDerivAt_zitterPos` | `u` is the derivative of the worldline |
| `hasDerivAt_center`, `Q_centerVel` | The centre moves with unit timelike velocity `γ₀` |
| `vec_radial`, `radial_time`, `Q_radial` | The radius vector is `e₁/ω`, purely spatial, length `1/ω` |
| `hasDerivAt_radial`, `vec_circVel` | The circulation velocity is `e₂` |
| `zitter_radius` | With P3 the radius is `ħ/2m` |
| `angularMomentum`, `angularMomentum_relative` | Angular momentum `(m/ω)γ₁γ₂`, i.e. `(m/ω) iσ₃` in Pauli form |
| `zitter_spin` | With P3 it is exactly the spin `S = (ħ/2) iσ₃` |
| `spin_sq`, `spin_comoving` | `S² = −(ħ/2)²`; `S` is fixed by the rotor |

## The Dirac–Hestenes equation — `Dirac.lean`

| Theorem | Meaning |
| --- | --- |
| `HasPartial.unique` | Weak partial derivatives are unique |
| `hasPartial_planeWave` | `∂_μψ = −(p_μ/ħ) ψ iσ₃` for a plane wave |
| `nabla_planeWave` | `∇ψ iσ₃ ħ = pψ` |
| `vec_mul_vec_mem_even`, `rotor_mem_even`, `vec_not_mem_even` | Products of two vectors and rotors are even; nonzero vectors are not |
| `planeWave_zero` | A plane wave equals its amplitude at the origin |
| `planeWave_solves_iff` | A plane wave solves the equation ⇔ `ψ₀` is even and `pψ₀ = mψ₀γ₀` |
| `massShell` | Then `p² = m²` |
| `restFrame_zitter` | At rest: energy `m`, and `ψ = ψ₀ R(2mτ/ħ)` — P2 and P3 |
| `restFrame_solution`, `restFrame_frame` | `ψ₀ = 1` solves it, and its frame is the zitter frame |
| `oddAmplitude_algebraic`, `oddAmplitude_not_solution` | The odd amplitude `γ₀` passes `pψ₀ = mψ₀γ₀` but is rejected as not a spinor |
| `wrongEnergy_not_solution` | A wave with energy `2m` fails: the equation is not vacuous |

## Lorentz rotors — `Lorentz.lean`

| Theorem | Meaning |
| --- | --- |
| `vec_mul_vec_mem_spin` | `ab` is a rotor when `Q(a)Q(b) = 1` |
| `spin_mul_reverse`, `spin_reverse_mul`, `conj_mul` | `RR̃ = R̃R = 1`; conjugation is multiplicative |
| `exists_conj_vec`, `vec_lorentz` | `RvR̃` is a vector: the map `lorentz` |
| `Q_lorentz`, `mdot_lorentz` | `lorentz` preserves `Q` and `p·x` |
| `hasDerivAt_lorentz` | `lorentz` commutes with differentiation |
| `rotor_mem_spin`, `boost_mem_spin` | The spin-plane rotation and the boost are rotors |
| `boost_γ0` | `Λ(α)γ₀Λ̃ = cosh α γ₀ + sinh α γ₁` |

## Any inertial frame — `Covariance.lean`

| Theorem | Meaning |
| --- | --- |
| `movingFrame` | The moving frame is `S e_μ S̃` |
| `vec_movingVel`, `Q_movingVel`, `hasDerivAt_movingPos` | Charge velocity `e₀′ + e₂′`, lightlike, derivative of the worldline |
| `hasDerivAt_movingCenter`, `Q_movingCenterVel` | Centre velocity `v = Sγ₀S̃`, unit timelike: `τ` is proper time |
| `movingRadial_orthogonal`, `moving_zitter_radius` | Radius orthogonal to `v`, length `ħ/2m` |
| `moving_spin`, `moving_spin_sq` | Spin `(ħ/2) Sγ₁γ₂S̃`, invariant magnitude `ħ/2` |
| `movingWave_iff` | `S exp(−iσ₃p·x/ħ)` solves the equation ⇔ `p = m v` |
| `movingWave_zitter`, `movingWave_frame` | Along `x = τv` it is `S R(2mτ/ħ)`: P2 and P3 in every frame |
| `boost_lorentz_basis0`, `boosted_electron` | A boost: momentum `(m cosh α, m sinh α, 0, 0)` |

## The algebra is finite-dimensional — `Finite.lean`

| Theorem | Meaning |
| --- | --- |
| `V_eq_top` | The 16 monomials `γ_{μ₁}⋯γ_{μₖ}` span the algebra |
| `HasDerivAt.sta_mul` | Product rule for curves in the algebra |
| `HasDerivAt.sta_reverse`, `HasDerivAt.sta_vec` | `reverse` and `vec` commute with differentiation |
| `projL_vec` | `vec` has a linear left inverse |
| `exists_hasDerivAt_of_vec` | The derivative of a vector curve is a vector |

## The electromagnetic field — `Field.lean`

Postulate P4 is the definition `ZitterInField`.

| Theorem | Meaning |
| --- | --- |
| `hasDerivAt_conj` | If `Ṙ = ½ΩR + ½RΛ`, then `d/dτ(RaR̃) = Ω·(RaR̃) + R(Λ·a)R̃` |
| `zitterInField_free` | With `F = 0`, P4 is solved by the free zitter rotor (P2) |
| `zitterInField_nontrivial` | A non-rotating frame fails P4: it is not vacuous |
| `zitterInField_magnetic` | In a field `b iσ₃` P4 is solved by a rotor of frequency `ω − eb/m` |
| `zeeman_shift` | With `ω = 2m/ħ` that is the energy `m − (eħ/2m) b`: one Bohr magneton |
| `field_velocity` | **Lorentz force**: `v̇ = (e/m) F·v` |
| `field_spinVector`, `field_spinBivector` | The spin precesses by the same law: `ṡ = (e/m) F·s` |
| `dotV_electric` | An electric field `E σ₁` pushes a charge at rest along `γ₁` |
| `dotV_magnetic_rest`, `dotV_magnetic_moving` | A magnetic field gives no force at rest, and the `v × B` force in motion |
| `dotV_magnetic_spin_parallel`, `dotV_magnetic_spin_transverse` | A spin along the field is still; a transverse one turns |
| `bmt_iff_g_eq_two` | The BMT equation matches the rotor law for every field ⇔ **`g = 2`** |

## Gauge — `Gauge.lean`

| Theorem | Meaning |
| --- | --- |
| `rotor_add`, `rotor_comm_γ3` | `R(a)R(b) = R(a+b)`; rotors commute with `γ₃` |
| `diracHestenes_gauge_imp`, `diracHestenes_gauge` | `ψR(φ)` solves the equation ⇔ `ψ` does |
| `gauge_conj`, `gauge_turn` | How `ψaψ̃` changes under `ψ ↦ ψR(φ)` |
| `gauge_γ0`, `gauge_γ3`, `gauge_B` | Current direction, spin axis and spin bivector are gauge invariant |
| `gauge_γ1`, `gauge_γ2` | `ψγ₁ψ̃`, `ψγ₂ψ̃` turn through `φ` |
| `gauge_pi_velocity` | For `φ = π`, P1's velocity `e₀ + e₂` becomes `e₀ − e₂` |
| `gauge_is_phase_shift` | On the zitter rotor, gauge by `φ` is a proper-time shift by `φ/ω` |
| `gauge_radial` | The gauged charge is on the same circle about the same centre, `φ` further round |

## The matrix Dirac equation — `Matrix.lean`

| Theorem | Meaning |
| --- | --- |
| `gammaMap_sq`, `diracRep_γ` | The Dirac–Pauli matrices `γ̂_μ` obey the Clifford relations, so `γ_μ ↦ γ̂_μ` is a representation of the algebra |
| `fromSTA_toSTA`, `toSTA_fromSTA`, `toSTA_mem_even` | `toSTA : ℂ⁴ → STA` is a bijection onto the even subalgebra, with inverse `ψ ↦ ρ(ψ)(1,0,0,0)` |
| `spinorEquiv` | The same bijection as a real-linear equivalence `ℂ⁴ ≃ STA⁺` |
| `toSTA_γhat` | `γ̂_μ Ψ` corresponds to `γ_μ ψ γ₀` |
| `toSTA_I` | `iΨ` corresponds to `ψ iσ₃` |
| `hasDerivAt_of_dual` | In finite dimensions, a derivative seen by every linear functional is a derivative |
| `toSTA_diracOp` | `iħ γ̂^μ ∂_μ Ψ` corresponds to `ħ ∇ψ iσ₃ γ₀` |
| `diracMatrix_iff` | **`Ψ` solves `iħ γ̂^μ ∂_μ Ψ = m Ψ` ⇔ `toSTA ∘ Ψ` solves Dirac–Hestenes** |
| `diracHestenes_iff_matrix` | An even field `ψ` solves Dirac–Hestenes ⇔ its column spinor solves the matrix equation |
| `fromSTA_restWave` | The rest-frame solution is the column spinor `(e^{−imx⁰/ħ}, 0, 0, 0)` |
| `matrix_restSolution`, `matrix_wrongEnergy` | That spinor solves the matrix equation; with energy `2m` it does not |

## The canonical form — `Canonical.lean`

| Theorem | Meaning |
| --- | --- |
| `expI_mul`, `reverse_expI`, `expI_ne_zero` | `e^{Iβ} = cos β + I sin β` adds angles, is its own reverse, and is never zero |
| `commute_I_even`, `vec_mul_expI` | `I` commutes with even elements and anticommutes with vectors |
| `even_selfReverse`, `mul_reverse_eq` | `ψψ̃` is a scalar plus a pseudoscalar, `α + Iβ'` |
| `odd_selfReverse` | An odd element equal to its reverse is a vector |
| `sqrt_expI_sq` | `(√ρ e^{Iβ/2})² = ρ e^{Iβ}` |
| `canonical_mul_reverse` | If `ψ = √ρ e^{Iβ/2} R` with `RR̃ = 1`, then `ψψ̃ = ρ e^{Iβ}` |
| `canonical_form` | **Every spinor with `ψψ̃ ≠ 0` is `(ρe^{Iβ})^{1/2} R`**, `ρ > 0`, `R` even, `RR̃ = 1` |
| `canonical_unique` | `ρ` and `e^{Iβ}` are fixed by `ψ` |
| `canonical_rotor` | `a ↦ RaR̃` maps vectors to vectors of the same square: a Lorentz transformation |
| `canonical_vec` | `ψaψ̃ = ρ RaR̃`: `β` drops out |
| `canonical_current` | The Dirac current `ψγ₀ψ̃` is `ρ v`, `ρ > 0`, `v² = 1` |
| `null_spinor` | `1 + γ₀γ₃` is a nonzero spinor with `ψψ̃ = 0` and no canonical form |

## Minimal coupling and local gauge — `Coupling.lean`

| Theorem | Meaning |
| --- | --- |
| `hasPartial_iff` | Weak and ordinary partial derivatives agree |
| `HasDerivAt.rotor_comp` | Chain rule for `R(χ(t))` |
| `diracHestenesA_zero` | With `A = 0` the coupled equation is the free one |
| `toSTA_slash` | `γ̂_μ A^μ Ψ` corresponds to `A ψ γ₀` |
| `diracMatrixA_iff` | **`iħ γ̂^μ ∂_μ Ψ − e γ̂^μ A_μ Ψ = m Ψ` ⇔ `∇ψ iσ₃ ħ − e A ψ = m ψ γ₀`** |
| `diracHestenesA_gauge_imp`, `diracHestenesA_gauge` | **Local gauge covariance**: `ψR(χ)` with `A + (ħ/2e)∇χ` ⇔ `ψ` with `A` |
| `toSTA_phase`, `diracMatrixA_gauge` | The same in matrix form: `Ψ ↦ e^{−iχ/2} Ψ` |
| `restWave_gauged`, `zitter_gauged_away` | The gauge `χ = −2m x⁰/ħ` turns the free rest solution into the constant spinor `1` in the potential `−(m/e)γ₀`; `1` does not solve the free equation |
| `coupledWave_iff`, `coupledWave_spin_iff` | In a constant potential a plane wave solves the equation ⇔ the kinetic momentum is `p − eA₀ = m v` |
| `covariant_frequency` | `2(p − eA₀)·v/ħ = 2m/ħ`, in every gauge |
| `phase_frequency_arbitrary` | The phase rate `2p·v/ħ` can be any real number for the same `S` and zero field |
| `planeWave_gauge` | Plane waves of different momenta differ by the gauge `χ = 2q·x/ħ` |
| `no_gaugeInvariant_offset` | No gauge-invariant function of `ψ` determines `ψγ₁ψ̃`, the direction to the charge |
| `observables_dont_fix_offset` | In particular the current, spin axis and spin bivector do not |

## Bilinears, singular spinors, the Takabayasi angle — `Bilinear.lean`

| Theorem | Meaning |
| --- | --- |
| `exists_spinorOf` | Every spinor is `Σ cₖ eₖ` over the eight even basis elements |
| `spinorOf_mulRev`, `spinorOf_current`, `spinorOf_spin` | `ψψ̃`, `ψγ₀ψ̃` and `ψγ₃ψ̃` in those coordinates |
| `fromSTA_I`, `scalar_pseudo_inj` | `1` and `I` are independent: `α + Iβ'` determines `α` and `β'` |
| `fierz` | **Fierz identities**: `J² = α² + β'²`, `s² = −(α² + β'²)`, `J·s = 0` |
| `current_future` | `J⁰ = Σ cₖ² = Ψ†Ψ ≥ 0`, zero only for `ψ = 0` |
| `current_dichotomy` | A nonzero spinor's current is future-pointing: timelike if `ψψ̃ ≠ 0`, lightlike if `ψψ̃ = 0` |
| `singular_no_canonical` | A spinor with `ψψ̃ = 0` has no canonical form |
| `singular_spin_parallel` | For a nonzero spinor with `ψψ̃ = 0`, the spin vector is a multiple of the lightlike current |
| `planeWave_takabayasi` | A massive plane-wave amplitude has `ψ₀ψ̃₀ = a ≠ 0` real, with `a > 0` ⇔ `p⁰ > 0` |
| `planeWave_takabayasi_angle` | In canonical form: `sin β = 0`; `β = 0` for positive energy, `β = π` for negative |
| `restAmplitude_beta`, `negativeEnergy_amplitude` | Both cases occur: `ψ₀ = 1, p = mγ₀` and `ψ₀ = I, p = −mγ₀` |
| `halfPi_not_planeWave` | The amplitude `e^{Iπ/4}` (`β = π/2`) is no massive plane wave |

## The Gordon decomposition and the magnetic moment — `Gordon.lean`

| Theorem | Meaning |
| --- | --- |
| `hasPartial_spinDensity` | `∂_μ(ψ iσ₃ ψ̃) = X_μ − X̃_μ` with `X_μ = ∂_μψ iσ₃ ψ̃` |
| `gordon` | **Gordon decomposition**: `m J = J_conv + ∇·S`, `S = (ħ/2) ψ iσ₃ ψ̃` |
| `convective_vec` | Each convective term `γ^μ Y_μ + Y_μ γ^μ` is `2a γ^μ`: a vector |
| `gordon_charge` | `eJ = (e/m) J_conv + ∇·M` with `M = (e/m) S`: gyromagnetic ratio `e/m`, `g = 2` |
| `gordon_planeWave` | For plane waves the magnetization term vanishes and `m J = α (p − eA₀)` |
| `loop_moment` | The classical moment `(e/2) r ∧ ṙ` of P1's charge is `(e/2m) S`: `g = 1` |
| `loop_moment_half` | That is half of `(e/m) S`; in magnitude `eħ/4m`, half the Bohr magneton |
| `loop_ne_gordon` | With `e, ħ ≠ 0` the two moments differ |
| `orbital_moment` | For every orbit, `(e/2) r ∧ ṙ = (e/2m)(m r ∧ ṙ)`: the orbital ratio is `e/2m` |
| `no_orbit_gives_g2` | No `r, ṙ` with `m r ∧ ṙ = S ≠ 0` has classical moment `(e/m) S`: no orbit gives `g = 2` |

## The field strength and P4 — `Torque.lean`

| Theorem | Meaning |
| --- | --- |
| `HasCurl.unique` | The field `F = ∇∧A` of a potential is unique |
| `curl_add`, `curl_sub`, `curl_smul` | The curl is linear |
| `curl_grad` | A gradient with symmetric second derivatives has no curl |
| `curl_grad_antisymm` | Without symmetry it can: the hypothesis is needed |
| `hasDerivAt_line`, `hasDerivAt_partial_fderiv`, `hasDerivAt_gradOf` | Partial derivatives of `χ` and of `∇χ` from Mathlib's `fderiv` |
| `hasCurl_add` | Adding a potential with zero curl leaves the field unchanged |
| `hasCurl_gauge` | **Gauge invariance of `F`**: `A + c∇χ` has the field of `A`, for `C²` `χ` |
| `gauge_keeps_field` | The local gauge change maps solutions to solutions and keeps `F` |
| `hasCurl_const` | A constant potential has no field |
| `magneticPotential_add_smul`, `hasCurl_magnetic` | `A = (b/2)(x¹γ₂ − x²γ₁)` has the uniform field `b iσ₃` |
| `hasCurl_magnetic_ne_zero` | For `b ≠ 0` that field is not zero |
| `zitterInField_rephase` | An extra frame rotor `R(κτ)` shifts P4's frequency from `ω` to `ω + κ` |
| `ZitterInField.freq_unique` | P4 fixes `ω` for a frame that is invertible at some time |
| `zitterInField_spin_rotor` | `S R(κτ)` obeys P4 in zero field ⇔ `κ = ω` |
| `mdot_sub_left`, `planeWave_line` | Along `x = τv` a plane wave is `S R(2p·v τ/ħ)` |
| `planeWave_rate` | In a constant potential the rate along the worldline is `2(m + eA₀·v)/ħ` |
| `planeWave_P4_covariant` | The frame obeys P4 with `F = 0` and `ω = 2(m + eA₀·v)/ħ` |
| `planeWave_P4_iff` | **P4 with `ω = 2m/ħ` ⇔ `e A₀·v = 0`** |
| `planeWave_P4_fails` | For `e ≠ 0`, a field-free constant potential and a solution in it that fail P4 |
| `mixAmp_mem_even`, `mixAmp_anticomm_B` | The amplitude `cosh α + sinh α γ₂γ₀` is even; `B` flips the sign of `α` |
| `mixedWave_split` | `R(θ)V` is a positive- plus a negative-frequency plane wave |
| `mixedWave_norm` | `ψψ̃ = 1`: `ρ = 1`, `β = 0` |
| `mixedWave_current` | The current `cosh 2α γ₀ + sinh 2α (cos θ γ₂ − sin θ γ₁)` circulates |
| `mixedWave_solves` | `R(2m x⁰/ħ)(cosh α + sinh α γ₂γ₀)` solves the free equation |
| `γ20_ne_zero` | `γ₂γ₀ ≠ 0` |
| `mixedWave_not_P4` | **For `α ≠ 0`, `ω ≠ 0`, no `R(κτ)V` obeys P4 in zero field** |

## Energy-momentum tensors and P5 — `Tetrode.lean`

| Theorem | Meaning |
| --- | --- |
| `reverse_current`, `η_mul_self`, `conj_rotor_γ0`, `rotor_B_mul`, `B_mul_B_mul` | Algebraic helpers |
| `tetrode_gauge` | **The Tetrode tensor is gauge invariant** under `ψ ↦ ψR(χ)`, `A ↦ A + (ħ/2e)∇χ` |
| `planeWave_current` | Along a plane wave `ψγ₀ψ̃ = Sγ₀S̃ = v` |
| `tetrode_planeWave_kinetic` | For any plane wave in a constant potential, `T_ν = (p − eA₀)_ν v` |
| `tetrode_planeWave` | **For a solution, `T_ν = m v_ν v`**: energy-momentum flows along `v` |
| `lorentz_one` | The identity rotor fixes every vector |
| `tetrode_rest` | In the rest frame `T_0 = m γ₀`, `T_k = 0`: the momentum density is zero |
| `tetrode_wrongEnergy` | A non-solution (energy `2m`) has `T_0 = 2m γ₀`: the equation matters |
| `pd`, `curl3` | Partial derivatives and the curl on `ℝ³` |
| `continuous_pd`, `hasCompactSupport_pd`, `integrable_coord_mul` | Regularity for the integrals |
| `integral_coord_mul_pd` | Integration by parts: `∫ xᵢ ∂ⱼf = −δᵢⱼ ∫ f` |
| `integral_cross_curl_aux`, `integral_cross_curl` | **`∫ x × (∇×s) = 2 ∫ s`** for compactly supported `C¹` `s` |
| `belinfante_angular_momentum` | The flow `½∇×s` carries orbital angular momentum `∫ s`: the spin |
| `belinfante_moment` | The current `(e/m)∇×s` has moment `(e/m)∫ s`: `g = 2` |
| `belinfante_nonvacuous` | A compactly supported smooth `s` with `∫ s ≠ 0` exists |
| `belinfante_ratio` | The current is `2e/m` times the momentum at every point |

## Spinors with `ψψ̃ = 0` — `Singular.lean`

| Theorem | Meaning |
| --- | --- |
| `relVec`, `reverse_relVec`, `relVec_sq`, `relVec_smul` | Relative vectors `n·σ`: `ñ = −n`, `n² = |n|²` |
| `spatialRotor`, `spatialRotor_mem_even`, `spatialRotor_smul` | Quaternions `d₀ + d₁γ₂γ₁ + d₂γ₃γ₂ + d₃γ₃γ₁` |
| `spatialRotor_mul_reverse`, `reverse_spatialRotor_mul`, `spatialRotor_comm_γ0` | `VṼ = ṼV = |d|²`; spatial rotors commute with `γ₀` |
| `spatialRotor_conj_σ3` | `Vσ₃Ṽ` is the third column of the rotation matrix |
| `exists_spatialRotor_to` | Every unit relative vector is `Wσ₃W̃` for a unit spatial rotor |
| `spinorOf_revMul`, `mulRev_eq_revMul` | `ψ̃ψ = ψψ̃` for every spinor |
| `hermVec`, `spinorOf_herm` | `ψ†ψ = γ₀ψ̃γ₀ψ = J⁰ + h·σ` |
| `vec_γ0_anticomm` | `jγ₀ + γ₀j = 2j⁰` |
| `singular_cayley` | `ψψ̃ = 0` gives `ψψ†ψ = 2J⁰ψ` |
| `singular_iff` | **`ψψ̃ = 0` ⇔ `ψn = ψ` for a unit relative vector `n`** |
| `Pplus`, `Pplus_mul_reverse`, `Pplus_mul_Pplus` | The idempotent `½(1 + σ₃)`, with `P P̃ = 0` |
| `spinorOf_mul_Pplus` | `ψ ½(1 + σ₃) = q ½(1 + σ₃)` with `q` a quaternion |
| `conj_Pplus` | `W ½(1 + σ₃) W̃ = ½(1 + Wσ₃W̃)` |
| `singular_factor` | **`ψψ̃ = 0` ⇔ `ψ = λ V ½(1 + σ₃) W̃`, `λ ≥ 0`, `V`, `W` unit spatial rotors** |
| `singular_factor_current` | Its current is `(λ²/2)(γ₀ + Vγ₃Ṽ)` |
| `one_not_fixed` | `1` is fixed by no unit `n` (`½(1 + σ₃)` is singular by `Pplus_mul_reverse`) |

## The spin group — `SpinGroup.lean`

| Theorem | Meaning |
| --- | --- |
| `spatialRotor_mem_spin` | A unit quaternion is a product of two unit spatial vectors, so a rotor |
| `quaternion_of_comm_γ0` | An even element commuting with `γ₀` is a quaternion |
| `vec_γ0_vec` | `aγ₀a = 2a⁰ a − a² γ₀` |
| `boost_to` | For `v² = 1`, `v⁰ > 0`, the boost `(γ₀ + v)γ₀/|γ₀ + v|` is a rotor taking `γ₀` to `v` |
| `mem_spinGroup_iff` | **`R ∈ spinGroup Q` ⇔ `R` even with `RR̃ = 1`** |
| `spin_orthochronous` | **Every rotor keeps `γ₀` future-pointing** |
| `canonical_form_spin` | The canonical form's `R` is a proper orthochronous rotor |
| `singular_factor_spin` | `ψψ̃ = 0` ⇔ `ψ = λ V ½(1 + σ₃) W̃` with `V`, `W` rotors commuting with `γ₀` |
| `I_not_spin`, `γ0_not_spin` | `I` (`IĨ = −1`) and `γ₀` (odd) are not rotors |

## The Takabayasi angle beyond plane waves — `Takabayasi.lean`

| Theorem | Meaning |
| --- | --- |
| `HasPartial.add`, `HasPartial.const_smul` | Weak partial derivatives are linear |
| `DiracHestenes.add`, `DiracHestenes.smul` | The free Dirac–Hestenes equation is linear |
| `mixedSign_solves` | `ψ = R(2m x⁰/ħ) + s I R(−2m x⁰/ħ)` solves the free equation |
| `mixedSign_eq`, `mix_mulRev`, `mixedSign_mulRev` | Its bilinear: `ψψ̃ = (1 − s²) + 2s cos(2m x⁰/ħ) I` |
| `takabayasi_any` | **For every `β ∈ (−π, π)`, a free solution has `ψψ̃ = (1 + tan²(β/2)) e^{Iβ}` at the origin** |
| `mix_add_rev` | `ψ + ψ̃ = 2cos(θ/2)(1 + I)` for `s = 1` |
| `mixedSign_singular` | **With `s = 1`: `ψψ̃ = 2e^{Iπ/2}` at the origin; `ψψ̃ = 0` and `ψ ≠ 0` at `x⁰ = πħ/4m`** |
| `exists_angle` | `u² + v² = 1` ⇒ `u = cos φ`, `v = sin φ` for some `φ` |
| `boost3`, `boost3_mem_spin`, `boost3_momentum` | `L = 5/4 + (3/4) γ₃γ₀` is a rotor; `L R(2p·x/ħ)` solves with `p = m (17/8, 0, 0, 15/8)` |
| `boost3Mom_positive` | For `m > 0`: `p⁰ > 0` and `p² = m²` |
| `twoWave_solves` | The rest wave plus the boosted wave solves the free equation |
| `two_mulRev`, `twoWave_mulRev` | Its bilinear: `ψψ̃ = (2 + (5/2) cos φ) + (3/2) sin φ I` |
| `twoWave_any` | **For every `β` and `m ≠ 0`, at some point `ψψ̃ = (9/(10 − 8 cos β)) e^{Iβ}`** |
| `twoWave_any_positive` | For `m > 0` both waves lie on the positive mass shell, so every `β` occurs with positive energy |
| `twoWave_pi` | `ψψ̃ = ½ e^{Iπ}` at some point |
| `twoWave_nonsingular` | `ψψ̃ ≠ 0` everywhere |

## P4 in the eikonal limit — `Eikonal.lean`

| Theorem | Meaning |
| --- | --- |
| `lorentz_core` | Algebra: symmetric `H` and `p · ∂_μp = 0` give `Σ p^μ ∂_μp = e F·p` |
| `kinMom`, `hasDerivAt_kinMom`, `kinMom_deriv_sum` | The kinetic momentum `p = ∇S − eA` and its derivative along a curve |
| `shell_deriv` | Differentiating `p² = m²`: `p · ∂_μp = 0` |
| `eikonal_lorentz` | **Hamilton–Jacobi `(∇S − eA)² = m²` ⇒ `v̇ = (e/m) F·v` along any curve tangent to `v = p/m`, in every gauge** |
| `eikonal_phase_rate` | Along the flow, `2S/ħ` turns at `2(m + eA·v)/ħ` |
| `eikonal_spin_free` | `p L = m L γ₀` ⇒ `p (LW) = m (LW) γ₀` for any `W` commuting with `γ₀` |
| `wkbWave`, `hasPartial_wkbWave` | `ψ = L R(2S/ħ)` and its partial derivatives |
| `wkb_residual` | `∇ψ iσ₃ħ − eAψ − mψγ₀ = (ħ(∇L)iσ₃ + (∇S − eA)L − mLγ₀) R(2S/ħ)` |
| `wkb_iff` | **The coupled equation for `L R(2S/ħ)` ⇔ `(∇S − eA)L − mLγ₀ = −ħ(∇L)iσ₃`** |
| `eikonal_hamiltonJacobi` | `(∇S − eA) L = m L γ₀`, `L ≠ 0` ⇒ `(∇S − eA)² = m²` |
| `shell_not_automatic` | With `S = 0`, `A = 0`: `p² = 0`, so Hamilton–Jacobi is a real condition |
| `crossedA`, `crossedS`, `crossed_shell` | `A = (0, x⁰ − x³, 0, 0)`, `S = m x⁰ + e²(x⁰ − x³)³/6m` solve Hamilton–Jacobi everywhere |
| `crossed_field` | Its field `γ₀∧γ₁ + γ₃∧γ₁` is not zero |
| `crossed_lorentz` | `eikonal_lorentz` in that field |
| `sum_basis`, `line_coord`, `crossedS_line`, `crossedS_fderiv`, `crossedS_contDiff`, `crossedA_differentiable` | Helpers |

## P4 at first order in `ħ` — `Transport.lean`

| Theorem | Meaning |
| --- | --- |
| `Pγ0`, `Pγ0_comm_sub`, `γ0_mul_Pγ0`, `Pγ0_mul_comm`, `Pγ0_smul`, `Pγ0_neg` | `P(W) = ½(W + γ₀Wγ₀)`, the part commuting with `γ₀`; it kills `γ₀Z − Zγ₀` |
| `reverse_eikonal` | `pL = mLγ₀` ⇒ `L̃p = mγ₀L̃` |
| `solvability` | **If `pL₀ = mL₀γ₀` and `pL₁ − mL₁γ₀ = −(∇L₀)iσ₃` has a solution, then `P(L̃₀∇L₀) = 0`** |
| `γup_anticomm`, `γup_mul_vec`, `nabla_split` | `γ^μw + wγ^μ = 2w^μ`; `∇v = ∇·v + ∇∧v` |
| `transport_core` | **`vL = Lγ₀`, its derivative, `LL̃ = ρ ≠ 0`, `P(L̃∇L) = 0` ⇒ `2(v·∇)L = −(∇v)L`** |
| `divKin`, `transport_field` | Along the flow of `v = (∇S − eA)/m`: `L̇ = (e/2m)FL − ½(∇·v)L` |
| `reverse_curl`, `exists_dual_one`, `hasDerivAt_of_smul_one` | Helpers: `F̃ = −F`; extracting a real derivative |
| `semiclassical_P4` | **`R = ψ/√ρ` obeys `Ṙ = (e/2m)FR − (ω/2)R iσ₃`, `ω = 2m/ħ`, in the gauge `e A·v = 0`: P4 with `g = 2`** |
| `crossed_kinMom`, `crossedL`, `crossedρ`, `crossedL_eikonal`, `crossedL_norm`, `crossedL_differentiable`, `crossedL_line`, `crossedL_fderiv`, `crossedL_P` | An amplitude for the crossed field with spin rate `κ` |
| `crossedL_solv_iff` | **Its solvability condition holds exactly when `κ = e/2m`** |
| `crossed_semiclassical` | Every hypothesis of `semiclassical_P4` holds there, with `F ≠ 0` |

## The Belinfante term, derived — `Belinfante.lean`

| Theorem | Meaning |
| --- | --- |
| `wedgeSum`, `spinVec`, `dspin`, `hasPartial_spinVec` | `Σ γ^ν ∧ X_ν`; the spin vector `s = (ħ/2)ψγ₃ψ̃` and its partial derivatives |
| `HasPartial.mem_even` | Partial derivatives of an even field are even |
| `polar_vec` | `yγₖz̃ + zγₖỹ` is a vector for even `y`, `z` (`k = 0, 3`) |
| `skew_core` | The algebra behind `tetrode_skew`, with the bilinears as atoms |
| `tetrode_skew` | **For a solution, `Σ γ^ν ∧ T_ν = I(∇∧s)`: the antisymmetric part of the Tetrode tensor is the curl of the spin, in any field** |
| `adjoint`, `IsSymmetric` | `T̄(γ_ν) = Σ_λ (γ_ν·T_λ) γ^λ`; `T_{μν} = T_{νμ}` |
| `tensor_split` | For vector-valued `T`: `T_ν + ½(Σ γ^λ ∧ T_λ)·γ_ν = ½(T_ν + T̄_ν)` |
| `adjoint_comp`, `isSymmetric_add_adjoint`, `adjoint_add`, `frame_expand`, `adjoint_of_symmetric` | `γ_μ·T̄_ν = γ_ν·T_μ`; `T + T̄` is symmetric; a symmetric `T` is its own adjoint |
| `spatialCurl`, `improvement`, `improvement_momentum` | **The improvement `½(I∇∧s)·γ_ν` has momentum density `½∇×s`** |
| `dotT`, `superpot`, `superpot_add_left`, `superpot_add_right`, `superpot_smul_left`, `superpot_smul_right`, `superpot_antisymm` | The superpotential `K(a, b) = −½(a·Is)·b` of the spin trivector, bilinear and antisymmetric in `a, b` |
| `improvement_eq_div` | The improvement is `Σ_λ ∂_λ K(γ^λ, γ_ν)`: Belinfante's form |
| `belinfanteT`, `tetrode_vec`, `dspin_vec` | `T_B = T + ½(I∇∧s)·γ_ν`; `T_ν` and `∂_μ s` are vectors |
| `belinfante_split` | **`T_B = ½(T + T̄)`, the symmetric part of the Tetrode tensor** |
| `belinfante_symmetric` | **`T_B` is symmetric** |
| `belinfante_momentum` | **`T̄_B(γ₀) = T̄(γ₀) + ½∇×s`** |
| `belinfante_derived` | **All of the above at every point of a solution of the coupled Dirac–Hestenes equation** |
| `slice`, `spatial`, `slice_add_smul`, `differentiable_slice`, `pd_slice`, `hasPartial_vec`, `spatialCurl_slice` | The slice `x⁰ = t` and the spatial curl `curl3` of `Tetrode.lean` |
| `belinfante_slice` | **On a slice, the Belinfante flow is `½ curl3 s⃗`, the field of `belinfante_angular_momentum`** |
| `boost1`, `boost1Mom`, `boost1_mem_even`, `boost1_momentum`, `sideWave`, `sideWave_solves`, `sidePoint` | A rest wave plus a positive-energy wave moving along `x¹` |
| `tetrode_not_symmetric` | **There `∇×s = (0, 0, 75m/32, 0)` and the Tetrode tensor is not symmetric** |
| `γup_mul_I`, `sum_η_γup`, `B_γ0_mul`, `B_γ3_mul`, `comm_I_mul`, `vec_I_mul`, `γ_I_mul`, `B_mem_even` | Helpers |

## Laue's theorem: a free field cannot hold itself together — `Laue.lean`

| Theorem | Meaning |
| --- | --- |
| `dt`, `Localized`, `Localized.hasDerivAt`, `Localized.dt_eq`, `Localized.continuous_dt`, `Localized.continuous`, `Localized.slice`, `Localized.compact`, `Localized.dt_supp`, `Localized.coord_mul`, `Localized.dt_coord_mul` | Time derivative; a `C¹` field on `ℝ × ℝ³` vanishing outside a compact set `K` |
| `integrable_slab`, `slab_ftc`, `integral_pd` | `∫ₐᵇ ∫ ∂ₜF = ∫F(b) − ∫F(a)`; `∫ ∂ₖf = 0` |
| `Tensor`, `Conserved`, `Traceless` | A stress-energy tensor `T^{μν}(t, x)`; `∂_μ T^{μν} = 0`; `T^{00} = Σ T^{kk}` |
| `slice_virial` | **`∫ xⁱ ∂ₜT^{0j} = ∫ T^{ij}`** (the virial identity) |
| `laue_virial` | **If `T^{0j}` is periodic in time, the time-averaged stress `∫∫ T^{ij}` is zero** |
| `energy_const` | The total energy `∫T^{00}` is constant |
| `laue` | **Laue: a localized, conserved, traceless, time-periodic tensor with `T^{00} ≥ 0` is zero** |
| `pd_slice_eq`, `Maxwell`, `emEnergy`, `maxwellT` | The vacuum Maxwell equations (`c = 1`, no sources) and Maxwell's stress-energy tensor |
| `maxwellT_traceless`, `maxwellT_energy_nonneg`, `maxwellT_energy_eq_zero`, `maxwellT_localized` | It is traceless, its energy density is `≥ 0` and zero only where `E = B = 0` |
| `maxwellT_conserved` | **It is conserved, proved from Maxwell's equations (Poynting's theorem and momentum balance)** |
| `maxwell_laue` | **A localized, time-periodic, source-free Maxwell field is zero everywhere: no self-held electron made of a free field** |
| `maxwell_uniform`, `maxwell_not_ramp`, `maxwell_uniform_energy`, `maxwell_uniform_not_localized` | Non-vacuity: a uniform field solves `Maxwell` (with energy `½`) and is not localized; `E = (t, 0, 0)` does not solve it |
| `not_conserved_growing`, `not_localized_const`, `laue_needs_traceless` | Non-vacuity: `Conserved` and `Localized` reject something; a static dust bump is localized, conserved and positive but not traceless, so `laue` needs the trace condition |

## Dirac's aether gauge — `Aether.lean`

| Theorem | Meaning |
| --- | --- |
| `mdot_pos_of_timelike` | A future-pointing timelike and a future-pointing causal vector have positive product (reverse Cauchy–Schwarz) |
| `mdot_future_pos`, `one_le_mdot_future` | Two future-pointing unit vectors have product `≥ 1`, so positive |
| `lorentz_basis0_unit` | `Rγ₀R̃` is a unit vector |
| `planeWave_P4_diracGauge` | **In Dirac's 1951 aether gauge `eA = c·v` (`c ≠ 0`), P4 at `ω = 2m/ħ` fails along every plane wave** |
| `diracGauge_exists` | Non-vacuity: a plane wave solves the coupled equation in a constant potential with `eA₀ = c v` |

## Charge circulates twice as strongly as momentum — `Circulation.lean`

| Theorem | Meaning |
| --- | --- |
| `pauli`, `reverse_pauli`, `pauli_comm_γ0`, `pauli_current`, `pauli_takabayasi` | Pauli spinors `q⁰ + qᵏ iσₖ`: they commute with `γ₀`, their current is `ργ₀` (at rest), their Takabayasi angle is `0` |
| `pauliSpinDeriv`, `pauli_dspin_core`, `pauli_dS_core`, `div_I_γ0`, `pauliPartials`, `hasPartial_pauli` | The algebra: `∂S = I(∂s)γ₀`, and `∇·(I w γ₀) = ∇×w` for spatial `w` |
| `spinDensity_div` | **For a Pauli field, `∇·S = ∇×s`** |
| `gordon_twice_belinfante` | **The Gordon spin current `(e/m)∇·S` is `2e/m` times the Belinfante momentum `½∇×s`, at every point** |
| `moment_of_flow` | **A current `κ · ½∇×s` has moment `(κ/2)∫s`** |
| `comoving_charge_g1` | **Charge carried with the momentum (`κ = e/m`) has moment `(e/2m)∫s`: `g = 1`** |
| `comoving_ne_gordon`, `comoving_ne_gordon_flow` | That differs from Dirac's `(e/m)∫s` whenever `e, m, ∫s ≠ 0`; stated for the flows themselves |
| `twistField`, `twistField_diff`, `twistField_curl` | Non-vacuity: for `ψ = 1 + x¹ iσ₁` both flows are nonzero at the origin |

## A light-speed charge radiates — `Radiation.lean`

| Theorem | Meaning |
| --- | --- |
| `lienard` | Liénard's radiated power `(2/3)e²(a² − (β×a)²)/(1 − β²)³`: an input from classical electrodynamics, not derived |
| `lienard_rest`, `lienard_accel` | Non-vacuity: zero for an unaccelerated charge at rest, positive for an accelerated one |
| `circle`, `circleVel`, `circleAcc`, `hasDerivAt_circle`, `hasDerivAt_circleVel` | Uniform circular motion; its velocity and acceleration, by differentiation |
| `circlePower`, `circle_lienard` | **On a circle at speed `v = rω` the power is `(2/3)e²v⁴/(r²(1 − v²)²)`** |
| `tendsto_pow_div_one_sub_sq_sq` | `c v⁴/(1 − v²)² → ∞` as `v → 1⁻`, for `c > 0` |
| `circlePower_tendsto` | **It tends to `∞` as `v → 1⁻`** (at `v = 1` the formula has no value) |
| `zitterTurnEnergy`, `zitter_energy_per_turn` | **On the zitter circle `r = ħ/2m`, with `e² = αħ`, one turn radiates `(8π/3)αm v³/(1 − v²)²`** |
| `zitter_radiates_rest_energy` | **At `v = 9/10` that is more than `mc²` per turn** |
| `zitterTurnEnergy_tendsto` | **And it tends to `∞` as `v → 1⁻`** |

## Kinematics of a resonance search — `Resonance.lean`

| Theorem | Meaning |
| --- | --- |
| `restEnergy` | The photon's energy in the electron's rest frame, `p·k / m` |
| `restEnergy_rest`, `restEnergy_lorentz` | It is `k⁰` for an electron at rest, and the same in every frame |
| `mdot_pos_of_timelike_lightlike` | A massive future-pointing `p` and a nonzero future-pointing lightlike `k` have `p·k > 0` (from `mdot_pos_of_timelike`) |
| `invariant_mass_sq` | `(p + k)² = m² + 2m E`, `E` the rest-frame photon energy |
| `absorption_forbidden` | **A free electron cannot absorb a photon: `(p + k)² > m²`** |
| `absorption_hypotheses_sharp` | Non-vacuity: the hypotheses hold for an electron at rest and a photon, and none can be dropped (spacelike `k`, past-pointing `k` or `p`, `m = 0`) |
| `invariant_mass_of_restEnergy` | At rest-frame energy `n m` the invariant mass is `√(1 + 2n) m` |
| `deBroglie_invariant_mass` | **At rest-frame energy `m` the invariant mass is `√3 m`** |
| `resonance_invariant_mass` | **At rest-frame energy `2m` the invariant mass is `√5 m`** |
| `beamElectron`, `headOnPhoton`, `Q_beamElectron`, `Q_headOnPhoton` | An electron of rapidity `η` along `γ₁`; a photon of energy `E` meeting it head-on |
| `headOn_restEnergy` | **Head-on, the rest-frame energy is `γ(1 + β)E = e^η E`** |
| `boost_lorentz_plane` | The boost of rapidity `α` acts on the `γ₀γ₁` plane as the hyperbolic rotation |
| `headOn_to_rest` | **The boost by `−η` turns the head-on collision into a photon of energy `e^η E` on a free electron at rest** |
| `headOn_energy_at` | Reaching rest-frame energy `a ≠ 0` with photons of energy `E` needs electron energy `(a/E + E/a) m / 2` |
| `headOn_energy` | The case `a = 2m`: `(2m/E + E/2m) m / 2` |
| `restEnergy_reachable` | Non-vacuity: rapidity `log(a/E)` reaches any `a > 0` for any `E > 0` (head-on when `E < a`) |
| `resonance_reachable` | The case `a = 2m` |
| `xray_beam_energy_deBroglie` | **`10 keV` photons with `m = 511 keV` reach `m` at beam kinetic energy exactly `12.55005 MeV`** |
| `xray_beam_energy` | **`10 keV` photons with `m = 511 keV` reach `2m` at beam kinetic energy exactly `25.6036 MeV`** |
| `crossingRate`, `crossingRate_lab` | The rest-frame rate `sinh η / d` at which an electron passes atoms spaced `d`; `γ` times the lab rate `v/d` |
| `channeling_resonance` | **It matches a clock of energy `n m` exactly when the momentum is `n m² d / h`** |
| `crossingRate_rest` | Non-vacuity: an electron at rest passes no atoms |
| `channeling_momenta` | **Si `⟨110⟩`, `d = 384 pm`: `80.87 MeV/c` for de Broglie's clock, `161.75 MeV/c` for the zitter clock** |

## The point-charge dilemma — `Darwin.lean`

| Theorem | Meaning |
| --- | --- |
| `integral_sin_mul_cos_turn`, `turn_average` | Over a turn, `a cos²θ + 2b sin θ cos θ + c sin²θ` averages to `(a + c)/2` |
| `ringPoint` | The point `r(cos θ u + sin θ v)` on the ring spanned by `u, v` |
| `ring_smear` | **A potential felt round the ring is raised, on average, by `(r²/4)(uᵀHu + vᵀHv)`, `H` its Hessian** |
| `ring_smear_isotropic` | **For `H = λI` and unit `u, v` that is `(r²/6) tr H = (r²/6)∇²V`** |
| `diracDarwin` | Dirac's Darwin coefficient `ħ²/8m²`: an input from the Foldy–Wouthuysen expansion, not derived |
| `ring_darwin_third` | **At `r = ħ/2m` the ring gives `ħ²/24m²`, a third of Dirac's, and never equals it** |
| `zitter_phase_decouples` | **Under P4, `R₀ rotor(ωτ)` is a solution ⇔ `Ṙ₀ = (e/2m) F R₀`: the zitter phase drops out (the dilemma's second horn)** |
| `point_charge_dilemma` | **Every orbit has `g = 1` and none has Dirac's moment; a ring of radius `ħ/2m` smears by a third of the Darwin term, never the full one (the first horn)** |

## Free mass and classical moment tests

The first row lives in `MassFreedom.lean`. The rest use the `MassAndMoment` namespace
and units ħ = c = 1. The static comparison assumes spin projection 1/2.

| Theorem | Meaning |
| --- | --- |
| `change_mass`, `every_positive_mass`, `free_mass_not_unique` | Complete free modes at one positive mass work at any positive mass with the same coefficients. A nonzero standard rest solution exists at each mass for ħ ≠ 0. |
| `no_minimum_without_support`, `gap`, `radial_minimum`, `any_mass` | The trial ring with neutral support has a unique radial minimum at R = 1/m for m² = 2κ. Setting κ fits any positive mass. Without support, doubling the radius lowers the energy. |
| `moment_and_smear` | At that minimum half the energy is neutral. A nonzero loop charge gives g = 2 and 4/3 of Dirac's isotropic Darwin coefficient. |
| `deficit`, `moment_bound`, `incompatible` | Sum of squares and speed bound give g² ≤ 3D for any normalized single-sign flow with the stated integrability. D is the ratio of classical isotropic smearing to the reference coefficient. |

## Rotating correlations and transition amplitudes

In `CorrelationCircle.lean` names are relative to `Zitter.CorrelationCircle`.

| Theorem | Meaning |
| --- | --- |
| `heisenberg`, `displacement_deriv`, `energy_shift` | Rest velocity solves the Heisenberg equation in phase, has an oscillatory primitive for nonzero frequency and is insensitive to a scalar Hamiltonian shift. |
| `kk`, `ak`, `same_correlation`, `at_any_phase`, `displacement_square`, `displacement_anti` | Displacement and velocity share two-phase products. Simultaneous displacement products and mixed moments are phase-independent. |
| `zero_mean`, `diagonal`, `xy`, `yx`, `polarization` | Mean velocity vanishes. Transverse correlations are cos θ on the diagonal and ±s sin θ off it for polarization s. |
| `rest_axes`, `radial_correlation` | For spin up the two columns are the rest frame axes. Scaling the first by the inverse frequency gives the model's radial vector. |
| `project_pos`, `projection`, `no_classical_velocity` | Projecting each velocity to positive rest energy kills it. The three equal-time second moments each equal one, incompatible with simultaneous bounded classical velocity components. |
| `moments`, `electric_limit` | Operator moments give q/(2m) and 1/(8m²) in natural units. The latter also comes from the small-transfer curvature of the normalized overlap. |
| `rotated_eq`, `rotated_eigen`, `spinor_circle`, `angle` | The displacement generator yields a normalized eigenvector. Its Breit overlaps give the same circle at a kinematic angle. |

In `TwoWavelengths.lean` names are relative to `Zitter.TwoWavelengths`.

| Theorem | Meaning |
| --- | --- |
| `eigen`, `norm_sq`, `transition` | Direct matrix calculation of the charge and transverse current between normalized positive-energy modes at opposite momenta. |
| `classical`, `violation`, `no_common_flow` | A single positive probability law with bounded transverse speed obeys 2J(Q)² + F(2Q) ≤ 1. The specified free transition amplitudes violate it for every nonzero transfer. |

## Helical currents and energy-momentum

In `BoostedPair.lean` and `PairTensor.lean` names are relative to `Zitter.CorrelationCircle`.
The tensor uses the real free canonical bilinear of commuting complex waves.

| Theorem | Meaning |
| --- | --- |
| `flip_energy`, `pair_current`, `pair_norm`, `pair_null_iff` | For the specified spinors, the Minkowski square of the current is (m/E)² times the squared weight imbalance. |
| `boosted_pair`, `null_examples`, `phase_rates` | Unit amplitudes give a nonzero null current in the boosted direction. A single mode does not. The rates 2E and 2m²/E agree only at rest. |
| `paired_solution`, `paired_current_field`, `helix_tangent` | An exact free PDE solution gives a current proportional to the boosted zitter velocity throughout spacetime. The boosted helix is a streamline. |
| `opposite_flux`, `paired_zero_tensor`, `rest_energy_density` | Interference cancels in the canonical tensor for opposite four-momenta. The balanced example has zero tensor. A positive rest wave has energy density m. |
| `current_square`, `tensor_factor`, `null_forces_zero_tensor` | The matrix Fierz identity and m T^μ_ν = (ψ̄ψ) k^μ k_ν imply that a null current forces zero tensor for any massive free ±k pair, pointwise. |
| `positive_interference` | Two positive-energy modes at mass 4 give current (2,2,0,0) and energy density 12 at the origin. The opposite-four-momentum hypothesis matters. |
| `positive_null_phases` | For two positive-energy modes of positive mass and nonzero individual densities, at most two relative phases of unit modulus give a null current. |

## Positive-energy packet on a prescribed ring

The following names live in `Zitter.PositiveRing`. Units are ħ = c = 1, with energy
measured in units of the spectral decay scale. The companion draft supplies the
three-dimensional spherical reduction and spatial Fourier estimates.

| Theorem | Meaning |
| --- | --- |
| `shell_solution` | The positive-energy plane-wave column has nonzero upper entry and solves the free matrix PDE at every momentum on the massive shell. |
| `angular`, `det_bound` | Integrating the reduced angular weight and its radial moment gives a two-by-two system with determinant magnitude at least 1/(8s²) when s = pR ≥ 2. |
| `match_ring`, `uniform_misses` | The two adjustable coefficients match the required trace at every such shell. A uniform weight alone fails at s = π. |
| `spectrum`, `envelope_power` | The energy integral gives exp(−iE₀t)/(1+it)² with squared modulus 1/(1+t²)². |
| `tangent_current`, `tangent_zero_iff`, `ring_energy` | A nonzero envelope gives a nonzero null current. At fixed azimuth the canonical time column for the given envelope is the current times E₀ + 2/(1+t²). |
| `packet_trace`, `packet_helix`, `cutoff` | The reduced angular and energy integrals on the ring give a current tangent to the helix and positive energy density at all finite times. E₀ = √(m² + 4/R²) works for any m,R > 0. |
| `mean_speed_bound`, `speed_examples` | Given the scalar Plancherel relation, probability-weighted mean squared speed is at most 1 − (m/mean energy)². Unit columns realize both local speed endpoints. |
| `residence_bound` | The two spectral estimates in the paper bound the mean probability in a tube of minor radius δ over N light-speed turns by 2δ times mean energy divided by √N. |

## Maxwell–Dirac scaling and stationary balance

In the following tables names are relative to `Zitter.SelfField`.
The [self-field draft](paper/self-field.pdf) uses a = q²/(4π), written g in Lean.
For a stationary, isolated classical wave in units ħ = c = 1, write S for the
integrated scalar density, P for the gradient norm, K for the kinetic expectation,
U for the full self-interaction expectation and C for the mean Coulomb potential.
The phase convention is exp(−iωt), with zero potential at infinity.

| Theorem | Meaning |
| --- | --- |
| `dilate_current`, `dilate_charge`, `dilate_dirac`, `MaxwellSource.dilate` | The spacetime dilation preserves the integrated charge at the corresponding time and solves the coupled matrix and Lorenz-gauge Maxwell equations at the rescaled mass. |
| `coupled_change_mass`, `coupled_mass_not_unique` | Existence at any one positive mass gives existence at all positive masses, even with charge fixed. |
| `same_profiles_iff`, `dilation_criterion`, `mass_one_iff`, `profile_mass_not_unique` | Rescaled fields at mass one classify positive dilations. The PDEs and normalization are reversible under this map. No predicate on those entire histories can single out a positive mass. |
| `dilate_strength`, `dilate_stress`, `dilate_stress_integral`, `dilate_decay` | The strength, both stresses and integrated four-momentum have degrees 2, 4 and 1. The hypotheses on derivatives and integrability survive. |
| `mass_window`, `dilate_spin_integral`, `dilate_angular`, `dilate_magnetons` | A window in mass units, spin, angular momentum including field and spin, and both moment ratios are unchanged. The current dipole itself scales inversely with mass. |
| `dilate_slab`, `dilate_action_bound`, `dilate_field_integral`, `dilate_traceGap` | At corresponding times the action bound in units of m², the time integral of field energy and the accumulated trace gap are unchanged. |
| `change_energy`, `energy_scale_not_unique` | At fixed ratio of bare mass to absolute energy, even zero, the full normalized histories in energy units and the ratios of momentum to energy are compatible with every positive absolute energy if they occur at all. |
| `weightedCharge_continuous`, `weightedCharge_limit`, `weightedCharge_strict`, `weightedCharge_unique` | For nonnegative unit density, weighting by 1/(1 + k²\|x\|²) gives a continuous strictly decreasing reading from 1 to 0 on k ≥ 0. Every interior value occurs exactly once. |
| `dilate_weightedCharge`, `one_ruler_selects_scale`, `matched_ruler`, `absolute_dipole_selects_scale` | An external inverse length and one weighted reading distinguish all sizes of a given profile. A nonzero absolute dipole can also select a scale. A ruler that follows the dilation cannot. |
| `dipole_controls`, `angular_controls`, `ruler_controls` | Identical density can give different dipoles, the spin term can have either sign, and doubling a test wave's inverse size increases a fixed half reading. |
| `null_source_example`, `zero_field_fails`, `charge_examples` | A nonlocalized massless column sources a quadratic potential. A zero potential fails for this source at q ≠ 0. Separate examples test spatial normalization. |
| `causal_current`, `pairSource_nonneg`, `pairSource_examples`, `coulombPair_scale` | The electric minus magnetic pair source is nonnegative. Its Coulomb integral scales linearly under normalized spatial dilation. |
| `mixed_test`, `dilation_test`, `compression_iff` | Symmetric differentiable quadratic and quartic forms, their scaling laws and the stationary test yield K = −U/2. |
| `Balance.frequency`, `Balance.flat`, `Balance.kinetic_test` | The signed reduced energy is mS at every scale on the fixed-mass compression path. The frequency is mS + U/2 and (1 − 2a)P² ≤ −ωU/2. |
| `Balance.sign`, `Balance.window`, `no_massless_balance` | The elementary potential bound gives ω < 0 and U > 0 for a < 1/2, ruling out m = 0. For m > 0, −m ≤ mS < ω. |
| `balance_example`, `balance_witness`, `no_free_balance` | The abstract vector hypotheses, including pair and screening estimates, hold simultaneously at every 0 < a ≤ 1/137. Zero coupling is impossible. The witness makes no PDE existence claim. |

## Coulomb and concentration estimates

Use dμ = ρ dx and v = j/ρ off the nodes. The paper supplies the weak tests,
the profile-to-Hilbert-space identifications and the resolvent representation.
The last five rows assume m > 0 and 0 < a ≤ 1/137 where electron bounds are used.

| Theorem | Meaning |
| --- | --- |
| `direction_bound`, `antisymmetric_bound`, `pair_coulomb`, `coulomb_from_centres` | The radial divergence test gives Φ ≤ P. Exchanging two independent points improves the mean estimate to 2C² ≤ P². |
| `current3_bound`, `field_cone`, `static_work`, `static_square`, `static_examples` | Causality bounds the vector potential by Φ. The matrix action has nonnegative work, although the magnetic term can increase the local norm. |
| `gradPair_product`, `magnetic_nonneg`, `magnetic_identity`, `poisson_bounds` | Weak Poisson tests give 0 ≤ U ≤ aC. The integrated squared potential norm is at most a²PC by a weighted magnetic cancellation. |
| `screened_balance`, `Balance.screened_sign`, `no_massless_screened` | The integrated estimate gives ω < 0 and U > 0 for a⁴ < 2. It excludes massless stationary profiles in this range. |
| `Balance.momentum_sq`, `Balance.scalar_defect`, `Balance.electron_bounds` | 145800 P² < m², 1 − S² < 1/140000 and −m < ω < −69999m/70000. |
| `speed_defect`, `Balance.electron_speed`, `Balance.electron_spread` | The mean squared current speed is below 1/140000. The RMS radius about any centre exceeds 3√145800 times r₀ = 1/(2m). |
| `ball_gap`, `ball_mass`, `Balance.electron_ball` | The radial test against x/max(R², ‖x‖²) bounds the fraction in a ball by (R/r₀)²/1166400 without a finite second moment. |
| `Balance.gap_identity`, `Balance.gap_bound`, `Balance.inverse_length` | The positive square root κ of m² − ω² lies between 1.7P and 1.8P. |
| `yukawa_square`, `hardy_bound`, `green_norm`, `green_density`, `Balance.electron_peak`, `peak_ball` | The Yukawa kernel norm and the matrix resolvent bound the peak density, then the fraction in any ball by (R/r₀)³/200000000. |

## Magnetic moment of the self-consistent wave

Let M = ∫(x × j)₃, J the mean angular projection and s the mean spin-matrix
expectation. The current moment is qM/2. The two magneton masses are m and
the magnitude of the reduced energy mS. Quantitative bounds use 0 < a ≤ 1/137.

| Theorem | Meaning |
| --- | --- |
| `moment_anticommutator`, `moment_identity`, `spin_average`, `sigmaZ_examples` | Testing the Hamiltonian against (x × α)₃ gives ωM = J + s/2 + aD with −1 ≤ s ≤ 1. Both spin endpoints occur. |
| `moment_cancellation` | Exchanging the two positions in the vector potential removes the distance in D and gives 2D² ≤ ∫‖v‖² dμ. |
| `Balance.quadratic_bounds`, `Balance.moment_ceiling`, `Balance.field_moment`, `anomaly_comparison` | At mean angular projection of magnitude ≤ 1/2, m times the magnitude of M is below 1 + a²/2. Even 0.00115 exceeds 43 times the allowed excess. |
| `squeeze_derivative`, `longitudinal_test`, `Balance.axial_kinetic` | Compression along the axis and the transverse spin flip relate the kinetic energy to spin-down probability and the longitudinal Coulomb average. |
| `component_weights`, `betaSpin_square`, `weighted_spin`, `betaSpin_examples`, `weighted_gordon` | Four-component matrix estimates and a weighted commutator control the spin contribution along the axis. |
| `rotation_rate`, `spin_average_bound`, `magnetic_average`, `gordon_estimate`, `Balance.energy_moment` | Under the definite-projection tests in m = 1 units, the moment in total-energy units lies below 1 − P²/10. |
| `pauli_current`, `choquard_coefficients`, `radial_coefficients` | The radial limiting equation and dilation test fix the three second-order coefficients 1/2, −1/18 and −4/9. They add to zero. |
| `branch_cancellation`, `no_field_control` | For ε² = 1 − ω², −ω ≥ 1/2, prescribed errors ≤ r and the moment identity, the bare deviation is ≤ ε⁴ + 6r. The energy-unit deviation from 1 − ε²/6 is ≤ ε⁴ + 7r. Omitting aD breaks the cancellation. |

## First variation and the sign of the fourth coefficient

In the axial sector with projection +1/2 use m = 1, τ = ε² = 1 − ω²,
ω < 0 and B = −M. The limiting profiles and first variations in
`RadialResponse` obey the equations in Section 10 of
[`self-field.tex`](paper/self-field.tex). Lean takes this system and
the endpoint and observable data as inputs. The analytic continuation
and reduction of the field equations are given in the paper.

| Result | Statement |
|---|---|
| `radial_response_examples`, `seed_ends_examples` | The vacuum Coulomb profile passes the local equations and a frozen potential fails. A positive decaying test profile passes the separate seed conditions and the zero seed fails. These are separate non-vacuity checks. |
| `charge_derivative`, `charge_increases`, `positive_field`, `potential_decreases`, `field_below_potential` | The enclosed number M(r) = rb increases, with 0 < b ≤ p and decreasing potential p. |
| `radial_tide`, `radial_shell_bounds`, `seed_decreases`, `seed_shape`, `seed_hessian` | Positivity and endpoint conditions force f′ < 0, 3b ≥ r²f², b/5 ≤ c ≤ b/2 and f″ − f′/r ≥ 0. |
| `choquard_slope`, `slope_ode`, `slope_increases`, `slope_crossing` | The radial Riccati equation forces −f′/f to increase weakly and its square to cross 1/3. |
| `opposite_radial`, `slope_covariance` | An independent average form gives ⟨p(f′/f)²⟩ ≤ 2/9 from the two means. |
| `shell_flux`, `response_flux` | Two exact radial derivatives give a second-moment identity and remove all spinor and electric monopoles and the magnetic response from the integrated coefficient. |
| `radial_comparison`, `shear_sign` | The two degree-two responses L and D are nonpositive by comparison with translations, given vanishing Wronskians at both ends. |
| `angular_bound`, `angular_control` | The remaining angular terms have coefficient ≤ 401/3000. Omitting the constraint on c permits a violation. |
| `local_deficit`, `seedNorm_pos`, `fourth_negative` | A pointwise bound by a total derivative yields C₄ ≤ −1093/189000 after integration and division by the positive seed norm. |
| `dipole_average`, `moment_projection`, `raw_split`, `projected_integral` | The polar averages give the projected radial densities and the numerator N₀/8 + N₁/2 + X₁ − H₂, independent of the magnetic octupole. |
| `leading_cancellation`, `moment_limit` | The seed gives X₀ = −N₀/2. Projected right derivatives and the moment identity determine the one-sided limit of (B−1)/τ². |
| `weak_moment_sign`, `eventual_deficit`, `coupling_limit` | The limit is C₄, so 0 < B < 1 − ε⁴/180 for sufficiently small ε > 0. In powers of the coupling a = εN the coefficient is C₄/N₀⁴. |
| `no_fixed_cutoff` | A polynomial with a negative limiting coefficient can already have positive excess at any prescribed nonzero coupling parameter. This tests what a limit alone implies. |

## Time-dependent energy and motion

These results in `Zitter.SelfField` start at the matrix and sourced Maxwell
equations with C² fields, ħ = c = 1. The tensor is the sum of the real
unsymmetrized gauge-covariant matter tensor and the Maxwell tensor, both
with upper indices. The decay conditions are in `Recurrent.lean`.
Write E for signed total energy and V for the space-time mean of the
squared current speed weighted by the normalized number density.

| Theorem | Meaning |
| --- | --- |
| `MaxwellSource.divergence`, `strength_cyclic`, `radiation_exchange` | The Lorenz condition, wave equation and commuting mixed derivatives give Maxwell stress divergence −q Fʲₖ jᵏ. |
| `radiation_trace`, `radiation_energy`, `MaxwellSource.no_empty_field` | Maxwell stress is traceless. Its energy is half the sum of six squares. Gauss's law forbids zero electromagnetic energy density on a whole charged slice. |
| `contracted_equation`, `matter_trace`, `matter_exchange` | The covariant matrix equation gives trace mψ̄ψ and matter stress divergence +q Fʲₖ jᵏ. |
| `coupled_conserved`, `coupled_trace`, `decaying_energy` | The local exchanges cancel. The total trace is mψ̄ψ. Total signed energy is conserved for the stated decay. |
| `of_compact`, `decay_examples`, `sine_window`, `recurrent_stress` | Integrable stress allows bounded sine windows. When a momentum component returns, the corresponding stresses integrate to zero. Compact support suffices, a nonzero constant fails. |
| `recurrent_trace`, `recurrent_energy`, `massless_recurrent`, `null_recurrent` | Return of all momentum densities after a positive interval gives E equal to m times the time average of ∫ψ̄ψ. Zero bare mass or a null current almost everywhere forces zero energy. |
| `speed_density_examples`, `speed_split`, `slab_charge`, `slab_split`, `recurrent_split`, `recurrent_speed` | The matrix identity applies even at nodes. On return the two nonnegative remaining squares give E² + m²V ≤ m². |
| `beta_extreme`, `scalar_saturation`, `pure_spatial_stress`, `recurrent_strict` | Saturating either scalar endpoint eliminates all spatial matter stress. Nonzero charge and m > 0 imply −m < E < m for a normalized returning configuration. |

## Finite-time bounds without a return

For duration P, B bounds the L¹ change of the momentum density and KP bounds
the integrated absolute diagonal stresses. The tail outside a cube of
half-width d is measured over the entire interval.

| Theorem | Meaning |
| --- | --- |
| `finite_trace`, `stress_escape` | A trace mismatch of at least εP forces integrated absolute diagonal stress at least εP/4 outside the cube of half-width P ε √(ε/(2K))/(4B). |
| `slab_speed`, `coupled_escape` | For a normalized wave an energy magnitude of at least m√(1 − V) + ε suffices at m ≥ 0. No coupling or angular momentum bound is used. |
| `traceless_escape`, `confined_traceless`, `massless_confined` | With uniform B,K and tails o(P) at every d = cP for c > 0, tracelessness forces zero signed energy. The coupled equations at m = 0 satisfy the trace hypothesis. |
| `travelling_stress` | A translating compact pulse has positive energy, conserved traceless stress and both uniform bounds. Its tail violates confinement. This is a tensor example. |
| `confined_speed`, `confined_rest`, `fast_portion`, `fast_charge_vanishes` | Under the same confinement conditions and normalization, identifying absolute energy with m > 0 forces V → 0. The mean charge in any moving region above a fixed positive speed tends to zero. |
| `uniform_envelope` | A common spatial majorant of integral at most L for each momentum and diagonal stress component gives B = 6L, K = 3L and the required tail limit. |

## Charge in a moving ball and the energy gap

Continue with the time-dependent equations above. Over a duration P write
s for the mean integrated scalar, F for mean electromagnetic energy, A for
the mean squared spatial Dirac action and D for the absolute trace error
P times the magnitude of E − ms. The position of the ball is arbitrary.
U is the mean fraction of the unit number charge in a measurable part of
the ball. The zitter test radius is 1/(2m) at m > 0, with a = q²/(4π).

| Theorem | Meaning |
| --- | --- |
| `test_divergence`, `bump_limit`, `spatial_divergence_zero` | Compact tests give integration by parts. Integrable flux and integrable total divergence suffice for zero integrated divergence. |
| `capacity_profile`, `radius3_sq`, `radius3_compare`, `ball_tests` | For each d > R a compact C¹ test equals one in the Euclidean ball of radius R and has squared gradient integral at most 4πd. |
| `gauss_slice`, `gauss_test`, `charge_in_ball` | The Maxwell source gives the electric divergence. On one slice a same-sign portion of charge Q in a ball costs at least Q²/(8πR) in field energy. |
| `moving_ball_charge`, `moving_charge_bound`, `zitter_field_cost` | q²U² ≤ 8πRF, even if the centers are chosen after P is fixed. At the zitter radius, F ≥ amU². A cube fits inside a ball of √3 times its half-width. |
| `displacement_adjoint`, `displacement_density`, `displacementFlux_bound`, `displacement_divergence` | The matrices −iβαᵢ give a flux bounded componentwise by ρ/2. Its divergence is the real pairing of βψ with the spatial covariant Dirac action. |
| `spatialAction_time`, `matter_energy_split`, `displacement_cancel` | The spatial action on shell is p₀ψ − mβψ. The displacement flux removes the cross term with βψ after integration, even off shell. |
| `density_shift`, `columnPair_bound`, `integral_columnPair`, `column_variance`, `kinetic_variance`, `field_variance` | Projection off βψ gives (E − ms − F)² ≤ (1 − s²)A. Finiteness of A and the total stress bounds give integrability of the field energy. |
| `recurrent_charge_gap`, `recurrent_zitter_gap`, `half_charge_gap` | On return, m²q⁴U⁴ ≤ (8πR)²(m² − E²)A. At the zitter radius, U ≥ 1/2 and A ≤ m² force the fractional energy deficit to be at least a²/32. |
| `field_traceGap`, `charge_traceGap`, `zitter_trace_gap`, `zitter_stress_escape` | At absolute energy m and A ≤ ℓm², retaining U at the zitter radius forces D/P ≥ ma²U⁴/(2(1 + ℓ)). Positive U forces stress far out under the finite-time stress bounds. |
| `confined_trace`, `field_energy_vanishes`, `confined_charge_vanishes` | Under stress confinement D/P tends to zero. At full positive mass energy and uniformly bounded A, F tends to zero and so does U for q ≠ 0, uniformly over all paths at any fixed radius. |

## Charge transport over many time intervals

J is the space-time integral of the Euclidean spatial current norm. N is the
integrated charge-weighted squared speed. The growth estimates take m > 0,
nonzero q, unit normalization and finite A on finite slabs. The uniform
bound on A is specified where needed. No return or stress-tail condition
is assumed. The weight on (t,4t] is m divided by the square root of m²
plus the average squared spatial action on that interval.

| Theorem | Meaning |
| --- | --- |
| `dirac_continuity`, `charge_transport`, `transport_bound` | The matrix equation implies local continuity and bounds the change of a compact spatial charge test by its gradient times integrated current. |
| `travel_increment`, `transport_radius`, `transport_test` | The squared increment of J is bounded by elapsed time times the increment of N. A cube of half-width a₀ + c₀J contains at least half the charge throughout for some fixed positive a₀ and c₀. |
| `speed_scalar`, `speed_traceGap`, `traceGap_integral`, `traceGap_mono` | At absolute energy m, D is the integral of a nonnegative density and mN ≤ 2D. |
| `traceGap_growth`, `traceGap_unbounded` | With uniformly bounded A, a first estimate gives n + 1 ≤ bD + cD² for some b,c > 0 whenever 4ⁿ ≤ P at absolute energy m. |
| `slab_partition`, `gap_column_integral`, `field_increment`, `transport_field` | On any interval of length h, at absolute energy m, m times the square of the integrated field energy is at most 2 ΔD (m²h + integrated squared action). Transport and Gauss supply a lower bound on this same interval. |
| `actionWeight_range`, `actionWeight_sq`, `actionWeight_examples`, `weighted_step`, `weighted_growth` | At threshold, weighted costs on disjoint intervals sum to at most a constant plus a multiple of D. Unit and half weights occur for explicit test densities. |
| `actionWeight_lower`, `traceGap_log_growth`, `traceGap_log_lower` | At threshold with uniformly bounded A, c log(P/r) ≤ bᵣ + D for all P ≥ r > 0, with c > 0 independent of r. |
| `cosine_test_limit`, `component_virial`, `coupled_virial` | Integrable weighted changes in momentum density identify D with the magnitude of the change in the signed spatial moment. The moments at the endpoints can individually diverge. |
| `virial_diverges`, `bounded_virial_strict`, `sublog_virial_strict` | At or above threshold with uniformly bounded A, the magnitude of the signed moment change diverges. A sublogarithmic sequence at arbitrarily late times forces −m < E < m. |
| `bounded_virial_alternative`, `action_mean_diverges`, `sparse_virial_strict` | With virial change bounded on a sequence going to infinity, either −m < E < m or equality in magnitude forces summable weights and A → ∞ along all real times. A bounded subsequence of A excludes equality. |
| `log_square_nonsummable`, `log_square_virial_strict` | Even A ≤ L(n+1)² at times 4ⁿ⁺¹r for fixed L,r > 0 makes the weights nonsummable. Under the same virial condition the strict energy bound follows. |
| `virial_zero`, `travelling_virial`, `displacement_examples`, `field_examples`, `action_examples`, `travel_examples` | A return gives zero moment change. A conserved travelling pulse gives PE. Trial fields and normalized cube profiles test the local and integrated observables independently of existence of a coupled localized wave. |

## Initial weighted charge and finite-time bounds

Write Uₜ(k) for the unit charge weighted by 1/(1+k²|x|²) at time t,
J for total travel and N for integrated squared speed. G is the slab
integral of the squared column norm of mψ − Eβψ. The time-dependent
equations, normalization and stress decay are as above. The field
estimate alone needs no Dirac equation. The return tests use m > 0.

| Theorem | Meaning |
| --- | --- |
| `radius3_sq_pd`, `radial_integral`, `ruler_radial_integral`, `radialWeight_gradient`, `radialWeight_slope`, `radialWeight_energy` | In Euclidean 3-space the test has slope at most 2k/3 and squared gradient integral π²/(2k) for k > 0. |
| `radialWeight_tests`, `weight_test_bounds`, `weighted_gauss` | Compact approximants preserve both gradient bounds. At any normalized finite-energy slice Gauss gives kq²Uₜ(k)² ≤ π² times the field energy. |
| `ruler_crosses_half`, `transport_euclidean`, `travel_sq`, `ruler_transport` | Every normalized profile has positive scales on either side of the half-reading. Changes in the reading through time P are bounded by 2kJ(P)/3, with J(P)² ≤ P N(P). |
| `ruler_cost`, `expanding_ruler` | If U₀(k) ≥ 1/2, a detector of length 1/k + 4J(P) retains at least 1/3. The mean field energy on any subinterval ending at P is at least η divided by that length, where η = q²/(9π²). |
| `return_limits`, `recurrent_ruler_gap` | For u = √(1−(E/m)²), a return at P gives J(P) ≤ Pu and kq² max(0,U₀(k)−2kPu/3)²/π² ≤ u√A, using actual mean squared spatial action A. |
| `ruler_mass_lower`, `half_reading_gap` | Given U₀(k) ≥ 1/2, return and A ≤ m², m² ≥ E² + [η/(1/k + 4P)]². If k = 2m, mP ≤ π and a ≥ 1/138, the fractional deficit exceeds nine ppm. |
| `defect_norm`, `energyDefect_column`, `energyDefect_mono`, `speed_energyDefect`, `energyDefect_controls` | G is nondecreasing and dominates m²N. On a continuous normalized trial wave at unit mass and time, G is zero at E = 1 and four at E = −1. |
| `energyDefect_virial`, `energyDefect_return`, `field_defect_increment` | G(P) = (m²−E²)P + 2EW(P) with signed virial change W. On return the correction vanishes. The square of m times the field integral on any late interval is bounded by the increase in G times the integral of m²ρ plus spatial action density. |
| `scale_costs`, `ruler_growth` | With U₀(k) ≥ 1/2 and 4ⁿr ≤ P, (mη ∑wᵢ)² ≤ (2m²/(k²r) + 64G(P)) G(P) for the n interval weights above. Only finite action on the observed slab is needed. |
| `ruler_block_bound`, `ruler_virial_bound`, `recurrent_log_gap` | If the mean squared action on each of these n intervals is at most L, then mηn·m/√(m²+L) ≤ 8G(P) + m²/(8k²r). This gives a finite-time energy test with either the signed correction or an exact return. |

## Magnetic uncertainty and the kinetic time momentum

Write A and F for the mean squared spatial action and mean field energy,
Ω for the rms kinetic time momentum and R for an upper bound on the
time average of the rms charge radii. Centers are chosen on each slice.
Use C = √(32/27) and D = q²√(256/27). The slice estimates use the
corresponding instantaneous integrals. All radii and time spans in
denominators are positive.

| Theorem | Meaning |
| --- | --- |
| `perpendicular_lines`, `density_sobolev`, `density_sobolev_sum` | Separate line integrals control density concentration. If the squared gradient of ρ is at most 4ρd and the total charge at most one, (∫ρ²)² ≤ (64/27)(∫d)³ on a compact slice. |
| `density_gradient`, `momentumSquare_examples`, `density_moment`, `density_uncertainty` | The sum of the three squared kinetic momentum norms supplies d. Position uncertainty and the smooth charge test both apply to compact densities. |
| `kinetic_commutator`, `kinetic_parts`, `planeSpin_identity`, `pauliCorrection_bound`, `pauli_integral` | The squared spatial action integrates to the covariant momentum square plus a signed field term. Its square pointwise is at most 2q² times the field energy density times ρ². |
| `planeSpin_examples`, `pauliCorrection_examples` | Spin reversal changes the sign at fixed field. A nonzero column can have zero polarization. A zero field gives zero correction. |
| `magnetic_momentum`, `compact_uncertainty`, `action_cutoff`, `spacetime_cutoffs`, `slice_uncertainty`, `slice_moment` | For unit charge, both k(U + 2U²) and 3/(2R) are at most C√A + DF on a slice, the second for finite rms radius. The full momentum integral need not be assumed finite. |
| `mean_radius`, `slab_radius` | 3/2 ≤ R(C√A + DF) over the slab. A budget on the full space-time second moment also suffices. No condition on the center's speed. |
| `field_energy_ceiling`, `radius_energy`, `recurrent_radius` | F ≤ E + √(m² + A). With a momentum-density return, F ≤ √(1−(E/m)²)√A. Both bounds give radius tests. |
| `time_to_action`, `kinetic_time_square`, `recurrent_time_budget`, `recurrent_time_radius` | Ω² = m² + A. On return, F + abs(E) ≤ Ω, hence 3/2 ≤ R[C√(Ω²−E²) + D(Ω−abs(E))]. |
| `magnetic_constants`, `recurrent_size_cost`, `recurrent_zitter_rate` | At a ≤ 1/137, return requires R²A > 1.1966. At R ≤ 1/(2m), Ω > 2.405m. No action ceiling. |
| `compact_energy_floor`, `compact_clock_floor` | At that size and coupling, A ≤ m² forces E > 5.35m, and Ω ≤ 2m forces E > 1.94m. No return needed. |
| `radialWeight_slope_sharp`, `radialWeight_tests_sharp`, `ruler_transport_sharp`, `mean_travel`, `travel_budget` | The sharper slope 3√3 k/8 combines with a mean travel bound Pu/√3 for rms speed ≤ u on (0,P]. |
| `mean_uncertainty`, `recurrent_uncertainty` | For b ≥ 0 and b + 3kPu/8 ≤ U₀(k), k(b+2b²) ≤ C√A + DF. A return allows u = √(1−(E/m)²). |
| `initial_moment_reading`, `initial_half_cost`, `initial_radius_cost` | For mP ≤ π, a ≤ 1/137, A ≤ m² and return, U₀(2m) ≥ 1/2 gives a fractional gap over 1/400. Initial rms radius ≤ 1/(2m) gives U₀(m) ≥ 4/5 and a gap over 23/1000. |

## Fixed rates and measuring a mass

On a normalized time slab of positive duration write s for the mean scalar,
F for mean field energy, M = E − F for mean matter energy and Ω for rms
kinetic time momentum. The charged results take q ≠ 0. A return means a
return of total momentum density. All measurements use common units.

| Theorem | Meaning |
| --- | --- |
| `displacement_orthogonal`, `displacement_pair`, `commutator_projection` | βu and the three Kᵢu are real-orthogonal with equal squared length ρ. |
| `dirac_transport`, `clock_commutator`, `rate_projection` | Locally p₀ψ = cψ + dβψ for constants c,d implies ∑ᵢ qFᵢ₀Kᵢψ = 2dHₛψ. Projection gives qFᵢ₀ρ = 4dc times the displacement flux, with vanishing divergence. |
| `gauss_rigidity`, `no_fixed_rates` | The electric force B has divergence q²ρ. For integrable ρB the extra condition div(ρB) = 0 would force ρ = 0 by testing ρB/(1+ρ). No fixed rates about any normalized slice of a charged solution. |
| `pure_kinetic_time`, `mean_scalar_strict` | A local β eigenstate has zero spatial action. On any charged slab, s² < 1. |
| `slab_local_zero`, `column_residual`, `kinetic_residual`, `kinetic_variance_strict` | An integrated squared residual of zero would impose fixed rates throughout the interior. Thus the real projection bound is strict even without stress decay. |
| `field_action_balance`, `field_variance_strict`, `positive_field_mean`, `time_variance_strict` | F > 0 and (M−ms)² < (1−s²)(Ω²−m²) for the coupled wave with the stress hypotheses. |
| `kinetic_mass_reading`, `same_history_same_mass`, `kinetic_time_mean` | Pairing p₀ψ with βψ gives m after time averaging and spatial integration. Pairing with ψ gives M. The first equality works for arbitrary prescribed real potentials. |
| `variance_mass_iff`, `finite_mass_interval` | Without return, (m−sM)² < (1−s²)(Ω²−M²). |
| `mass_distance_iff`, `mass_interval_iff`, `recurrent_mass_interval` | On return at positive mass, e = abs(E) gives e+F < Ω and W₊−W₋ < 2m < W₊+W₋ with W± = √((Ω±e)²−F²). This inverts the necessary inequality. |
| `mass_interval_examples` | In the algebraic test (e,F,Ω) = (1,1,3) admits 3/2 and 2, and excludes 1 and 3. No solution existence assumed. |
| `beta_sector_entries`, `beta_sector_weights`, `returning_beta_rates` | Upper and lower weights (1±s)/2 are positive. On return their signed kinetic means are ±m − F/(1±s), with difference 2m + 2sF/(1−s²). |

## Can a charged wave keep an exact relative rate?

Set ħ and the speed of light to one. The wave and potential are C². Test
p₀ψ = cψ + dβψ on all space for 0 < t < P. The real number c can be
chosen separately at each event, and d is a single nonzero real
constant. Write ψ = (u,v) for its two halves, z = u†v, s = Im z,
ρ = ψ†ψ, σ = ψ†βψ, j for the spatial current and L for the displacement
flux. A dot is a time derivative. The coupled results require q ≠ 0.

| Theorem | Meaning |
| --- | --- |
| `current_divergence`, `current_acceleration`, `rate_density`, `rate_current`, `rate_displacement` | Continuity and its time derivative, with ρ̇ = 0, j̇ = −4dL and L̇ = dj under the clock law. |
| `rate_divergence`, `relative_rate_scalar` | Continuity implies div L = 0 and cσ = (m−d)ρ. |
| `zero_shift_local`, `shift_annihilator`, `relative_clock_scalar`, `relative_clock_energy` | Zero common rate on a patch forces vacuum by Gauss. At d = m ≠ 0 the scalar is zero. With stress decay and momentum-density return the energy would vanish. |
| `sectorOverlap_examples`, `overlap_line`, `overlap_turn`, `clock_wronskian` | z rotates at 2d and ṡj − sj̇ is static. |
| `shifted_overlap`, `smooth_shifted_overlap` | The product g = cs has a C¹ representative, even at zeros. Its time independence follows by exchanging the two sectors in the displacement identity. |
| `weighted_commutator`, `weighted_projection` | Apply the time-space commutator to a weighted law. Only derivatives of s and g are needed. |
| `cubic_harmonic`, `harmonic_coefficients`, `gauss_harmonic` | A linear harmonic cubed cannot be built from products of linear and affine harmonics on any open arc unless it vanishes. Three samples give spatial regularity of the coefficients. |
| `relative_clock_orthogonal`, `relative_clock_null` | With S = qρs the field S²Fᵢ₀ is an affine harmonic, but its divergence test gives a cubic. Thus z = 0 and for d = m the four-current has zero Minkowski square. No spatial integrability needed. |
| `sectorFlip_examples`, `sectorFlip_twice`, `sector_link`, `sector_ratio`, `local_square_root`, `local_sector_root` | For both weights positive there is a local smooth h with Jv = h²u, J(a,b) = (conj b,−conj a). The fourth power of the norm of hu equals the product of the weights. |
| `flip_action`, `project_action`, `paired_actions`, `free_intermediate`, `clock_free_patch` | The opposite signs of the connection cancel. The intermediate wave satisfies the free spatial Dirac equation locally. |
| `laplacian_examples`, `free_harmonic`, `free_density_laplacian` | Each component is harmonic. The density Laplacian is twice the squared gradient. |
| `test_laplacian`, `scaled_laplacian`, `laplacian_zero`, `laplacian_chain`, `no_integrable_root` | Test √(1+T) − 1 for the product T of sector weights. The local root is subharmonic away from zeros. Its integrability forces T = 0 everywhere. |
| `clock_product_zero`, `pure_patch_zero`, `clock_closed_density`, `relative_clock_vacuum`, `no_relative_clock` | Integrable density at any one time, including either endpoint, forces vacuum on the slab. This excludes the law at any finite nonzero charge, for any mass and duration P > 0. |
| `coherence_examples`, `coherence_phase`, `clockSignal_phase`, `clock_readout_iff`, `clock_readout_rates`, `no_density_matrix_clock` | With D = ψψ† the test i∂ₜD = d[β,D] is independent of the shared phase. It implies the kinetic law even at nodes. |
| `nonzero_clock_arm`, `two_clock_readings` | Two event and entry choices suffice, fixed before trying d. One of the two absolute residuals is at least ε times abs(d) for some solution-dependent ε > 0. |
| `paired_rest_clock`, `paired_rest_current`, `paired_readout`, `signal_examples`, `normalized_clock_trial` | The free pair passes at d = m and has infinite spatial norm. A smooth normalized envelope can preserve the clock law and fails the coupled test. |

## Which mass does a visible clock measure?

Use the same relative rate law in a prescribed real electromagnetic potential.
Only the Dirac equation is imposed. For the finite-wave conclusions, the
spinor is C², ρ is integrable on one slice and both β projections occur
together at some interior event. The density matrix test uses the same
assumptions with a nonzero commutator in place of that last condition.

| Theorem | Meaning |
| --- | --- |
| `clock_scalar_fixed`, `off_mass_orthogonal` | σ is static. If m ≠ d and d ≠ 0 then c is constant in time at positive density and z = 0 everywhere. |
| `orthogonal_free_patch`, `orthogonal_product_zero` | Orthogonality suffices to reduce locally to a free spatial equation and exclude the product at finite charge. |
| `clock_visible_overlap`, `relative_clock_mass`, `pure_arm`, `readout_mass` | On every interior slice z is nonzero somewhere. The signed half-rate of a visible rigid clock gives m. No potential or charge measurement enters the readout. |
| `clock_current_square`, `clock_speed_varies` | Squaring the rotating imaginary overlap gives a nonconstant harmonic at four times the mass somewhere. Density there stays fixed. |

## An exact localized example with an external field

For the unit-length Loss–Yau example let R = 1 + r², N the direction
polynomial of length R, n = N/R, and q ≠ 0. Use the stated gauge
A⁰ = 0 and qA = 3N/R². The normalized pair has equal amplitudes
1/(√2 π). The axial dipole integral D is the third component of
∫ x × j before the factor q/2.

| Theorem | Meaning |
| --- | --- |
| `dirac_of_spatialAction` | Multiplication by β loses no equation. The Hamiltonian equality implies the matrix PDE. |
| `lossDen_pos`, `lossAxis_length`, `lossFactor_sq`, `lossPotential_smooth`, `lossWave_smooth`, `loss_seed_examples` | Explicit length, decay and C² regularity with nonzero and zero controls. |
| `lossWave_spatial`, `loss_time`, `loss_alignment`, `loss_free_action`, `loss_zero_mode`, `loss_dirac` | The spatial derivative and the magnetic term cancel. The two kinetic rates are ±m. Arbitrary complex amplitudes give a solution of Dirac. |
| `loss_electric`, `loss_magnetic`, `loss_radiation`, `loss_energy` | E = 0, qB = 12N/R³, magnetic energy 9π²/q². |
| `radial_weight_moments`, `loss_density`, `loss_current`, `loss_overlap`, `loss_charge` | For powers 2, 3, 4 of the unit radial weight the integrals are π², π²/4, π²/8. Direct formulas for the current, overlap and charge. |
| `lossClock_dirac`, `lossClock_charge`, `lossClock_density`, `lossClock_current`, `lossClock_overlap`, `lossClock_initial`, `lossClock_reading` | The equal pair has unit charge, identical initial data at every mass and unit-scale reading 1/4. The sector overlap never vanishes. |
| `lossClock_gauss`, `lossClock_not_self` | Gauss fails at every event. This is a prescribed field. |
| `overlap_visible`, `lossClock_readout`, `lossClock_mass`, `silent_loss_mode` | A visible record fixes the nonzero mass even allowing a different potential. One half alone gives a unit-charge solution with zero arm and zero signal. |
| `mean_flux_zero`, `current_component_integrable`, `static_mean_current` | No net flow at an instant of static density for a finite wave. Test divergence against sin(k xᵢ) and send k to zero. |
| `loss_axis_moment`, `hopf_dipole` | For a finite wave at such an instant with j = bρn, D equals b times the number integral. |
| `lossClock_flow`, `lossClock_speed`, `lossClock_dipole` | The current reverses along the Hopf direction. At unit length D = −cos(2mt). |
| `hopfPotential_examples`, `helicityDensity_examples`, `hopf_strength`, `hopf_helicity`, `hopf_energy` | Replacing 3 by an arbitrary g gives H = ∫ A·B = g²π²/q², equal to the field energy at unit length. |
| `dilate_helicity`, `dilate_magnetic_energy`, `hopf_scaled_integrals`, `hopf_dipole_energy` | Helicity is invariant under dilation and field energy scales as inverse length. D times energy equals bH under the stated geometry and normalization. |
| `resizedClock_examples`, `resizedClock_dirac`, `resizedClock_charge`, `resizedClock_rate`, `resizedClock_initial`, `resizedClock_reading`, `resizedClock_dipole` | Length ℓ and mass m can be chosen independently. The initial reading at inverse length 1/ℓ is 1/4. The peak absolute dipole integral is ℓ. |
| `loss_clock_helicity`, `loss_peak_magnetons`, `loss_peak_cost` | For g = 3, q²H/(16π²) = 9/16. At positive mass and coupling at most 1/137, a peak of one bare magneton costs over 968 rest energies in the prescribed field. |

## Which field amplitudes admit a localized zero mode?

At unit length write R = 1 + ‖x‖² and N for the polynomial
Hopf direction with ‖N‖ = R. The prescribed potential has A⁰ = 0
and q𝐀 = gN/R² for q ≠ 0. The classification concerns the spatial
operator in this potential. Its zero modes need not solve the
coupled Maxwell equation. No spin ansatz enters the necessity proof.

| Theorem | Meaning |
| --- | --- |
| `spinFrame_neg`, `spinFrame_inv`, `spinFrame_density`, `spinFrame_shift`, `frame_direction`, `frame_contraction` | The affine frame T diagonalizes spin along N and multiplies density by R. |
| `spatial_pauli_iff`, `zero_mode_square`, `hopf_zero_square`, `frame_momentum`, `frame_square` | The spatial equation on a single slice gives a second-order equation. The cross terms from differentiating T cancel. |
| `kinetic_component_slope`, `slice_secondD`, `component_laplacian`, `weighted_laplacian_zero` | Compute the Laplacian of each squared component. A nonnegative Laplacian vanishes if the function is bounded by an integrable envelope times one plus radius squared. |
| `frame_component_flat`, `frame_component_laplacian`, `hopf_spin_alignment` | For g > 0 both spin-down components in the rotating frame vanish everywhere on any finite slice satisfying the spatial equation. |
| `hopf_parallel`, `parallel_bound`, `hopf_lower_bound`, `hopf_nonzero_component` | A surviving component forces 4g ≥ 9 and is nonzero somewhere off the axis. |
| `hopf_coordinates`, `hopfPoint_inverse`, `hopfOrbit_periodic`, `hopfOrbit_line` | The two sphere coordinates rotate together. The orbit through a point off the axis follows N and closes after π. |
| `hopf_potential_along`, `hopf_velocity`, `orbit_radius`, `hopf_transport_line`, `periodic_phase_integer`, `hopf_positive_amplitude` | A nonzero component multiplied by √R in the moving frame rotates at rate g − 3. Its period and the gap force g = 3 + 2k for k ≥ 0. |
| `magnetic_flat_vacuum`, `nonzero_magnetic_slice` | In any C¹ potential a finite C² spatial zero mode vanishes when the magnetic curvature times the charge vanishes on the slice. |
| `flip_mass_rate`, `hopf_flip_zero`, `flip_charge`, `hopf_amplitude` | The sector flip relates opposite field amplitudes and preserves the charge integral. Necessity includes g ≤ 0 and the degenerate q = 0 case. |
| `hopfLinear_slope`, `hopf_increment`, `lossSeed_iff`, `hopf_raise`, `hopfProduct_bounded` | Multiplying an aligned mode by a linear form in the two sphere coordinates raises g by two, including at nodes. |
| `hopfMode_zero`, `hopfMode_rate`, `hopfMode_dirac`, `hopfMode_density`, `hopfMode_charge`, `hopfMode_integrable` | Each product of k factors gives a finite four-component wave at g = 3 + 2k, for any mass and arbitrary constant sector coefficients. |
| `hopfProduct_near_origin`, `hopfWeight_pos_iff`, `hopfClock_charge_iff`, `hopfClock_nil`, `hopfClock_examples` | Normalization of the equal pair works exactly when no coefficient pair is zero. The empty product recovers the original clock. |
| `hopf_slice_spectrum`, `hopf_spectrum`, `hopf_spectrum_examples`, `hopf_not_self` | Nonzero finite spatial zero modes exist precisely at q ≠ 0 and ∣g∣ = 3, 5, 7, … . The same list gives normalized full Dirac solutions with zero spatial action for every mass. Gauss rules out a self-field. |
| `integratedOverlap_bound`, `overlap_defect`, `integratedOverlap_eq_iff`, `integratedOverlap_examples`, `integratedOverlap_time` | Twice the integrated sector overlap has modulus at most one on a unit slice. Equality needs one common phase throughout space. The pure mass time law rotates it at 2m. |
| `hopf_moment_identity`, `hopf_dipole_overlap`, `hopf_dipole_sharp`, `hopf_dipole_time` | For any normalized spatial zero mode solving Dirac the signed axial dipole integral equals minus the field orientation times the real part of the integrated overlap. Its absolute value is at most one at unit length. |
| `hopf_helicity_spectrum`, `hopf_helicity_sharp` | The dimensionless helicity is (3 + 2k)²/16. At every scale the absolute axial dipole integral times field energy is bounded by H. Equality at an instant requires equal or opposite sectors throughout that slice. |
| `hopfClock_dirac`, `hopfClock_initial`, `hopfClock_flow`, `hopfClock_dipole`, `hopfClock_scaled`, `hopfClock_cost` | Equal pairs reach the bound at time zero for all lengths. Their peak in magnetons times field energy in rest units exceeds 968((3 + 2k)/3)² at positive mass and coupling at most 1/137. |
| `hopf_linear_weights`, `hopf_linear_pairing`, `hopfMix_integrated` | The sphere coordinates have orthogonal spatial profiles with weights π²/3 and 2π²/3. Integrating the overlap gives the corresponding weighted pairing times the mass phase. |
| `hopfMix_zero`, `hopfMix_dirac`, `unitary_charge`, `hopfMix_round_iff` | Independent linear forms give full Dirac waves at g = 5. Equality with the round unit-charge density on one slice is equivalent to unitarity of the coefficient matrix. |
| `rotatedPair_dipole`, `rotatedPair_examples`, `rotatedPair_signal`, `hidden_clock` | A real rotation by θ gives dipole −sin(2θ) cos(2mt)/3. The zero rotation hides the entire integrated signal but a fixed local current reads −cos(2mt) and the local phase is visible. |
| `unitary_origin`, `unitary_balance`, `unitary_quadrature`, `unitary_dipole`, `unitary_dipole_bound` | The central signed speed equals three times the integrated axial dipole at unit length. Orthogonal offsets supply the other two readings. The dipole has magnitude at most 1/3. |
| `speedTriple_unit`, `hopfBloch_unit`, `hopfBloch_probes`, `unitary_velocity_field`, `unitary_spatial_current` | Both the triple of signed velocities and the spatial Hopf map have unit length. Their dot product gives the local signed speed and hence the entire spatial current. |
| `unitary_correlation`, `lengthCorrelation_unitary`, `unitary_first_zero`, `unitary_zero_mass`, `unitary_mass_sign` | Correlation measures cos(2mΔt) independent of mixing. Scale the positions with the field length. For positive mass the first zero occurs after π/(4m). Zero mass gives no zero and the sign of m drops out. |
| `frequency_three_times`, `correlation_three_times`, `irrational_schedule` | Three noiseless snapshots at 0, u and v with irrational v/u determine the absolute mass. No upper bound is needed. |
| `uniform_grid_current`, `uniform_grid_alias`, `finite_phase_alias`, `finite_speed_alias` | Adding π/τ to m leaves the entire current unchanged on a uniform grid. Arbitrarily large masses approximate all signed speeds at every spatial position on any finite schedule. |
| `record_separation`, `correlation_stability`, `stability_attained` | With both advances in [0, π], the difference in masses times the time gap is at most π/4 times the Euclidean discrepancy of both triples combined. Zero advance versus a half turn attains equality. |
| `hopfRatio_iff_orbit`, `hopfOrbit_unit_sphere`, `hopfScalar_weight`, `hopf_density_orbit` | Away from the vertical axis the ratio η/ξ identifies a field line meeting the unit sphere. The two rescaled amplitudes have a common phase along that line and R²ρ is constant. |
| `radial_lossClock`, `nonradial_linear`, `radial_shell_iff`, `radial_profile_iff`, `hopf_shell_charge` | For finite zero modes at either nonzero sign, constant density P on the unit sphere is equivalent to spherical symmetry and gives profile 4P/R² with charge 4π²P. |
| `pauli_product_symbol`, `aligned_differentials`, `hopfQuotient_symbol`, `hopfRatio_symbol`, `hopfSection_entire` | At g = 3 + 2k the ratios of the two aligned amplitudes to ξᵏ descend to entire functions of η/ξ. Their spatial derivatives obey the same two Pauli constraints as the coordinate. |
| `hopfSection_growth`, `hopfSection_polynomial`, `hopfScalar_form`, `hopfForm_factors` | A compact sphere bounds the amplitudes. Polynomial growth gives a homogeneous form of degree k for each, with a factorization including missing leading terms. |
| `hopfPair_zero`, `hopfPair_dirac`, `hopfPair_integrable`, `hopf_slice_forms`, `hopf_time_unique`, `hopf_pair_classification` | Every pair gives a smooth finite zero mode at each real mass. Conversely a finite spatial slice gives two forms. Imposing Dirac and zero spatial action globally gives a unique pair with fixed time evolution. |
| `polynomial_polarization`, `polynomial_pair_degree`, `degree_test_examples` | The diagonal norm identity determines the full complex pairing. Three test points give a rank obstruction to degree two or higher. |
| `hopf_round_amplitude`, `hopf_round_spectrum`, `hopf_seven_nonradial` | Nonzero charge and radial density on one slice require ∣g∣ = 3 or 5. Both support normalized round waves at every mass. At g = 7 the density must already vary on the unit sphere. |
| `hopf_density_static`, `hopf_charge_static`, `hopf_three_shape`, `hopf_five_shape`, `hopf_five_round`, `round_readings` | The time equation preserves density. At g = 3 the coefficients are constant. At g = 5 they are linear, and the unit-charge round case forces unitarity. The three-reading rule holds for either sign of the second strength. |
| `hopf_three_uniform`, `hopfBloch_opposite`, `scatter_formula`, `round_scatter`, `scatter_distance`, `scatter_examples` | At the two round strengths the sum of squared differences of four signed speeds from their mean is respectively zero or between 1/2 and 2. Both endpoints are attained. |
| `fourSpeeds_five`, `fourSpeeds_three`, `round_precision`, `round_precision_attained` | A single record cannot fit both strengths with error below √2/8 per site. Two normalized waves of equal mass and identical density meet at that threshold. |
| `hopfUnit_length`, `hopfArc_exists`, `hopfForm_phase` | Every point lies on a complete unit field line. Both forms acquire the same phase even on the straight central axis. |
| `currentRate_examples`, `currentStep_local_unique`, `currentStep_unique` | Curves follow the four-current divided by density in coordinate time. They are locally and globally unique through positive-density events for C¹ waves. Nodes are excluded. |
| `hopf_rate_square`, `hopf_line_rate`, `massTurn_no_null`, `massArc_diff` | One complex coefficient of modulus at most one controls the whole field line. The real part after rotation at 2m is signed speed. Its quadrature divided by 2m integrates that speed for nonzero mass. |
| `hopf_run_exists`, `hopf_current_exists_unique`, `hopf_current_at`, `hopf_run_return` | At every positive-density event the finite zero mode has a unique global curve. At positive mass the spatial position repeats after π/m. |
| `hopf_no_null_interval`, `hopf_no_zitterPos`, `hopf_light_speed`, `hopf_light_stop_return` | A massive current curve cannot be lightlike on any interval. From a lightlike event the signed speed is its initial value times cos(2mΔt). A stop follows after π/(4m) for positive m and a reversed crossing after π/(2m). |
| `hopfBend_length`, `hopfBend_orthogonal`, `hopfArc_curvature`, `hopfArc_straight`, `hopfArc_circle`, `hopfArc_center` | The unit field line has constant curvature κ = ∣ξ∣. Zero curvature gives the vertical line. Otherwise the curve is a circle of radius 1/κ in an explicit plane. |
| `hopfArc_chord`, `hopfChord_strict`, `massArc_midpoint`, `hopf_current_chord` | Over a gap u the signed travel is the midpoint signed speed times sin(mu)/m. The chord on a curved line for signed travel h is 2∣sin(κh/2)∣/κ. |
| `hopf_current_displacement`, `hopf_displacement_strict`, `lossClock_axis`, `lossClock_diameter` | At positive mass the displacement over a gap u is at most ∣sin(mu)∣/m. The maximum 1/m is attained on the axis and excluded on every circular line. |
| `pathTravel_examples`, `pathTravel_reparam`, `firstStop_reparam`, `currentStep_null_reparam` | A smooth change of parameter with positive derivative preserves arclength, the first stop and the null condition. Constant and uniformly translating paths give controls. |
| `hopf_first_stop`, `hopf_travel_mass`, `hopf_spatial_ruler` | A light-speed event and the first following stop determine positive mass as 1/(2L) from calibrated spatial travel L, even with variable playback speed. |
| `hopf_stop_chord`, `hopf_stop_coincides`, `hopf_stop_straight`, `hopf_stop_inverse` | The stop can be at the initial position precisely for a positive whole number of turns. An endpoint measurement suffices on the axis or with a known half-turn limit. |
| `hopf_matched_radius`, `lossClock_equator`, `massless_equator`, `equator_whole_turns`, `equator_one_radian` | The normalized example follows the exact unit light-speed circle at zero mass. Positive masses can give any whole number of turns before reversal. Choosing radius 1/(2m) gives one radian from a lightlike crossing to rest. |
| `NullHelix_examples`, `lossWave_null_square`, `lossWave_NullAt`, `hopfPair_spot` | A null reading requires positive density. The current square factors into the norms of two signed differences. The zero spinor fails, a massless example passes, and a massive equal pair fails persistent tracking. |
| `zitter_projection`, `ring_continuation`, `ring_lock_winding`, `ring_polynomial_iff` | For a projected rotation z exp(−iωt), even accumulation forces one signed identity at every time. If m and ω are positive then z is nonzero, 2m = nω for a positive integer and the second polynomial is ±(X/z)ⁿ times the first. |
| `ring_necessary`, `hopfPair_orbit_iff`, `hopfPair_null_helix_iff`, `ring_degree_examples` | The degree bound limits n to k. For a specified polynomial pair the identity with no zeros of the first polynomial along the circle is necessary and sufficient. The unit equator and degree zero fail. |
| `hopfPair_normalize`, `hopf_ring_necessary`, `hopf_ring_spectrum`, `hopf_zitter_spectrum`, `level_ring_spectrum` | For finite prescribed zero modes the winding and strength conditions are necessary. Both signs admit normalized realizations on every allowed rotating projection, including horizontal circles outside the unit equator. |
| `ring_linear`, `diagonal_NullAt_iff`, `diagonal_contrast`, `diagonal_round_iff`, `ring_five` | At magnitude five, accumulation gives the full locus with the two opposite chart values, zero axial dipole and a density ratio of ∣z∣² at (1,0,0) and (0,0,1). Roundness is equivalent to ∣z∣ = 1. |
| `round_shell_ring`, `round_ring_spectrum`, `levelRing_deriv`, `levelRing_projection`, `levelRatio_torus` | One uniform unit sphere forces magnitude five, ω = 2m and chart radius one. Conversely there is a normalized round wave. On a horizontal circle this chart condition reads (r−√2)² + h² = 1. |
| `round_level_required`, `round_level_spectrum`, `ring_endpoints`, `torus_heights`, `round_zitter_spectrum`, `round_mass_interval` | The allowed circles have radii from √2−1 to √2+1. Requiring unit pattern speed gives m in [(√2−1)/2, (√2+1)/2] in field units. Only the two endpoints occur in the equatorial plane. |
| `rotated_zero_locus`, `rotated_zero_torus`, `rotated_zero_interval` | At each positive mass the same zero-mixing wave supplies every allowed level, with an appropriate starting angle. The subset with unit pattern speed exists precisely in the stated interval. |
| `hopf_point_rate`, `levelRing_light_angle`, `levelRing_step_central`, `levelRing_never_tangent`, `round_level_angle` | At a lightlike event the squared directional cosine with the circle is 1/(1+∣z∣²). A single contact with a unit-speed circle requires the central equator, excluded by accumulation. In the round family the squared cosine is 1/2. |
| `sectorContrast_examples`, `sectorContrast_bound`, `sectorContrast_scale`, `contrast_crossed`, `hopf_signed_pair`, `hopf_contrast_light` | Twice the overlap divided by density is unchanged by nonzero complex scaling. At positive density, a lightlike reading is equivalent to contrast ±1 for the finite family. A crossed column shows failure in general. |
| `hopf_contrast_transport`, `hopf_contrast_vertical`, `hopf_contrast_along`, `current_contrast_mass` | This complex number rotates at 2m in time and is constant along a field line. Where it is nonzero, its logarithmic derivative along the current divided by 2i gives m. |
| `hopf_aligned_isolated`, `hopf_current_isolated`, `hopf_spots_cross` | At nonzero mass, any path whose tangent at one positive-density event is along the field with unit time component has a punctured neighborhood free of null events. This includes instantaneous current tangency. |
| `current_cone_limit`, `hopf_reference_path`, `hopf_cone_limit` | At a lightlike event the quadratic coefficient of the squared speed deficit depends only on the path tangent for any differentiable spinor. In the prescribed family a tangent with time component a and spatial component along the field gives (2ma)². |
| `current_step_cone_limit`, `fixed_probe_cone_limit`, `light_speed_mass`, `light_speed_mass_current` | A stationary probe or a probe moving with the current at the crossing measures ∣m∣ from the limiting ratio of √(1−v²) to twice the absolute time gap. |
| `velocity_least_squares`, `velocity_residual`, `velocity_residual_unique`, `null_velocity_fit` | For every column of positive density, minimizing the relative squared residual of (1−α·b) gives the current velocity uniquely. The minimum is 1−v². A zero residual there characterizes a lightlike current. |
| `tiltedCircle_coordinates`, `tiltedTrace_step`, `tiltedTrace_zero_mass`, `tiltedTrace_stop`, `tiltedTrace_half` | On the tilted circle η = −ξ the massive tracer advances by sin(2mt)/(2m√2) in angle. Its first stop is at π/(4m). It returns at π/(2m). Substituting zero mass in this formula fails. |
| `nullTrack_examples`, `swept_nullTrack`, `tilted_launch`, `tiltedTrace_angle`, `tiltedTrace_meets`, `tiltedTrace_separated` | Rotation of the tilted circle with any differentiable sliding angle keeps producing flashes. Without sliding and at unit pattern speed, the tracer and label start 45° apart in direction, meet at full turns and separate at half turns. A node or a fixed spacetime event fails the track test. |
| `sweptCircle_speed_sq`, `slideRate_data`, `slideRate_outside`, `slideRate_curve`, `rotated_zero_all_speeds` | The path speed squared is the sum of two squares. A global inverse arclength construction realizes every constant speed at least 2m(√2−1) in the same wave at each positive m. The sliding root fails outside its range at input 2. |
| `round_flash_distance`, `round_flash_vector`, `round_flash_map`, `round_flash_dipole` | For the normalized round family at strength magnitude five, one lightlike event with signed speed determines the entire signed velocity field on its time slice and the axial dipole. There is an exact distance formula for imperfect flashes. |
| `round_flash_correlation`, `two_flash_mass`, `flash_first_orthogonal` | The absolute dot product of unit Hopf vectors at two independently chosen flashes equals ∣cos(2mΔt)∣. A calibrated positive gap through the first quarter turn recovers m. With one event at each time the first orthogonal pair occurs at gap π/(4m). |
| `hopf_metric`, `unitary_track_sign`, `unitary_track_motion`, `unitary_track_chart`, `unitary_track_instant` | On a unitary track the relative sign stays fixed, the two phase rates differ by 2m and their mean square is the spatial speed squared times (2/R)². At each event the speed is at least ∣m∣R/2. |
| `unitary_track_argument`, `unitary_four_phases`, `unitary_track_penalty`, `bounded_angle_zero`, `unitary_inner_circle` | For a cap V below m one oriented angle remains bounded. Averaging over four phases yields 2m ≤ (1+√2−∣bd∣²/4)V. Equality in the uncorrected bound forces a uniform circle of radius √2−1 at zero height in one of two senses. |
| `round_rescale`, `track_not_three`, `round_track_strength`, `unitary_dipole_pair`, `round_track_dipole_bound`, `round_track_bound` | A single round shell and a track at positive mass force strength magnitude five. The speed bound applies to either field orientation and any nonzero charge integral. Its correction equals 9V/16 times the sum of squared normalized axial dipoles a quarter turn apart. |
| `rotated_zero_peak`, `round_track_spectrum`, `round_track_light`, `nullTrack_moving`, `hopf_track_spectrum` | Every allowed speed is realized exactly. With a round shell the light-speed set is 0 < m ≤ (1+√2)/2. Without that condition every positive speed occurs at every positive mass and every strength magnitude 3+2k for k ≥ 1. Instantaneous stops are impossible in this massive family. |
| `frequent_constant_deriv`, `unitary_spot_motion`, `spots_not_three`, `round_shell_strength` | At an accumulation of null readings a path differentiable at that time inherits the two phase rate equations. The round shell and nonzero mass force strength magnitude five. |
| `hopf_vertical_rate`, `unitary_vertical_rate`, `round_spot_transverse`, `round_mass_from_crossing`, `round_track_transverse` | At unit field length the speed perpendicular to the current is m(1 + distance²)/2, including a limit observed along a path with no prescribed shape. |
| `chargeMagnetic_hopf`, `chargeMagnetic_size`, `round_magnetic_product`, `round_magnetic_crossing`, `scaled_magnetic_crossing`, `mass_from_local_field`, `scaled_causal_floor` | At any inverse length, the norm of qB times squared transverse speed is 5m². The magnetic field vector and sampling velocity suffice. A speed cap of one requires at least five critical fields locally. |
| `phase_rate_constant`, `unitary_constant_rates`, `sphere_rate_split`, `pure_latitude`, `counter_meridian` | Constant speed and field radius fix each of the two phase rates by Darboux's theorem. Either a coordinate is fixed or the phases turn oppositely at the mass frequency. |
| `meridian_nullTrack`, `meridian_orthogonal`, `round_spherical_tracks`, `round_pole_dipole`, `round_fixed_projection` | The horizontal circles have zero axial dipole. A pole-to-pole solution has maximal dipole amplitude and the current crosses the track at right angles. Constant speed and a fixed absolute projection suffice. |
| `round_sphere_spectrum`, `unit_sphere_light`, `round_antipodal_light`, `round_zitter_radius` | At light speed the unit sphere allows m = 1/√2 or 1. Requiring opposite points on some sphere allows m = 1 or either endpoint (√2 ± 1)/2. Fixing the distance to the field center to 1/(2m) leaves the two endpoints. |
| `round_analytic_track`, `unitary_track_polynomial`, `ellipse_axes`, `ellipse_offset` | A cluster of flashes extends along a real analytic path. The polynomial for the squared distance plus one, after negative powers are cleared, loses its outer coefficient. Applied twice this forces equal axes, orthogonality and a perpendicular offset. |
| `ellipse_frequency`, `round_ellipse_axes`, `round_ellipse_tracks`, `noncircle_spots_isolated`, `round_ellipse_spectrum` | Even a local cluster on any affine single harmonic forces a horizontal circle at absolute rate 2m or a meridian at m. The allowed centers, radii and absolute rates all occur. |
| `round_orbit_center`, `round_orbit_radius` | Measuring the unit-speed orbit's radius from its own center gives the full closed interval between the two equatorial masses. The center lies on the field axis. |
| `dilate_null_track`, `scaled_track_bound`, `scaled_sphere_spectrum`, `scaled_light_field_spectrum` | The measured speed survives dilation. At unit speed a constant magnitude of qB must be 10m² with mℓ in the torus interval or 5m² with mℓ = 1. Both occur. |
| `track_energy_speed`, `track_energy_cost`, `track_energy_attained` | For an all-time speed cap V the prescribed energy obeys q² E V ≥ 50π²(√2−1)m. The unit cap attains equality and costs more than 2,228 rest energies for q²/(4π) ≤ 1/137. |
| `alongCurrent_examples`, `meridian_wrong_mass` | Both crossing angles occur. Changing the mass preserves the initial column everywhere and the initial null event. The same meridian then sees only an isolated flash near launch. |

## Velocities at a flash and first returns

| Lean name | Result |
| --- | --- |
| `hopfPoint_coordinates_of_ne`, `phase_avoiding_point`, `phase_pair_avoiding_pole`, `unitary_periodic_lift` | Any chosen initial phase rate extends to an analytic track of spatial period π/m, even at an axial event. The mixed coordinates avoid the missing pole. |
| `unitary_phase_projection`, `unitary_launch`, `unitary_tangent_difference`, `unitary_tangent_line` | Two paths meeting at a flash differ in velocity only along the fibre. Every signed component along it is possible. |
| `scaled_flash_tangents`, `scaled_tangent_extension`, `flash_velocity_analytic` | At any field length, with one round shell, every tangent compatible with a cluster of flashes is realized by a repeating track through the same event with that entire tangent. |
| `scaled_flash_choices`, `scaled_flash_speeds`, `flashVelocities_examples`, `repeatingTrack_examples` | At a strength-five flash and V ≥ 0 the number of velocities is 0, 1 or 2 as ‖qB‖ V² is below, equal to or above 5m². A meridian takes two phase cycles to close. |
| `hopfLabel_examples`, `hopfLabel_det`, `hopfLabel_phase`, `hopf_fibre_flash` | The third axis has its own label. Two flashes on the same field line differ by an integer number of half cycles, or whole cycles for equal contrast signs. |
| `scaled_fibre_return`, `scaled_label_return`, `repeating_first_return` | No roundness needed. A continuous flash path takes nπ/m with positive integer n to revisit a fibre. The constructed tracks first return to both the same line and the same position at π/m. |
| `scaled_launch_bound`, `scaled_window_bound`, `scaled_origin_example`, `scaled_launch_spectrum`, `scaled_window_spectrum`, `scaled_all_time_spectrum` | For the round family with q ≠ 0 and magnitude five, mℓ ≤ 2V permits a speed cap V at one event. A nonempty window requires and admits mℓ < 2V. A cap over the whole history requires and admits 2mℓ ≤ (1+√2)V. |
| `launch_energy_speed`, `launch_energy_cost`, `launch_energy_attained` | Even a single speed reading at an accumulation of flashes requires 2q² E v ≥ 25π²m. The sharp bound is attained at the origin. For v ≤ 1 and q²/(4π) ≤ 1/137 the field costs more than 1,344.99 rest energies. |

## First field-line period and possible masses

| Lean name | Result |
| --- | --- |
| `hopfForm_reflect`, `hopfForm_labels`, `hopfPair_track_phase`, `rotating_ratio_labels` | Including the third axis, a nonzero degree-k homogeneous polynomial vanishes on at most k labels. Every reading one or more phase cycles later lies in a common such set with the initial label. |
| `hopfForm_local_chart`, `projective_local_unique`, `projective_global_unique` | The ratio along a differentiable track has nonzero time derivative. It is locally invertible at every label visited. Two tracks lifting the same ratio that meet in label agree in label for all time. |
| `projective_period_bound`, `hopfPair_label_period`, `least_label_period`, `scaled_fibre_clock`, `scaled_first_five` | The first return to a field line is nπ/m, with 1 ≤ n ≤ k, independent of starting time. Subsequent returns are exactly its positive multiples. For strength magnitude five n = 1 without any shell assumption. |
| `positive_ring_rate`, `locked_loss_rate`, `ringPoint_first`, `scaled_circle_first`, `scaled_circle_wave`, `scaled_circle_speed` | Normalized waves of different winding and either field sign can lock to the same circular path with prescribed speed and first field-line period. |
| `mass_from_fibre_time`, `common_track_masses` | For one fixed field with strength magnitude 3 + 2k and first period T the possible positive masses are nπ/T, 1 ≤ n ≤ k. Even the entire trajectory and current velocity can coincide for all k candidates. |

## Equal currents at unequal masses

| Lean name | Result |
| --- | --- |
| `weighted_divergence_zero`, `hopf_test_integrable`, `hopf_weight_balance` | A cutoff pairs its gradient with the linear coordinate factor in the flux. No integrable first moment is needed. A drift field then gives an exact identity for all C¹ tests of ‖ξ‖². |
| `monomialWeight_integral`, `monomialWeight_split`, `monomialWeight_balance`, `monomialWeight_pure`, `monomialWeight_exact`, `monomialWeight_pos`, `monomialWeight_quadratic` | The physical norm squared of a single sector ξᵃηᵇ times the seed is π² (2a−1)!! (2b)!! / (2a+2b+1)!!, with the first factor one at a = 0. The three degree-two values in units of π² are 1/5, 2/15 and 8/15. |
| `hopfForm_power`, `power_density_integral`, `hopfPair_power_charge`, `ringWeight_examples`, `ringPowerWave_equations`, `ringPowerWave_charge`, `ringPowerWave_examples` | Two calibrated powers give exact C² Dirac waves and a sum of two charge costs, including zero and positive controls. |
| `locked_loss_column`, `ring_power_flash`, `ring_power_column`, `ring_power_current`, `ringPowerWave_density` | On the entire moving fibre the columns differ from a reference by a common phase per column. Density agrees everywhere on the swept torus at equal amplitude. |
| `ringWeight_eq_iff`, `ringWeight_unique`, `ringPowerWave_match_iff`, `ringWeight_seven` | Equal charge costs of two different powers select one modulus. For normalized pairs, equal density at one point of the torus is equivalent to equality of the two sums of costs. |
| `unitHopfMode_iff`, `unitHopfMode_examples`, `UnitHopfMode.flip`, `UnitHopfMode.dilate`, `matched_ring_modes` | Unit-charge spatial zero modes have the existing amplitude spectrum. A single coefficient normalizes both columns whenever the costs agree. |
| `fixed_flash_speed`, `scaled_flash_speed`, `delayed_mass`, `quarter_lap_test` | At a fixed place a flash gives speed abs(cos(2mδ)) after any delay δ. The first period T and known k put δ = T/(4k) in the invertible range. A quarter lap separates masses m and 2m at the two extremes of speed. |
| `FibreMatch.chart`, `FibreMatch.track`, `FibreMatch.flip`, `fibreMatch_examples`, `FibreMatch.winding`, `matched_mass_pair`, `fibre_match_spectrum` | Any two allowed masses can agree on a rotating fibre for both signs of the field. The modulus can depend on the pair. The waves must have the individual allowed windings. |
| `ring_constant_modulus`, `UnitHopfMode.represent`, `UnitHopfMode.ring_profile`, `top_winding_compare`, `top_winding_match_iff` | The highest winding has constant upper polynomial. Matching its moving density forces a monomial even allowing arbitrary mixtures. One travelling probe gives the necessary condition. |
| `ringWeight_step`, `ringWeight_interior`, `ringWeight_half`, `ringWeight_ends`, `top_match_ends`, `two_tori`, `no_top_triple` | A strict interior bound leaves just two possible tori for each comparison with the highest winding and excludes triples that include that winding. |
| `inner_ratio`, `FibreMatch.equator`, `matched_seven`, `seven_match_iff`, `twin_circle` | At strength magnitude seven the squared chart modulus must be 4 or 2/3. Both occur on unit-speed paths at any field length with common four-current, unit charge and a distinguishing fixed probe. |

## Reading mass from local coherences

Use ℏ = c = 1, a real minimally coupled four-potential and a
commuting four-component Dirac solution. Write ρ = j⁰, σ = ψ†βψ,
P = 2 Im(ψ₀*ψ₂ + ψ₁*ψ₃), so Q(j) = σ² + P². The observed matrix
D = ψψ† includes the density. All derivatives use calibrated
coordinates. No Maxwell equation, spectral assumption, global
regularity or specified track enters the general readout.

| Name | Result |
| --- | --- |
| `mass_frame_gram`, `massMoments_gap`, `massFrame_remainder`, `massFrame_exact_iff`, `massFrame_pseudoscalar`, `massFrame_examples` | The four columns (β, α)ψ are real-orthogonal. The squared error projecting ρψ on them is ρP². |
| `massFrame_residual`, `massFrame_kernel`, `columnSource_expand`, `columnSource_kernel`, `source_examples` | Eliminate four unknowns by projection, including at a node. |
| `dirac_column_iff`, `same_spinor_iff`, `mass_reassignment` | For mass difference δ and upper potential difference w = qA − q′A′ the same spinor solves both equations exactly if w⁰P² = 0, w⁰σ + δρ = 0 and ρw = w⁰j at every event. At σ ≠ 0 and P = 0 use w = −δj/σ. |
| `mass_difference_shell`, `mass_difference_bound`, `same_scalar_potential_mass`, `fixed_potential_mass`, `asymptotic_mass_unique` | At nonzero density Q(w) = δ². Agreement of the effective scalar potentials once, or in the limit along nonzero events, fixes the mass for identical complex waves. |
| `columnSource_error`, `mass_error_scalar_zero`, `mass_error_timelike` | The least squared equation residual over all potential shifts is δ²ρP²/Q(j) for timelike current and δ²ρ at σ = 0. |
| `densityMatrix_entry`, `densityMatrix_phase`, `densityJet_phase`, `densityJet_value`, `centeredSlope_action`, `densityOperator_source`, `zero_density_operator` | A common phase disappears from D and its coordinate derivatives. Centering each derivative by half its trace recovers the mass column up to real potential terms. |
| `coherenceMass_column`, `coherenceMass_dirac`, `flash_coherence_mass`, `density_jet_unique_mass` | D and its four first derivatives at one event give m if ρ ≠ 0 and either σ = 0 or P ≠ 0. This includes every nonzero null current. |
| `density_mass_spectrum`, `same_spinor_no_reading`, `smooth_mass_reassignment` | At any nonzero target coupling and with unrestricted real potentials a history of D allows precisely one mass or all masses. In the latter case the same spinor works. The new potential inherits smoothness away from nodes. |
| `strength_offset`, `upper_mass_offset`, `one_spinor_all_masses`, `one_sector_history`, `mass_offset_external` | A normalized upper mode with positive density everywhere admits every mass with a constant scalar potential offset. With fixed potential a change of phase keeps D identical at all masses. The magnetic field is nonzero and Gauss fails. |
| `coherenceMass_examples`, `mixed_mass_reading` | A nonzero null example, a reading with both invariants nonzero, a silent upper mode and a node. |

## Two parameters from the wave's own field

Here D = ψψ†, σ = ψ†βψ and U = j/σ. Work at a point where σ ≠ 0
and choose any nonzero component k. All partial derivatives are in
calibrated coordinates. F is the electromagnetic tensor and M the
Maxwell operator with the output index raised. The density formula
for the effective potential V uses just D and its first derivatives.
Set C = M(U), K = M(V).

| Name | Result |
| --- | --- |
| `phaseGradient_diff`, `phaseGradient_closed`, `phaseGradient_examples` | The raised logarithmic phase derivative of a nonzero C² component is differentiable and has zero field strength. |
| `densityOperator_action`, `density_current`, `density_direction`, `projectedPotential_column`, `chartPotential_dirac` | In matrix Dirac, V = qA + mU + the phase gradient of component k. No global phase choice. |
| `chart_field`, `field_component_mass`, `same_matrix_field` | F(V) = qF(A) + mF(U). One nonzero coefficient and the corresponding effective field component fix the mass. |
| `MaxwellSource.fieldCurrent_eq`, `fieldCurrent_linear`, `fieldCurrent_combination`, `chart_current` | Lorenz Maxwell implies M(A) = qj. Local equality of field tensors suffices to take the next derivative. |
| `density_source_identity`, `self_field_mass`, `mass_and_charge` | For C² self-consistent solutions K = q²j + mC. A nonzero C component gives m for known q². A nonzero two-row determinant gives both m and q². |
| `same_matrix_source`, `unequal_mass_vacuum` | Two solutions with the same D satisfy (q'² − q²)j = (m − m')C. At fixed charge magnitude different masses require σ ≠ 0, P = 0 and C = 0 wherever j⁰ ≠ 0. |
| `density_data_zero`, `fieldCurrent_zero`, `density_data_nonzero` | Zero controls and a massive sourced example with nonzero projection, effective potential and response. |

## Finite stationary currents and local identification

Assume C² fields in the coupled equations, q ≠ 0, time-independent
four-current j, everywhere positive j⁰ and finite total number.
No assumption on the phase, spin, field energy or spatial symmetry
is used. Compare with arbitrary C² coupled solutions. Measurements
record D = ψψ† on open spacetime neighborhoods.

| Name | Result |
| --- | --- |
| `densityJet_congr_at`, `chartPotential_congr_at`, `fieldCurrent_congr_at`, `local_matrix_source` | The comparison (q′² − q²)j = (m − m′)C holds at the center of any patch where the two matrices agree and σ ≠ 0. |
| `stationary_direction`, `stationary_solenoidal`, `stationary_must_flow` | With a silent first-order test, j/abs(σ) is a steady future unit vector, the spatial current is conserved and some spatial component is nonzero on each slice. |
| `stationary_source_not_proportional`, `stationary_source_rank` | In that case C cannot equal d j for any constant d on a slice. Fix any reference location and the time component there. A second independent row exists on the same slice. |
| `two_event_mass_charge`, `stationary_density_readout` | The two rows can use different local phase references. Either a first-order reading gives m or the two rows give both m and q². |
| `stationary_two_neighborhoods`, `stationary_density_mass_unique` | At most two spacetime neighborhoods determine m among all competitors. If σ ≠ 0 somewhere, the same pair also determines q². |
| `densityMatrix_smul_real`, `densityMatrix_dilate`, `coupled_gain`, `coupled_sign`, `coupled_zoom_gain` | Exact gain, charge sign and dilation symmetries including the physical potential. The sign reversal leaves even the spinor unchanged. |
| `stationary_gain_comparison`, `stationary_calibration_iff` | D′(x) = g D(rx) requires m′ = rm even on the two patches. With σ ≠ 0 somewhere it also requires q′²g = q²r³. For r,g > 0 these conditions suffice for a global realization. |
| `stationary_prescribed_control` | Without the Maxwell condition the normalized external example has steady current, meets the wave hypotheses and fits every mass. |

### Rigidity used in the stationary inverse theorem

Write the future unit vector as (f,V) and j = S(f,V), S > 0.
The spatial equations under the rejected proportionality are
∆f = cSf and ∆V − ∇div V = cSV for a signed constant c.

| Name | Result |
| --- | --- |
| `tested_divergence_limit`, `nonnegative_divergence_zero`, `flow_no_decrease` | One-sided divergence of an integrable flux vanishes. A monotone observable of a conserved finite flow is constant along it, with no bound required on the observable. |
| `unit_tangent`, `unit_gradient_bound`, `unit_curvature`, `static_expansion`, `static_no_expansion`, `static_focusing` | V·∇div V = cS − (‖∇V‖² − ‖∇f‖²). The subtracted term is nonnegative, with equality only at zero derivative. The sign c ≤ 0 forces c = 0 and V = 0. |
| `radial_mean_tests`, `radial_difference`, `subharmonic_envelope` | A nonnegative entire C² function on three-space with nonnegative integrable Laplacian is bounded. |
| `spatialGaussian_integrable`, `spatialGaussian_zero_not_integrable`, `gaussian_overlap`, `gaussian_pair_nonneg` | A positive Gaussian coefficient gives an integrable test and a nonnegative quadratic form on signed L¹ data. Zero coefficient fails integrability. |
| `correlation_nonzero`, `spatialCorrelation_bounded`, `spatialCorrelation_test`, `spatialCorrelation_swap` | A translated bounded continuous field against an integrable input gives a bounded continuous correlation. The two integration orders agree. |
| `translated_divergence`, `translated_ampere_test`, `ampere_correlation`, `cutoff_laplacian_continuous`, `ampere_gaussian` | The divergence term cancels against the conserved current. Passing to Gaussian tests preserves the exact scalar identity. |
| `gaussianIntegral_examples`, `gaussianIntegral_derivative`, `gaussian_fine_limit`, `gaussian_coarse_limit` | Differentiating the Gaussian integral by inverse length moves the Laplacian onto the test. The two limits are a multiple of the central value and, for zero-mean input, zero. |
| `ampere_correlation_antitone`, `ampere_pairing_nonpos`, `static_current_rigidity` | For c ≥ 0 the integral of J·V is nonpositive, where J is the spatial current. Both signs therefore force c = 0, f = 1 and V = 0. |
| `static_field_gauss`, `static_field_ampere`, `static_gaussian_control`, `static_uniform_control` | Exact reduction to space of the operator on a stationary vector. A finite rest profile meets the spatial assumptions. A uniform moving profile violates integrability and the conclusion. |

## Exact stationary sheets

The profile depends on x¹ only. Write ψ = (f,0,0,ig), qA = (B,0,H,0),
a = f+g, b = f−g, h = −B−H and k = −B+H. There is no transverse
decay. The scalar experiment observes just j⁰ = (a²+b²)/2.

| Name | Result |
| --- | --- |
| `global_of_compact_endpoints` | A C¹ autonomous system extends to all real times if solution endpoints admit uniform compact bounds up to every finite time. |
| `planar_floor`, `planar_exp_bound`, `planar_pair_bound`, `planar_weight_bound` | Convexity and the cancellation in (a²/k + b²/h)' give a uniform bound on each finite interval. |
| `planar_global_control`, `planar_global`, `near_planar_seed`, `planar_perturbed_global` | Global solutions for h,k positive initially with vanishing slopes, and for a parameter box with nonzero slopes allowed. |
| `planar_system_examples`, `planar_weight_examples`, `planar_data_examples`, `planar_current`, `planar_scalar`, `planar_blind` | Test data and bilinears. The pseudoscalar vanishes throughout. |
| `planar_dirac`, `planar_maxwell`, `planar_regular`, `planar_no_field`, `planar_not_integrable` | The full C² matrix and sourced Maxwell equations hold. Zero initial potential slopes give zero central field. Nonzero central density prevents finite number. |
| `planar_amplitude_jet`, `planar_direction_jet`, `planar_response`, `planar_reading`, `exists_planar_reading` | For every m > 0 and q ≠ 0 there is a sheet with zero central field, no first-order reading nearby and central values K² = −m, K⁰ − K² = q². Here superscripts label components. |
| `planar_spinor_jet`, `densityJet_second`, `density_two_jet`, `planar_two_jet_alias` | A rectangle of parameter pairs shares the complete central wave and density through second order. The two response measurements still determine both parameters. |
| `planar_regular_all`, `leibnizPair_examples`, `planar_recurrence`, `sheet_derivatives` | Smooth profiles and exact spatial derivatives through order six at a = b ≠ 0 with zero central field. The identities also cover zero amplitude. |
| `sheet_third`, `sheet_read_correct` | With m > 0, q ≠ 0 and nonzero central amplitude, three derivatives give m off the indicated degeneracies. Six give (m,q²) if the slope is nonzero or the second derivative vanishes. |
| `sheet_five`, `sheet_sixth_sharp`, `normalDensity_planar`, `sheet_five_solution` | At m ≥ 1 and mq² = 4, global coupled solutions have central density derivatives 1,1,1,1,−15,−79 through order five. The next is −255 + 4q⁴. |
| `sheet_zero`, `normalDensity_zero`, `sheet_symmetric_control` | Zero input and a nonzero sheet with zero slope and nonzero curvature give no result from this scalar test. |

## Static normalized family with real amplitude ratio

Use the above inverse problem at fixed nonzero q. Set r to
the lower-to-upper amplitude ratio and d to the coefficient of
the shift in qA along (1 + r², −2r n), with n the unit Hopf direction.
The length is one. No self-field solution is assumed.

| Name | Result |
| --- | --- |
| `tiltWave_base`, `tiltWave_charge`, `tiltWave_density`, `tiltWave_current`, `tiltWave_scalar`, `tiltWave_square`, `tiltWave_examples` | Every ratio gives unit charge, the same everywhere positive density and P = 0. The current is lightlike at r² = 1. |
| `tiltWave_inverse`, `tiltPotential_dirac`, `tiltPotential_iff`, `tiltPotential_examples` | The potential shift has the stated form and m = (r² − 1)d. Away from equal weights any mass fixes a unique potential. At equal weights m = 0 and d may be any real function. |
| `tiltWave_continuous`, `tiltWave_jet_continuous`, `tiltWave_readout` | The column and each measured first derivative are continuous through r = 1, where the inverse test changes from no reading to mass zero. |
| `tiltPotential_magnetic`, `tilt_field_mass`, `tilt_field_escape` | For r ≠ 0 a central field component fixes the mass. Along any sequence r → 1 at fixed nonzero m its magnitude diverges. |
| `tilt_electric`, `tilt_external`, `tilt_energy_density`, `tilt_finite_energy_iff`, `finite_tilt_mass` | For constant d the field fails Gauss and its energy is finite exactly when rd = 0. At r ≠ 0 even allowing all real potentials, finite field energy on one slice forces m = 0. |

## Axial measurements and the cost of spin

Use a commuting C¹ Dirac column, real electromagnetic potential
and ℏ = c = 1. Write L for the axial current and ζ for twice
the imaginary part of the overlap of the upper and lower pairs.
On a snapshot assume ∂ₜL⁰ = 0. For a movie assume L⁰ returns
pointwise unless the endpoint term is shown. Global readings
require integrable number density on the domain of integration.

| Name | Result |
| --- | --- |
| `axial_trace`, `pseudo_trace`, `axial_z`, `axial_examples`, `axial_le_density`, `pseudo_le_density` | L and ζ are linear in D. L³ is twice the spin projection. Each component and ζ have magnitude at most ρ. |
| `axial_divergence`, `axial_slice`, `steady_axial_time` | ∂μL^μ = 2mζ with cancellation of the potential. Stationary D suffices for the snapshot condition. |
| `axialRatio_examples`, `axialRatio_eq`, `axialRatio_gain`, `axialRatio_error` | The reading −S/(2P) declines a zero denominator, is independent of common gain and has a certified absolute error bound if the measured denominator clears its error bar. |
| `localized_signal`, `compact_divergence_pairing`, `axial_window_balance`, `local_axial_mass`, `local_snapshot_mass` | If ζ ≠ 0 anywhere, two integrals give m in any neighborhood there. Use a compact window and its derivatives in spacetime, or in space for a snapshot. |
| `sine_divergence`, `divergence_moment`, `axial_sine_balance`, `polarized_snapshot_mass`, `polarized_has_signal` | Nonzero integrated axial component forces a reading at every sufficiently small nonzero spatial wave number and a nonzero ζ somewhere. No first moment needed. |
| `pseudo_mean_zero`, `axial_dipole`, `spin_dipole_rule` | For m ≠ 0 the integral of ζ vanishes. When its first moment exists, integrated spin equals −m times the signed dipole of ζ about any center. |
| `time_integrated_pd`, `integrated_axial_divergence`, `movie_sine_balance`, `axial_charge_change`, `polarized_movie_mass`, `movie_axial_dipole` | For a movie the balance includes the difference of L⁰ at the ends. When it vanishes the same mass reading and dipole law apply to the entire interval. |
| `axial_projection`, `recurrent_axial_projection`, `recurrent_spin_sine`, `recurrent_spin_width` | For the normalized coupled wave with stress decay and one momentum return, spin uses part of the energy and speed gap. The bounded sine test retains the endpoint term. |

### Spin and axial width

Let N > 0 be integrated number, u = 2m(z − d), s the magnitude
of integrated L³ divided by N, X the integral of u²ρ divided by N.
Take m ≠ 0 and finite X. Any coordinate and any center work.

| Name | Result |
| --- | --- |
| `spin_test`, `spinWeight_smooth`, `spinWeight_budget`, `spinWeight_examples` | A spatial divergence identity gives a weighted inequality. An odd C¹ test gives the quadratic cost with a nonpositive tail correction. |
| `spin_width_test`, `spin_log_bound`, `spin_disk_bound`, `spin_unit_cap`, `spin_width_bound` | For every a ≥ 0, as ≤ X/2 + a − 1 + exp(−a). Optimize over a. |
| `snapshot_spin_width`, `movie_spin_width` | X ≥ 2[s + (1 − s) log(1 − s)] and s² + max(1 − X/2, 0)² ≤ 1. X ≤ 1 gives s < 0.81332. Full alignment requires X ≥ 2. |
| `polar_line_deriv`, `polar_voltage_explicit`, `channel_dirac`, `channel_smooth`, `channel_density`, `channel_polarized`, `channel_pseudoscalar`, `channel_external` | Direct verification of the rounded confining profile of Campos et al. with a transverse Gaussian. At every b > 0 it solves the prescribed Dirac equation, with L³ = ρ. Nonzero amplitudes fail Maxwell sourcing. |
| `gaussian_cross_section`, `laplace_cylinder_moments`, `rounded_cylinder_bounds`, `channel_normalization`, `sharp_aligned_width` | At m = 1/2 the normalized static family has 2 ≤ X ≤ 2 exp(b), proving optimality at s = 1 for prescribed fields. |
| `channel_reading`, `moving_snapshot_alias` | The channel gives the exact dipole reading 1/2. With ∂ₜL⁰ unrestricted one fixed field and one normalized initial spinor with ζ = ρ > 0 everywhere fit every mass. |

## Sharp axial thickness at every polarization

Take m = 1/2, q = 1, a prescribed continuous real potential and
a static normalized C¹ spinor. Here s is the integrated axial
component L³ and X the second moment of z about zero. The potential
can vary with the desired accuracy.

| Name | Result |
| --- | --- |
| `bend_action`, `bent_dirac`, `bent_rest`, `bent_external` | A channel with tilted spin solves the Dirac equation with zero spatial current. The potential fails the Maxwell equation for nonzero amplitude. |
| `shift_cross_section`, `bent_spin`, `bent_width` | A z-dependent transverse translation leaves slice integrals unchanged, reducing both readings to one dimension. |
| `bend_mass_balance`, `bend_width_balance` | The total number before normalization is independent of the bend location. A second identity keeps the contribution of both ends to the width. |
| `bend_spin_limit`, `bend_second_limit`, `bend_target`, `sharp_partial_width` | At fixed bend distance a the normalized limits are 1 − exp(−a) and 2[1 − (1+a)exp(−a)]. Adjusting a gives the target s exactly at finite rounding. |
| `side_dirac`, `side_normalization` | Spin along x gives zero projection along z and X = 1/(2b) for every b > 0. |
| `sharp_spin_width` | For each s in [0,1] and δ > 0 a positive density with zero spatial current has exact spin fraction s and X within δ of the logarithmic lower bound. None of these waves sources its own field. |

## Strict polarization and a length from electrostatic sheets

Use the classical equations in Zitter.SelfField with ℏ = c = 1.
For the local and movie results take m,q ≠ 0 and C² fields.
The sheet reduction takes m ≥ 0 and h = −qA⁰. The two real
amplitudes in (f,0,ig,0) depend on z alone, with ρ = f² + g².

| Name | Result |
| --- | --- |
| `axial_extreme`, `aligned_split`, `aligned_velocity`, `aligned_curvature`, `aligned_field_zero` | If L³ = ±ρ on an open patch with fixed sign, both transverse electric and magnetic components vanish wherever ρ > 0. This part permits a prescribed field. |
| `aligned_density_flat`, `aligned_slice_zero` | With Maxwell, positive density is locally constant transversely. If the magnitude of L³ equals ρ in a spacetime neighborhood of every point on a slice, finite number there forces that slice to vanish. |
| `movie_spin_strict`, `normalized_spin_strict` | Integrate the absolute local projection before averaging. The result is strictly less than the positive finite integrated number on a slab. For unit normalization the upper limit is the duration. |
| `axialSheetFlow`, `axial_density_deriv`, `axial_density_pos`, `axial_sheet_global` | The four real sheet equations admit global C² solutions for all initial data. ρ′ = 4mfg. Positive initial density stays positive. |
| `axialSheetColumn`, `axialSheetPotential`, `axial_sheet_current`, `axial_sheet_spin`, `axial_sheet_dirac`, `axial_sheet_maxwell` | For q ≠ 0 the whole column and electrostatic potential solve the coupled equations, with zero spatial current and L³ = ρ. |
| `axial_sheet_crossing`, `axial_sheet_ruler`, `axial_sheet_samples` | With q ≠ 0 and positive initial density, f² = g² somewhere. For G,r > 0 the maximum absolute derivative of log(Gρ(rx)) is 2mr. At m > 0 every finite secant is strictly smaller in magnitude. |
| `aligned_sheet_exists`, `aligned_external_exists`, `axial_sheet_uncharged` | A coupled aligned sheet has infinite number. A normalized aligned example in a prescribed field fails Maxwell. In the formal q = 0 ODE a constant profile misses the slope reading. This last control does not give a potential at q = 0. |

## Reading a length and testing a lepton mass pattern

All results here are in Zitter.Spectroscopy. The input equations and
numerical sources appear in [the working note](paper/ruler.pdf). No
external spectroscopy formula or charged-lepton relation is derived
from the classical Dirac equation.

| Name | Result |
| --- | --- |
| `spectral_ruler`, `spectral_pair_exists` | Conditional on the leading triplet 1S–2S and ground hyperfine formulas, every positive frequency pair f,g fits and gives r₀ = 27cg/(1792πf²). |
| `spectral_triple_iff`, `spectral_leading_excluded` | The leading triplet decay rate d fits exactly iff fd/g² = 12(π²−9)/49. The displayed measurement margins give a strict contradiction. |
| `spectral_corrections`, `spectral_rescaling` | Exact effect of arbitrary multiplicative corrections. A common calibration factor leaves both ratios fixed and divides the inferred length by that factor. |
| `hyperfine_increasing`, `hyperfine_inverse`, `hyperfine_ruler`, `hyperfine_two_roots` | With the first relative hyperfine correction 1 − ka, k > 0, the scaled ratio a²(1 − ka) has a unique inverse up to the turn at a = 2/(3k). Extending beyond it can give two positive roots. |
| `koide_heaviest`, `koide_ruler`, `koide_controls` | For ordered positive square roots the exact Koide relation picks the larger root. A measured ratio and a calibrated tau rest energy then give a conditional length. |
| `koide_phase_family`, `fixed_phase_ratio`, `fixed_phase_shift` | The cyclic family satisfies the quadratic identity at every phase. The extra phase 2/9 predicts a muon-to-electron mass ratio between 206.7703159 and 206.7703161. A decrease of 9.7 to 10 ppm is needed in the broad test window. |
| `symmetric_monomial`, `symmetric_five` | A symmetric polynomial of total degree at most five in three variables is affine in the product when the sum and pair sum are fixed. |
| `triple_variation`, `symmetric_flat`, `symmetric_competitor` | At a strictly ordered triple the product is a local coordinate. Under the degree bound, local minimality forces a constant value on the entire level set. Every positive ordered triple has different ordered competitors arbitrarily close. |
| `ordered_triple`, `sextic_selection` | The sum, pair sum and product determine the ordered triple. A nonnegative symmetric polynomial of degree exactly six can have any prescribed ordered positive triple as its unique ordered zero. |

### Coefficients under a chosen symmetry and degree

With first square root 1 write the others v,w in increasing order.
Take R = v² in [206.76825,206.76831] or the tighter
[206.7682781,206.7682873]. Height is the largest absolute integer
coefficient on ordinary monomials. The two minima concern the shape
along the circle with sum and pair sum held fixed.

| Name | Result |
| --- | --- |
| `koide_product`, `product_denominator`, `product_mediant`, `koide_mediant_exists` | Under exact Koide the normalized product 12vw/(1+v+w)³ lies between Farey neighbors. Denominators are at least 17489, and 433/17489 is attained in the broad interval. |
| `familySextic`, `family_symmetric`, `family_elementary`, `family_quadratic` | Expansion of the seven symmetric homogeneous sextic orbit sums. On the circle only a quadratic function of the product remains. |
| `StrictShapeMin`, `shape_minimum_iff`, `shape_minimum_controls` | A quadratic in the product selects a distinct triple strictly iff its slope vanishes there and its curvature is positive. A square supplies a minimum and a constant fails. |
| `family_vertex`, `sextic_coefficient_bound`, `sextic_coefficient_attained` | With exact Koide the minimum height in the broad window is 1151. |
| `tight_coefficient_bound`, `tight_coefficient_attained` | With exact Koide the minimum in the tighter window is 3343. A separate bracket and continuity argument realize 1258/50811 there. |
| `family_vertex_general`, `spread_window`, `relaxed_coefficient_bound`, `relaxed_coefficient_attained` | Allowing 58.9676 ≤ w ≤ 58.9708 gives minimum height 14 in both windows. The attaining example departs from exact Koide. The calibration of this w interval uses the reference electron mass. |

## A finite scale from a nonlinear gap equation

These results live in `Zitter.MassScale`. See [the working note](paper/gap.pdf).
In squared momentum x, P = x²M′, P′ = −a x M/(x+M²),
P(0) = 0 and P(L)+LM(L) = LB. Require continuity of M and P,
the equations in the open interval and L > 0. The crossing u
satisfies M(u)² = u. Nonlinear here refers to the specified
rainbow truncation.

| Name | Result |
| --- | --- |
| `LadderGap`, `ladder_zero`, `ladder_free`, `ladder_example`, `ladder_example_selects` | Zero source admits the zero solution. A free constant solution requires the matching bare mass. An engineered interaction has a positive profile with infrared mass Λ. |
| `gap_comparison`, `LadderGap.response`, `LadderGap.unique`, `no_gap`, `LadderGap.source`, `electron_test` | For 0 ≤ a(x) ≤ b(1−b), 0 ≤ b < 1, the weighted response is bounded by the source difference. Zero source forces zero at and below threshold. A lab strength ceiling and L/x ≤ 10⁴⁵ require source fraction at least 0.83. |
| `positive_comparison`, `positive_unique`, `matched_unique`, `LadderGap.dilate` | At most one strictly positive solution for a common nonnegative source or common homogeneous slope if a > 0 in the interior. Scaling mass by s takes L to s²L. |
| `LadderGap.order`, `infrared`, `crossing`, `crossing_slope` | At zero source and 0 ≤ a ≤ 2 a positive profile has a unique Euclidean crossing. For constant a > 0 the negative log slope there is at most a/3. |
| `flux_window`, `slope_window`, `contact_hierarchy` | b/2 times u/L ≤ b−r ≤ (u/L)^(1−2b) for a = b(1−b), P(L) = −rLM(L). With the stated contact inputs the excess g−(1−b)² lies strictly between 4 × 10⁻⁴⁶ and 3 × 10⁻⁴². |
| `gapAverage`, `gap_volterra`, `gap_initial`, `slope_deriv`, `band_limit`, `gap_shoot`, `ladder_threshold` | A weighted contraction constructs the regular solution starting at 1. Shooting and dilation give an everywhere-positive profile for zero bare mass exactly when the fixed nonnegative coefficient exceeds 1/4. |
| `gapPhase`, `phase_deriv`, `phase_advance`, `phase_delay`, `early_delay`, `LadderGap.hierarchy` | The nonlinear delay in log squared momentum has a positive early contribution and a finite upper bound. |
| `log_profile`, `gap_envelope`, `gap_remainder`, `gap_oscillator`, `miransky`, `LadderGap.excess` | For T = log(L/u) ≥ 64 the phase shift π/√(a−1/4) − T lies in [2.45,3.75]. |
| `log_planck_window`, `electron_window`, `planck_multiplier`, `multiplier_no_integer` | The electron test requires a frozen strength multiplier strictly between 144.0001 and 144.014. |
| `charged_spacing`, `charged_integer_cost` | At the shared cutoff the required increments strictly decrease. Any common integer units put the first coefficient above 2100 units. |
| `fundamental_cost`, `color_window_example` | For the frozen two-loop SU(N) ansatz the necessary window starts at N = 392, F = 1567. This pair passes the window only. |

## Screening and a common critical coupling

Work in `Zitter.MassScale`. See the [screening note](paper/screening.pdf)
for the precise hypotheses. The screened model differentiates the whole
kernel including the running coefficient. T is log squared cutoff in
units of the reference mass. The one-species inverse coupling at
the upper boundary is W(exp T). Standard-function names use the
[usual conventions](https://dlmf.nist.gov/13). Lean uses real integrals.

| Name | Result |
| --- | --- |
| `kondo_inverse`, `kondo_to_moment`, `moment_to_kondo`, `kondo_boundaries` | The integrated variable A = w²B′/(c(w−1)) removes the pole at 1 from the Kondo–Nakatani mass equation. Recover B = A−A′. Both boundary conditions transform for w > 1, c > 0. |
| `kondo_indicial`, `moment_to_kummer`, `kummer_to_moment`, `kummer_boundaries`, `kummer_determinant` | A = wᵏ F, k²−k = c, gives Kummer parameters k−c, 2k. The determinant tests nonzero coefficients for any supplied basis. |
| `RunningGap`, `running_of_integral`, `RunningGap.integral`, `screen_kernel`, `screen_ir`, `RunningGap.flux_path` | Integral and first-order equations agree. The bounded ratio z = 9J/(4WxM) ends at 1 and starts at most 0.05 at x = 1. |
| `ScreenPath`, `screen_curve_crossing`, `screen_residual`, `screen_forget`, `screen_distance_bounds`, `ScreenPath.nine_places`, `RunningGap.endpoint` | For T ≥ 86 an exact rational comparison puts W(exp T) strictly between 4.71348682572 and 4.713486828, rounding the effective coupling to 1.999534168. |
| `causal_volterra`, `screen_initial`, `screen_shoot`, `log_screen_exists`, `vp_screen_exists`, `not_screen_path`, `running_gap_excluded` | A causal contraction and first zero give positive solutions for both smooth laws at s ≥ 107. An endpoint W ≥ 19.9 precludes a path ending at 1 or a positive zero-source branch. |
| `ScreenPath.drift`, `ScreenPath.flux_small`, `screen_difference`, `screen_error`, `ScreenPath.agreement`, `RunningGap.agreement`, `RunningGap.spread`, `screen_limit` | Endpoints of any two branches of length at least N ≥ 86 differ by at most 300(N+1)⁷ exp(−N). Arbitrarily long examples give a unique limit. |
| `tricomi`, `tricomi_deriv`, `tricomi_equation`, `screen_b_order`, `screen_b_root`, `tricomi_path` | Two parameter shifts of a Laplace integral yield a function with exactly one root d ≥ 4.5 and an exact comparison path. |
| `RunningGap.tricomi_bound`, `tricomi_limit_iff`, `tricomi_critical` | For p = (2√10−3)/4 the integral form of U(p−2,2p+5/2,d) = 0 on d ≥ 4.5 characterizes the uniform limit. The pairwise bound holds against d with N = T. |
| `log_screen_nine`, `log_screen_rounding_test` | For the regulated logarithm and T ≥ 86 the bare convention 3π/(s−T) exceeds 1.999534163 by more than 4.5 × 10⁻⁹. |
| `vp_normalization`, `vp_log_moment`, `vp_shift`, `vp_log_deriv`, `RunningGap.zero_offset`, `RunningGap.vp_offset` | The massive profile has an offset 5/3 with remainder bounded by 6/x. Both offsets yield explicit hierarchy intervals. |
| `screen_threshold_shift`, `screen_mass_ratio` | With the same s ≥ 107 and cutoff, the two log hierarchies differ by 5/3 within 10⁻²⁰ and the mass ratio is in (0.4345981,0.4345983). |
| `screen_forward`, `screen_laboratory`, `screen_twelve`, `screen_integer_test` | With external coupling and Planck-scale targets, multiplying the low-energy coupling by 12 puts the two estimates on opposite sides of the electron. Every positive integer misses each lepton for either prescription and for the zero-offset endpoint. |

## How the screened endpoint is approached

The [scaling result](paper/screening.pdf#page=8) uses the preceding
one-species assumptions. Put C = Γ(p), K = C²/(10 M\_*(d)²), where M\_*
is `criticalMass`. Write ρ = m/Λ = exp(−T/2) and η = d/W(exp T) − 1.
The linear problem uses the same log interval T with a hard infrared
boundary. The numerical value of K is an independent check.

| Name | Result |
| --- | --- |
| `tricomi_scale`, `critical_moment_deriv`, `critical_mass_deriv`, `critical_source_deriv`, `critical_moment_limit`, `critical_mass_limit`, `critical_growth` | The two reference functions grow as C w^(9/4), and the scaled residual vanishes simply at d with derivative M\_*(d). |
| `ScreenBranch`, `screen_branch_exists`, `ScreenBranch.w_terminal`, `ScreenBranch.start_bound`, `ScreenBranch.ref_bounds` | T ≥ 86 branches exist beyond every length. Their endpoint lies in (4.7,5), the initial mass tends to one and the normalized modes have uniform bounds. |
| `ScreenBranch.det_deriv`, `ScreenBranch.relative_deriv`, `ScreenBranch.det_le`, `ScreenBranch.relative_change`, `ScreenBranch.relative_limit` | The exponential weight converts the small nonlinear deficit to a cubic mass term. Relative to the scaled critical mass the solution tends uniformly to 1/C. |
| `ScreenBranch.mass_shape`, `ScreenBranch.drift_limit`, `ScreenBranch.forcing_limit`, `ninth_average`, `ScreenBranch.det_limit` | At a fixed interior fraction u of T the mass tends to (1−u)^(9/4). Only C(1−u)⁹ survives in the derivative of the determinant, giving C/10 after averaging. |
| `ScreenBranch.det_boundary`, `ScreenBranch.mass_cutoff_limit`, `ScreenBranch.leading`, `ScreenBranch.uniform_leading`, `ScreenBranch.below_limit` | Uniformly over the stated profiles, exp(T)(d−W(exp T))/T^(11/2) tends to K > 0. The endpoint lies strictly below d for all sufficiently large T. |
| `ScreenBranch.scaled_excess`, `ScreenBranch.half_exponent`, `ScreenBranch.pure_ratio_zero`, `ScreenBranch.corrected_ratio` | log ρ / log η tends to 1/2. Yet ρ²/η tends to zero and ρ²(−log η)^(11/2)/η tends to d/K. |
| `linear_kondo`, `linear_ir`, `linear_mass_pos`, `linear_test`, `linear_above` | For 4.5 ≤ l < r, zero of the explicit finite source is equivalent to a positive solution of the linear equation with both boundaries. At l = d the source is strictly positive. |
| `primitive_limit`, `linear_source_order`, `linear_root`, `linear_fixed_length`, `linear_endpoint` | For large r the finite linear ultraviolet endpoint l ≥ 4.5 is unique and tends to d. A root also exists for every sufficiently long prescribed interval T = r−l. |
| `linear_leading`, `ScreenBranch.compare_linear` | At equal T the linear displacement d−l is asymptotic to 10 K exp(−T) T^(9/2). The ratio (d−W(exp T))/(T(d−l)) tends to 1/10. |
| `ScreenBranch.AtOffset`, `ScreenBranch.atOffset_log`, `ScreenBranch.atOffset_vp`, `ScreenBranch.offset_examples` | For s ≥ 107 each smooth law admits a branch satisfying the offset estimate with its own σ and violating the other estimate. |
| `ScreenBranch.input_long`, `ScreenBranch.input_limit`, `ScreenBranch.input_leading` | With offset σ and inverse input s → ∞, T−(s+σ−d) is asymptotic to K exp(d−σ−s) s^(11/2). |
| `ScreenBranch.mass_prefactor`, `ScreenBranch.mass_correction` | The leading reference mass fraction exp((d−σ−s)/2) eventually overestimates the true fraction in the model. The leading relative deficit is K exp(d−σ−s) s^(11/2)/2. |
| `ScreenBranch.shift_correction`, `ScreenBranch.shift_below` | At the same s, 5/3 minus the difference between massive and regulated log hierarchies is asymptotic to K (exp d − exp(d−5/3)) exp(−s) s^(11/2), hence eventually positive. |

## The regulated equation in the bare coupling

Use the [one-species differential problem](paper/screening.pdf#page=16)
of [Roberts and Williams](https://arxiv.org/pdf/hep-ph/9403224#page=47),
Eqs. (4.14)–(4.16) with regulator B(0) = 1 in the band s ≥ 107, T ≥ 0, s−T ≥ 2. The coupling in Eq. (4.14) is α = 3π/(s−T).
Write Δ = α − 3π/d and A = 3π K / d².

| Name | Result |
| --- | --- |
| `RWGap`, `rwCoeff`, `rw_coeff_rescale`, `rw_log_deriv`, `rw_weight_pos`, `rw_weight_deriv`, `rw_polarization` | For W = (s−T)ω, D = 9(W−H)/(4W²). The printed coefficient of B′ equals 2−xD′/D. |
| `rw_inverse`, `rw_boundary`, `rw_flux_deriv`, `rw_slope_deriv` | J = −x²B′/D converts the differential equation to the derivative of the integrated mass. Both derivatives and the ultraviolet zero transform exactly. |
| `RWGap.upper_one`, `RWGap.toRunning`, `RunningGap.toRW`, `rw_iff` | The positive regular differential solutions and the integral solutions with B(0) = 1 have exactly the same mass profiles. B(1) ≤ 1 follows. |
| `rw_exists`, `rw_unbounded`, `RWGap.window`, `rw_excluded` | Solutions exist for each s ≥ 107 and for arbitrarily long intervals. Their bare inverse parameter s−T is confined to a narrow interval and cannot be 5 or larger. |
| `ScreenBranch.offset_leading`, `rw_amplitude_pos`, `rw_scaled` | The small tail correction from changing the coupling convention disappears at leading order. The limit of exp(T) Δ/T^(11/2) is A > 0. |
| `screen_ratio_limits`, `rw_mass_law` | On these branches Δ tends to zero from above. With ρ = B(0)/Λ, log ρ / log Δ tends to 1/2, ρ²/Δ tends to zero and ρ²(−log Δ)^(11/2)/Δ tends to 1/A. |

## Compact geometry, charged modes and lepton levels

See [the compact geometry note](paper/geometry.pdf). The results
are in `Zitter.MassScale`. Units are ℏ = c = 1. The gravitational
normalization, spin geometry, heat and spectral inputs and weak
decay model are spelled out in the README. They are separate from
the free Dirac equation.

| Name | Result |
| --- | --- |
| `ProductDirac`, `extra_clifford`, `circle_dispersion`, `circleMode`, `circleMode_dy`, `circleMode_partial` | The fifth generator anticommutes with the four in real spacetime algebra. One phase resolves M² + k² = m² at m > 0 and gives the required derivatives. |
| `circleMode_iff`, `circleMode_current`, `circleMode_nonzero`, `circleMode_test` | Exact charged reduction, current and spin axis preserved, rest energy succeeds and twice that energy fails. |
| `circle_twist` | For any nonzero amplitude and prescribed twist, the boundary is equivalent to kR = φ + j with integer j. |
| `circle_charge_scale`, `circle_ruler`, `equal_charge_equal_mass`, `flat_charge_scale`, `geometric_fraction` | Canonical normalization gives α ≤ 4Gm² and αr₀² ≤ G. Fixed circle charge fixes mass for common bulk mass. The geometric charge fraction in any flat dimension has square below 10⁻⁴² for the electron. |
| `kosmann_pairing`, `orbital_budget`, `clifford_budget`, `spin_charge_integral` | Algebra of the spinorial Lie derivative and Green identity, orthogonal projections and the integrated charge estimate with a regularized norm. |
| `test_errors`, `amplitude_mean`, `spin_regulator`, `spin_gap`, `geometric_gap`, `gap_minimum` | With RMS amplitude one, mean b and invariant scalar gap λ, d² ≥ R̄/8 + αb²/(4G) + 3λ(1−b²)/8. No division by a vanishing amplitude. |
| `spin_flat_control`, `spin_orbit`, `electron_orbit` | Unit data pass the scalar tests exactly for q² ≤ 1. The unweighted spin pairing requires maximum Killing length over 10²¹ times RMS for the electron at R̄ ≥ 0. |
| `electron_overlap`, `amplitude_concentration`, `electron_concentration` | At R̄ ≥ 0, b² < 10⁻⁴² implies a set of normalized volume below 10⁻⁴¹ carrying over 90% of probability. |
| `eigenspinor_gradient`, `neutral_gap`, `electron_neutral` | The refined gradient inequality gives λ(1−10⁻⁴²) ≤ ((n−1)/n)²m² in dimension n for the electron. |
| `heat_overlap`, `spin_diameter`, `six_diameter` | Integrate heat domination and Harnack comparison to obtain 1 ≤ b² exp(n) (1+(mD/n)²)^(n/2) for transverse diameter D. In six dimensions mD > 22 million. |
| `tent_mass`, `neutral_tower`, `six_tower` | Distance tent layer integral and min–max combination give D²λⱼ ≤ 2(n+1)(n+2)j². In six dimensions at least two million positive invariant modes are below the electron mass. |
| `family_reflection`, `reflection_sharp` | Third level at most mμ + 2mₑ with an attaining shifted lattice. |
| `family_crowding`, `family_steps`, `line_crowding` | The first two vectors generate 33 below the tau. If all three lie on an integer line, at least 4 and 67 steps separate the heavier two from the electron and 133 vectors lie below the tau. |
| `tauPhase`, `tauPhase_endpoints`, `tau_phase_integral`, `tau_phase_nonneg`, `tau_phase_anti`, `tau_phase_threshold`, `tau_phase_bounds` | The dimensionless phase factor falls from one to zero. For x in (0,1] it lies between 2(1−x)⁵/5 and 2(1−x)⁵/(5x). |
| `tau_ratio_reflection`, `tau_ratio_logarithmic`, `tau_ratio_koide` | Frozen tree-level bounds on the muon-to-electron branching ratio, using only the muon-to-electron mass ratio and the selected rule. |
