import Takagi
import Lean.Util.CollectAxioms

/-! Inspect the transitive axiom dependencies of each public theorem in the
Takagi namespace. Also print the main statements' dependencies by name. -/
open Lean in
run_cmd do
  let allowed : List Name := [`propext, `Classical.choice, `Quot.sound]
  let mut count := 0
  for (name, info) in (← getEnv).constants.toList do
    if !name.isInternal && (`Takagi).isPrefixOf name then
      if info.isAxiom then
        throwError "Unexpected project axiom: {name}"
      if info.isTheorem then
        let deps ← collectAxioms name
        for dep in deps do
          unless allowed.contains dep do
            throwError "{name} uses the unapproved axiom {dep}"
        count := count + 1
  if count == 0 then throwError "No Takagi theorems were found"
  logInfo m!"Passed the axiom audit for {count} public Takagi theorems."

#print axioms Takagi.graph_dim_eq_one
#print axioms Takagi.graphMeasure_exact_one
#print axioms Takagi.graph_dim_supercritical_upper
#print axioms Takagi.square_return_mass
#print axioms Takagi.tent_fourier
#print axioms Takagi.phase_first_harmonic_lower
#print axioms Takagi.cancelling_graph_dim
#print axioms Takagi.telescope_three_halves
#print axioms Takagi.profile_graph_dim_eq_height
#print axioms Takagi.golden_first_harmonic_norm
#print axioms Takagi.golden_ratio_upper
#print axioms Takagi.exp_four_upper
#print axioms Takagi.coboundary_height_zero
#print axioms Takagi.ae_upper_local_dimension_graphMeasure
#print axioms Takagi.graphMeasure_exact_iff_lower

#print axioms Takagi.orbitTest_eq_first_harmonic
#print axioms Takagi.orbitTest_half_lower
#print axioms Takagi.tent_no_cancelling_phase
#print axioms Takagi.tent_half_increment_gt
#print axioms Takagi.tent_series_oscillation
#print axioms Takagi.Lacunary.average_tendsto_zero_ae
#print axioms Takagi.prescribed_phase_window_invariance
#print axioms Takagi.supercritical_conclusions_iff_lower
#print axioms Takagi.jump_primitive_telescope
#print axioms Takagi.tent_graphMeasure_power_gain
#print axioms Takagi.tent_graph_dim_strict_lower
#print axioms Takagi.golden_ratio_dimension_bounds
#print axioms Takagi.exp_four_dimension_bounds
#print axioms Takagi.finite_exception_realization
#print axioms Takagi.stationary_good_scale_mass
#print axioms Takagi.empirical_finite_good_scales
#print axioms Takagi.tent_square_leaf_length
#print axioms Takagi.remote_or_contracting_conjugate
#print axioms Takagi.transcendental_orbitGroup_eq_top
#print axioms Takagi.contracting_phase_of_remote_frequency
#print axioms Takagi.golden_conjugate_phases
#print axioms Takagi.unmatched_real_kink
#print axioms Takagi.realSlopeSeries_no_continuous_representative
#print axioms Takagi.realSlopeSeries_triangle
#print axioms Takagi.golden_slope_triangle
#print axioms Takagi.realSlopeSeries_uniform_triangle
#print axioms Takagi.realSlopeSeries_line_escape
#print axioms Takagi.equalScale_direction_euclidean
#print axioms Takagi.real_kink_free_placement
#print axioms Takagi.real_direction_children
#print axioms Takagi.real_past_direction_measure
#print axioms Takagi.ternaryLaw_map_support
#print axioms Takagi.PlanarMassEscape.strip_decay
#print axioms Takagi.unmatched_complex_kink
#print axioms Takagi.complexSlopeSeries_no_continuous_representative
#print axioms Takagi.complexSlopeSeries_tetrahedron
#print axioms Takagi.complex_equalScale_direction_euclidean
#print axioms Takagi.complex_direction_children
#print axioms Takagi.physical_window_stationarity
#print axioms Takagi.zero_phase_window_tendsto_haar
#print axioms Takagi.transcendental_window_tendsto_haar
#print axioms Takagi.haar_stationary_window_transfer
#print axioms Takagi.compact_probability_laws
#print axioms Takagi.stationary_laws_on_nonempty
#print axioms Takagi.stationary_family_window_transfer
#print axioms Takagi.physicalHaar_ergodic
#print axioms Takagi.stationary_components_on
#print axioms Takagi.tent_physical_square_mass
#print axioms Takagi.tent_window_square_decay
#print axioms Takagi.tent_stationary_square_exhaustion
#print axioms Takagi.prescribed_phase_lower_local_dimension
#print axioms Takagi.sharp_graph_of_stationary_height
#print axioms Takagi.zero_phase_sharp_of_haar_height
#print axioms Takagi.golden_sharp_of_haar_height
#print axioms Takagi.exp_four_sharp_of_haar_height

#print axioms Takagi.periodic_profile_dimension_one
#print axioms Takagi.prescribed_phase_graph_dimension
#print axioms Takagi.torusHeight_strip_power
#print axioms Takagi.uniform_positive_height_dimension
#print axioms Takagi.ergodic_timeMean
#print axioms Takagi.ergodic_diagonal_mean
#print axioms Takagi.branchBallInfo_dominated
#print axioms Takagi.stationary_similarity_dimension
#print axioms Takagi.conditional_dimension_of_sample_rate
#print axioms Takagi.torusHeight_branch
#print axioms Takagi.affine_interval_branch
#print axioms Takagi.scalar_rate_bounds
#print axioms Takagi.interval_branch_entropy
#print axioms Takagi.stationary_takagi_height_entropy
#print axioms Takagi.conditional_interval_limit
#print axioms Takagi.takagi_graph_posterior_zero
#print axioms Takagi.conditional_height_dimension_lower
#print axioms Takagi.exp_nat_transcendental
#print axioms Takagi.exp_four_physical_group
#print axioms Takagi.exp_four_height_directions
#print axioms Takagi.exp_four_resampling_preserves_full_sets
#print axioms Takagi.exp_four_all_phases_of_haar_height
#print axioms Takagi.intervalShift_ergodic
#print axioms Takagi.phase_input_future_cuts
#print axioms Takagi.finite_past_disintegration
#print axioms Takagi.pastInterval_noncollapse
#print axioms Takagi.fullPast_conditional_length
#print axioms Takagi.parentObservation_joint
#print axioms Takagi.labelledObservation_joint
#print axioms Takagi.labelledKernel_cell
#print axioms Takagi.trajectoryCoding
#print axioms Takagi.ergodic_phase_height_entropy
#print axioms Takagi.conditional_height_to_window
#print axioms Takagi.ergodic_phase_exact_height
#print axioms Takagi.physicalHaar_exact_height

#print axioms Takagi.transcendental_graph_dimension_lower
#print axioms Takagi.exp_four_graph_dimension_bounds
#print axioms Takagi.ergodic_phase_exact_graphs
#print axioms Takagi.marked_kernel_subsequence
#print axioms Takagi.conditional_window_adaptation
#print axioms Takagi.translated_dyadic_window_adaptation
#print axioms Takagi.AdaptedPairLaw.disintegrate
#print axioms Takagi.random_grid_conditional_limit
#print axioms Takagi.conditional_law_refine_cell
#print axioms Takagi.dyadic_window_magnification

#print axioms Takagi.conditional_dyadic_cp
#print axioms Takagi.normalized_prefix_cell_law
#print axioms Takagi.cp_mean_dyadic_entropy
#print axioms Takagi.ergodic_cp_exact_dimension
#print axioms Takagi.translated_grid_entropy_error
#print axioms Takagi.ergodic_phase_terminal_entropy
#print axioms Takagi.takagi_vertical_window_entropy
#print axioms Takagi.terminal_input_entropy_rate
#print axioms Takagi.terminal_graph_entropy_bounds
#print axioms Takagi.prefix_graph_condDistrib
#print axioms Takagi.takagi_prefix_window_entropy_lower
#print axioms Takagi.takagi_long_planar_window
#print axioms Takagi.prefix_window_information_telescope
#print axioms Takagi.prefix_window_entropy_telescope
#print axioms Takagi.dyadic_one_entropy_continuousAt
#print axioms Takagi.conditional_dyadic_cp_entropy
#print axioms Takagi.sampled_window_endpoint_entropy
#print axioms Takagi.conditional_cp_endpoint_entropy
#print axioms Takagi.wholePast_le_next
#print axioms Takagi.independent_record_joint
#print axioms Takagi.finite_conditional_information
#print axioms Takagi.random_grid_prefix_condDistrib
#print axioms Takagi.random_grid_prefix_information
#print axioms Takagi.takagi_long_planar_window_uniform
#print axioms Takagi.takagi_planar_cp_entropy_ge_one_bit
#print axioms Takagi.height_refined_descendant_deficit
#print axioms Takagi.planar_block_deficit
#print axioms Takagi.takagi_planar_cp_lower
#print axioms Takagi.ae_component_dimension_ge
#print axioms Takagi.conditional_output_cell_bound
#print axioms Takagi.planar_output_candidates
#print axioms Takagi.wu_direction_average
#print axioms Takagi.height_one_of_component_estimates
#print axioms Takagi.projected_cell_entropy_increment
#print axioms Takagi.projected_window_upper
#print axioms Takagi.wu_mixture_projection_limit
#print axioms Takagi.height_one_of_same_law_projection_bound
#print axioms Takagi.reference_output_cell_bound
#print axioms Takagi.smoothProjectionScore_sandwich
#print axioms Takagi.MarkedSampleLimit.projected_upper
#print axioms Takagi.marked_window_reference_projection
#print axioms Takagi.takagi_planar_cp_vertical_projection
#print axioms Takagi.MarkedSampleLimit.variable_test
#print axioms Takagi.MarkedSampleLimit.variable_projected_upper
#print axioms Takagi.translated_window_piece_recovery
#print axioms Takagi.clipped_information_piece_upper
#print axioms Takagi.translated_window_piece_projection
#print axioms Takagi.forget_window_label
#print axioms Takagi.state_projected_cell_increment
#print axioms Takagi.scalar_address_information_rate
#print axioms Takagi.recorded_direction_window_upper
#print axioms Takagi.marked_piece_projection_upper
#print axioms Takagi.marked_projection_average
#print axioms Takagi.height_one_of_scalar_pieces
#print axioms Takagi.takagi_height_one_from_resampling
#print axioms Takagi.exp_four_marked_slopes
#print axioms Takagi.exp_four_affine_at_actual_marks
#print axioms Takagi.exp_four_height_one_from_scalar_pieces
#print axioms Takagi.measurable_affine_piece_selection
#print axioms Takagi.localProjectionRate_of_absolutelyContinuous
#print axioms Takagi.scalar_piece_model_of_observation
#print axioms Takagi.ergodic_phase_paired_exact_height
#print axioms Takagi.exp_four_scalar_piece_models
#print axioms Takagi.exp_four_stationary_height_one
#print axioms Takagi.exp_four_all_phases_of_wu_and_decomposition
#print axioms Takagi.lift_ordinary_cp_decomposition
#print axioms Takagi.exp_four_height_of_wu_and_ordinary_decomposition
#print axioms Takagi.exp_four_graph_of_wu_and_ordinary_decomposition
#print axioms Takagi.ae_truncated_dimension_eq
#print axioms Takagi.ae_same_component_projected_rate
#print axioms Takagi.height_and_component_rates_of_scalar_pieces
#print axioms Takagi.physical_scalar_pieces_of_affine_perturbation
#print axioms Takagi.stationary_height_one_of_affine_perturbations
#print axioms Takagi.full_torus_stationary_height_one
#print axioms Takagi.transcendental_graph_of_wu_and_decomposition

#print axioms Takagi.golden_marked_projection_upper
#print axioms Takagi.golden_height_one_of_wu_and_decomposition
#print axioms Takagi.golden_five_fourths_of_wu_and_decomposition
#print axioms Takagi.golden_graph_dimension
#print axioms Takagi.golden_physical_phase_sharp

#print axioms Takagi.exists_ergodic_decomposition
#print axioms Takagi.birkhoffAverage_tendsto_condExp
#print axioms Takagi.ae_ergodic_condExpKernel
#print axioms Takagi.ae_restrict_slice
#print axioms Takagi.ae_adapted_ergodicKernel
#print axioms Takagi.planarCPErgodicDecomposition
#print axioms Takagi.markedPlanarCPDecomposition
#print axioms Takagi.transcendental_graph_of_wu
#print axioms Takagi.golden_prescribed_phase_sharp_of_wu
#print axioms Takagi.golden_five_fourths_every_phase_of_wu
#print axioms Takagi.exp_four_all_phases_of_wu

-- Without external projection theorems (slice gain and Fourier moments, App. B)
#print axioms Takagi.slice_projection_gain
#print axioms Takagi.height_one_of_slice_projection
#print axioms Takagi.transcendental_graph
#print axioms Takagi.exp_four_graph
#print axioms Takagi.height_one_of_supported_perturbations
#print axioms Takagi.realConj_graph
#print axioms Takagi.golden_graph
#print axioms Takagi.golden_five_fourths_graph
#print axioms Takagi.nonunit_graph
#print axioms Takagi.rational_graph
#print axioms Takagi.integer_graph
#print axioms Takagi.complexConj_ergodic_height_one
#print axioms Takagi.ergodic_height_one_of_unitSlow
#print axioms Takagi.theoremA_of_unitSlow

-- Theorem A without any hypothesis (unit slow case via the lifted CP limit)
#print axioms Takagi.lifted_cp_entropy_ge_one_bit
#print axioms Takagi.lifted_cp_column
#print axioms Takagi.height_one_of_contracting_conjugate
#print axioms Takagi.unitSlow_height_one
#print axioms Takagi.theoremA

-- Theorem B (polygonal profiles)
#print axioms Takagi.one_le_polyGraph_dim
#print axioms Takagi.polyGraph_dim_le
#print axioms Takagi.cancelling_iff_fourierCond
#print axioms Takagi.exceptional_pairs_effective
#print axioms Takagi.exceptional_pairs
#print axioms Takagi.periodic_cancelling
#print axioms Takagi.phase_spectrum_of_exceptional
#print axioms Takagi.fourierMoments_restricted
#print axioms Takagi.digitLaw_map_add
#print axioms Takagi.translation_mem_closure_unitSum
#print axioms Takagi.Prof.transcendental_ergodic_height_one
#print axioms Takagi.Prof.nonunit_ergodic_height_one
#print axioms Takagi.Prof.complexConj_ergodic_height_one
#print axioms Takagi.Prof.height_one_of_contracting_conjugate
#print axioms Takagi.Prof.ergodic_height_one_all
#print axioms Takagi.Polygonal.exists_PLProfile
#print axioms Takagi.polygonal_sharp
#print axioms Takagi.theoremB
