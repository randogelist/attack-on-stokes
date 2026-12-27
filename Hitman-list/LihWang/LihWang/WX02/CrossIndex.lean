import LihWang.WX02.ReplayRoot
import LihWang.WX02.Spine.Seven
import LihWang.WX02.Spine.Marginal

/-! Hitman 02, WX02 PreLean. This target imports every proposed module.
The checks below are requests to elaborate names and types when built.
No proof of Coverage is introduced here. -/

namespace LihWang.WX02

-- Native inputs
#check LihWang.line_eq_sum
#check LihWang.coeff_vanish
#check LihWang.cycle_quadratic
#check LihWang.cycle_cubic
#check LihWang.lih_wang_sparse

-- Three active rows or columns, and the five-sign certificate for six
#check quadratic_of_two
#check cubic_at_cutoff
#check cubic_half
#check three_active
#check lih_wang_three
#check sixBernstein_identity
#check six_matrix_gap
#check SixSigns
#check six_margin
#check chord_of_six

-- BX02ap, BX02aq
#check fourth_le_variance
#check DiffuseEstimates
#check diffuse_matrix
#check hasDerivAt_line
#check hasDerivAt_radial
#check DriftSign
#check halfChord_of_midpoint

-- BX02as
#check stage_gain_of_tangents
#check survival_of_factorial_moment
#check survival_center
#check pathBound_le
#check survival_row_bound
#check energy_floor_of_mass
#check local_gain_of_paths
#check level_top
#check telescope
#check Stages.lower

-- BX02at
#check line_masses
#check gap_identity_raw
#check prefix_weighted
#check prefix_to_chord
#check total_of_log_gate
#check seven_prefix
#check seven_sum
#check seven_of_data

-- WX02 remains conditional
#check VarianceTarget
#check variance_to_gate
#check diffuse_matrix_of_variance
#check Alternatives
#check chord_of_stages
#check Coverage
#check LihWang.WX02.main

-- §47. Direct cycle estimates
#check LihWang.cycle_weighted
#check Cutoff.product_bound
#check Cutoff.twelve_margin
#check twelve_active
#check lih_wang_twelve
#check FiniteTail
#check finiteTail_signs
#check certificate_of_short
#check lih_wang_short

-- §§33, 36, 37, 42. Matrix certificates
#check SmallSigns
#check small_control
#check small_margin
#check chord_of_small
#check SixReplay.all_rows
#check SixReplay.coordinate
#check SixReplay.Moments.interpolate
#check SixReplay.Expansion.nonneg
#check SixReplay.signs_replay
#check SixReplay.six_rows_replay
#check six_active_of_inputs

-- §48. Passage to the boundary and extraction
#check blend_uniform_iff
#check variance_blend
#check halfChord_of_positive
#check endpoint_pos
#check survivalPhi_tangent
#check stage_gain_of_phi
#check odds_kl_nonneg
#check stage_gain_of_odds
#check level_top_nonneg
#check Stages.of_mass
#check uniform_step
#check rawStage_one
#check stepGain_one
#check Extraction.step_eq
#check Extraction.bound
#check Extraction.stages
#check Extraction.lower
#check chord_of_extraction

-- Remaining inputs
#check PositiveCoverage
#check positive_of_coverage
#check main_positive
#check SmallInputs
#check ReplayInputs
#check ComparisonInputs
#check positive_of_split
#check main_split

-- §49. Ordered coefficients and collisions of column labels
#check LihWang.coeff_ordered
#check exists_frame
#check Frame.col_sum
#check Frame.quadratic
#check Frame.cubic
#check SixReplay.finite_coeff
#check SixReplay.Blocks.diagonal
#check SixReplay.Blocks.peel
#check SixReplay.Blocks.step
#check SixReplay.Blocks.single
#check SixReplay.Blocks.distinct4
#check SixReplay.Blocks.distinct5
#check SixReplay.Blocks.distinct6
#check SixReplay.Blocks.iid
#check SixReplay.lift_two
#check SixReplay.lift_three
#check SixReplay.Blocks.lift_4
#check SixReplay.Blocks.lift_5
#check SixReplay.Blocks.lift_6
#check SixReplay.empirical_cycle

-- §50. The remaining matrix-free table calculation
#check SixReplay.word_perm
#check SixReplay.word_relabel
#check SixReplay.word_singleton_row
#check SixReplay.word_column_finite
#check SixReplay.word_column_moment
#check SixReplay.generator_form
#check SixReplay.Relations
#check SixReplay.relations_word
#check SixReplay.LinearRow.realize
#check SixReplay.TableIdentities
#check SixReplay.TableIdentities.finite_expansion
#check SixReplay.TableIdentities.moment_expansion
#check SixReplay.TableIdentities.signs
#check replay_of_tables
#check six_margin_of_tables
#check main_tables

-- §51. Simultaneous tilt construction and actual stage polynomials
#check existsUnique_meanOne
#check StagePolynomials.exists_tilt
#check BernoulliFactors.unitMass
#check BernoulliFactors.linear
#check StagePolynomials.exists_extraction
#check stageCoeff_pos
#check stageCoeff_value
#check stageCoeff_linear
#check matrixStagePolynomials
#check RealStageSplit
#check RealStageSplit.factors
#check extraction_of_real_split
#check stageCoeff_eval
#check split_top
#check extraction_of_interior_split
#check chord_of_interior_split

-- §52. Gains for separate column events
#check column_one_bound
#check column_log_gain

end LihWang.WX02
