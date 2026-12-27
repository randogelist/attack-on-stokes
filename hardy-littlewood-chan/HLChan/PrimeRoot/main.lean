import HLChan.PrimeRoot.Spine.Minors
import HLChan.PrimeRoot.Spine.Mask
import HLChan.PrimeRoot.Spine.Count
import HLChan.PrimeRoot.Spine.Sparse
import HLChan.PrimeRoot.Spine.Assemble

/-!
Prime-root reformulations of (203). The WX01 chain is independent of
LossEstimate, which is used only for the ordinary fixed-pattern comparison.
The sparse criterion is defined in Spine.Sparse. The ordinary ratio
and the full weighted conclusion below list their inputs separately.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section

open Filter MasterPackage.ChallengerDefinitions
open MasterPackage.HardyLittlewood.Composite194
open MasterPackage.HardyLittlewood.ChanEndpoints
open scoped Classical BigOperators

namespace MasterPackage.HardyLittlewood.PrimeRoot

theorem ROOT_BALANCE_IFF_WX01 : ROOT_BALANCE ↔ WX01 :=
  ROOT_BALANCE_IFF_203.trans COMPOSITE_CROSSING_IFF_WX01

theorem ROOT_MIXED_IFF_203 : ROOT_MIXED ↔ COMPOSITE_CROSSING :=
  ROOT_MIXED_IFF_BALANCE.trans ROOT_BALANCE_IFF_203

theorem ROOT_MIXED_IFF_WX01 : ROOT_MIXED ↔ WX01 :=
  ROOT_MIXED_IFF_BALANCE.trans ROOT_BALANCE_IFF_WX01

theorem MASKED_ROUGH_IFF_203 : MASKED_ROUGH ↔ COMPOSITE_CROSSING :=
  MASKED_ROUGH_IFF_BALANCE.trans ROOT_BALANCE_IFF_203

theorem ROOT_MINORS_IFF_WX01 : ROOT_MINORS ↔ WX01 :=
  ROOT_MINORS_IFF_BALANCE.trans ROOT_BALANCE_IFF_WX01

theorem ROOT_MIXED_IFF_CHAN : ROOT_MIXED ↔ CX_CHAN_MS :=
  ROOT_MIXED_IFF_203.trans COMPOSITE_CROSSING_IFF_CHAN

theorem HARDY_LITTLEWOOD_OF_ROOT_BALANCE (h : ROOT_BALANCE) :
    ShiftPattern.HardyLittlewoodFixedShiftConjecture ∧ PrimeTupleAsymptotic :=
  HARDY_LITTLEWOOD_OF_COMPOSITE_CROSSING (ROOT_BALANCE_IFF_203.mp h)

theorem HARDY_LITTLEWOOD_OF_ROOT_MIXED (h : ROOT_MIXED) :
    ShiftPattern.HardyLittlewoodFixedShiftConjecture ∧ PrimeTupleAsymptotic :=
  HARDY_LITTLEWOOD_OF_ROOT_BALANCE (ROOT_MIXED_IFF_BALANCE.mp h)

/-- Here the extra premise is the quantitative sieve estimate (228). -/
theorem ORDINARY_IFF_PRIME_ROOTS (hsieve : LossEstimate) :
    PrimeTupleAsymptotic ↔ RootTupleAsymptotic :=
  ordinary_iff_root (lossVanishes_of_estimate hsieve)

theorem ROOT_TUPLES_OF_MIXED (hsieve : LossEstimate) (h : ROOT_MIXED) :
    RootTupleAsymptotic :=
  (ORDINARY_IFF_PRIME_ROOTS hsieve).mp (HARDY_LITTLEWOOD_OF_ROOT_MIXED h).2

/-- No qualitative normalization is used in this direction. -/
theorem SPARSE_ROOT_OF_PLAIN
    (hr : ∀ k : ℕ, 2 ≤ k → ReferenceBounds k) (h : PLAIN_SQUARES) : SPARSE_ROOT :=
  fun k hk => plain_implies_sparse hk (hr k hk) (h k hk)

/-- The sparse power test and the ordinary second moment on square lengths. -/
theorem SPARSE_ROOT_IFF_PLAIN
    (hr : ∀ k : ℕ, 2 ≤ k → ReferenceBounds k)
    (ha : ∀ k : ℕ, 2 ≤ k → AggregateLimit k) :
    SPARSE_ROOT ↔ PLAIN_SQUARES :=
  ⟨fun h k hk => (sparse_iff_plain hk (hr k hk) (ha k hk)).mp (h k hk),
    SPARSE_ROOT_OF_PLAIN hr⟩

/-- All lengths, for fixed admissible positive shifts of cardinality at least two.
This route does not use a transfer to the weighted Chan estimate. -/
theorem FIXED_RATIOS_OF_SPARSE_ROOT
    (hr : ∀ k : ℕ, 2 ≤ k → ReferenceBounds k)
    (ha : ∀ k : ℕ, 2 ≤ k → AggregateLimit k) (h : SPARSE_ROOT) :
    ∀ k : ℕ, 2 ≤ k → FixedRatioAll k :=
  fun k hk => all_lengths_of_sparse hk (precision_of_bounds (hr k hk)) (ha k hk) (h k hk)

/-- The remaining passage between ordinary counts and Chan's weighted sums
is a separate input from §64.1, including the conventions at the two ends. -/
theorem SPARSE_ROOT_IFF_WX01_OF_TRANSFER
    (hr : ∀ k : ℕ, 2 ≤ k → ReferenceBounds k)
    (ha : ∀ k : ℕ, 2 ≤ k → AggregateLimit k)
    (htransfer : ∀ k : ℕ, 2 ≤ k → (PlainAt k ↔ ChanAt k)) :
    SPARSE_ROOT ↔ WX01 := by
  refine (SPARSE_ROOT_IFF_PLAIN hr ha).trans (Iff.trans ?_ COMPOSITE_CROSSING_IFF_WX01)
  exact ⟨fun h k hk => (composite_iff_chan_order hk).mpr ((htransfer k hk).mp (h k hk)),
    fun h k hk => (htransfer k hk).mpr ((composite_iff_chan_order hk).mp (h k hk))⟩

theorem HARDY_LITTLEWOOD_OF_SPARSE_ROOT_OF_TRANSFER
    (hr : ∀ k : ℕ, 2 ≤ k → ReferenceBounds k)
    (ha : ∀ k : ℕ, 2 ≤ k → AggregateLimit k)
    (htransfer : ∀ k : ℕ, 2 ≤ k → (PlainAt k ↔ ChanAt k))
    (h : SPARSE_ROOT) :
    ShiftPattern.HardyLittlewoodFixedShiftConjecture ∧ PrimeTupleAsymptotic :=
  HARDY_LITTLEWOOD_OF_WX01 ((SPARSE_ROOT_IFF_WX01_OF_TRANSFER hr ha htransfer).mp h)

#print axioms step_eq_iff
#print axioms selected_iff
#print axioms selected_unique
#print axioms root_iff_bounded
#print axioms touched_card
#print axioms dropped_uniform
#print axioms clean_uniform
#print axioms clean_identity
#print axioms deletion_iff_chan_order
#print axioms masked_energy
#print axioms polarization
#print axioms lagrange
#print axioms pairSquares_eq
#print axioms pairRatio_eq
#print axioms ROOT_MINORS_IFF_WX01
#print axioms twin_energy
#print axioms twin_minor_zero
#print axioms MASKED_ROUGH_IFF_203
#print axioms ROOT_BALANCE_IFF_203
#print axioms ROOT_BALANCE_IFF_WX01
#print axioms ROOT_MIXED_IFF_203
#print axioms ROOT_MIXED_IFF_WX01
#print axioms ROOT_MIXED_IFF_CHAN
#print axioms HARDY_LITTLEWOOD_OF_ROOT_MIXED
#print axioms primeTupleCount_split
#print axioms ORDINARY_IFF_PRIME_ROOTS
#print axioms ROOT_TUPLES_OF_MIXED
#print axioms along_of_shared_seed
#print axioms along_gap_card_pos
#print axioms along_start_card
#print axioms no_shared_seed
#print axioms logRatio_bounds
#print axioms inverseTick_bounds
#print axioms directed_comparison
#print axioms level_traffic
#print axioms doubling_comparison
#print axioms upperPairs_eq
#print axioms four_score_sum
#print axioms sparse_cast
#print axioms sparse_controls_pairs
#print axioms sparse_le_deviations
#print axioms sparse_variance
#print axioms four_block_center_bound
#print axioms four_block_center_recovery
#print axioms chain_loss_real
#print axioms densitySum_lower
#print axioms density_quadrature
#print axioms tickIntegral_error
#print axioms referenceCount_error
#print axioms score_error
#print axioms primeTupleCount_four
#print axioms expectedHits_four
#print axioms score_shift_error
#print axioms rowRank_image
#print axioms orderedRow_sum
#print axioms roster_pad_bounds
#print axioms family_cover
#print axioms emit_inj
#print axioms family_extend
#print axioms family_size
#print axioms glue_widths
#print axioms sparse_power_iff
#print axioms sparse_iff_edge
#print axioms SPARSE_ROOT_IFF_ROSTER
#print axioms copy_error_uniform
#print axioms spread_of_roster
#print axioms ideal_extend_mass
#print axioms widen_fixed
#print axioms idealScore_four
#print axioms normalized_step
#print axioms centerLimit_of_mean
#print axioms centerLimit_of_aggregate
#print axioms precision_of_bounds
#print axioms range_of_bounds
#print axioms precision_positive
#print axioms centers_step
#print axioms center_rate
#print axioms fixed_of_spread
#print axioms fixed_iff_plain
#print axioms fixedRatioAll_of_fixed
#print axioms sparse_iff_fixed
#print axioms sparse_iff_plain
#print axioms SPARSE_ROOT_OF_PLAIN
#print axioms SPARSE_ROOT_IFF_PLAIN
#print axioms FIXED_RATIOS_OF_SPARSE_ROOT
#print axioms SPARSE_ROOT_IFF_WX01_OF_TRANSFER
#print axioms HARDY_LITTLEWOOD_OF_SPARSE_ROOT_OF_TRANSFER

end MasterPackage.HardyLittlewood.PrimeRoot
