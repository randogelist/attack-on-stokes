import MontgomeryTheoremPackage.Spine.WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON.ActualZetaPackets_uncompiled
import MontgomeryTheoremPackage.Spine.WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON.BesselBounds_uncompiled

set_option autoImplicit false
noncomputable section

open MeasureTheory Set

namespace MontgomeryTheoremPackage
namespace Spine
namespace WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON

/--
For every finite Gibbs request, its block pressure is exactly attained as
tilt times the packet signal at some interior point of the block.
-/
theorem GibbsRequest.exists_signal_realizing_blockPressure
    (q : GibbsRequest) :
    ∃ t ∈ uIoo q.left q.right,
      q.blockPressure = q.tilt * q.packet.signal t := by
  have hne : q.left ≠ q.right := ne_of_lt q.left_lt_right
  have hcont :
      Continuous (fun t : ℝ =>
        Real.exp (q.tilt * q.packet.signal t)) := by
    fun_prop [FinitePhasePacket.continuous_signal]
  obtain ⟨t, ht, havg⟩ :=
    exists_eq_interval_average
      (f := fun t : ℝ =>
        Real.exp (q.tilt * q.packet.signal t))
      hne hcont.continuousOn
  refine ⟨t, ht, ?_⟩
  unfold GibbsRequest.blockPressure GibbsRequest.blockMoment
  rw [← havg, Real.log_exp]

/-- Any lower bound on block pressure produces a pointwise signal lower bound. -/
theorem GibbsRequest.exists_signal_ge_of_le_blockPressure
    (q : GibbsRequest) {L : ℝ}
    (hL : L ≤ q.blockPressure) :
    ∃ t ∈ uIoo q.left q.right,
      L ≤ q.tilt * q.packet.signal t := by
  obtain ⟨t, ht, hp⟩ := q.exists_signal_realizing_blockPressure
  exact ⟨t, ht, hp ▸ hL⟩

/-- Exact positive-face signal/defect identity for the canonical zeta packet. -/
theorem positiveFace_signal_eq_mass_sub_defect
    (H : ℕ) (t : ℝ) :
    (positiveFacePacket H).signal t =
      (positiveFaceWeightedPacket H).mass -
        (positiveFaceWeightedPacket H).positiveDefect t := by
  exact
    WeightedPhasePacket.signal_toPositiveSinePacket
      (positiveFaceWeightedPacket H) t

/--
A block-pressure lower bound at the natural tilted amplitude level gives an
actual positive-face point with the prescribed defect bound.
-/
theorem positiveFace_exists_defect_le
    (slack H : ℕ) {δ : ℝ}
    (hpressure :
      faceTilt H *
          ((positiveFaceWeightedPacket H).mass - δ) ≤
        (positiveFaceRequest slack H).blockPressure) :
    ∃ t ∈ uIoo (positiveFaceRequest slack H).left
        (positiveFaceRequest slack H).right,
      (positiveFaceWeightedPacket H).positiveDefect t ≤ δ := by
  obtain ⟨t, ht, hsignal⟩ :=
    (positiveFaceRequest slack H).exists_signal_ge_of_le_blockPressure hpressure
  refine ⟨t, ht, ?_⟩
  rw [positiveFace_signal_eq_mass_sub_defect] at hsignal
  have htilt : 0 < faceTilt H := by
    dsimp [faceTilt, faceHeight]
    positivity
  exact (mul_le_mul_left htilt).mp (by
    simpa [mul_sub] using hsignal)

/--
The canonical cubic bridge turns the same retained positive-face witness into
a negative-face witness at triple time.
-/
theorem positiveFace_negativeDefect_triple_le
    (H : ℕ) (t : ℝ) :
    (positiveFaceWeightedPacket H).negativeDefect (3 * t) ≤
      9 * (positiveFaceWeightedPacket H).positiveDefect t :=
  WeightedPhasePacket.negativeDefect_triple_le
    (positiveFaceWeightedPacket H) t

end WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON
end Spine
end MontgomeryTheoremPackage
