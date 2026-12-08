import MasterPackage.IndependentFixedHeightMaster_uncompiled

set_option autoImplicit false
noncomputable section

open scoped Topology

namespace MasterPackage.IndependentRawCoordinateStability

open IndependentNormalizedHerglotzEdges IndependentFixedHeightKernel
open IndependentNormalizedMasterClosure IndependentFixedHeightMaster
open MomentBKQRRib

/-!
SOURCE PREPARED / UNCOMPILED. No new axiom.
A finite prefix of exact interior sample errors controls the encoded
mass vector. This module gives the explicit local inverse conditioning
for recovery of each original real coordinate. The inverse worsens as
the target approaches the ends of the squash interval or the coordinate
weight becomes small; there is no claimed uniform raw inverse.
-/

theorem UNSQUASH_DIFFERENCE_BOUND {u v : ℝ}
    (hu : |u| < 1) (hv : |v| < 1) :
    |unsquash u - unsquash v| ≤
      |u-v| / ((1-|u|)*(1-|v|)) := by
  have du : 0 < 1-|u| := sub_pos.mpr hu
  have dv : 0 < 1-|v| := sub_pos.mpr hv
  have hnum :
      |(u-v)*(1-|v|) + v*(|u|-|v|)| ≤ |u-v| := by
    calc
      _ ≤ |(u-v)*(1-|v|)| + |v*(|u|-|v|)| := abs_add_le _ _
      _ = |u-v|*(1-|v|) + |v| * | |u| - |v| | := by
        rw [abs_mul, abs_mul, abs_of_pos dv]
      _ ≤ |u-v|*(1-|v|) + |v|*|u-v| :=
        add_le_add_left
          (mul_le_mul_of_nonneg_left (abs_abs_sub_abs_le_abs_sub u v)
            (abs_nonneg v)) _
      _ = |u-v| := by ring
  have hEq : unsquash u - unsquash v =
      ((u-v)*(1-|v|) + v*(|u|-|v|)) / ((1-|u|)*(1-|v|)) := by
    unfold unsquash
    field_simp [du.ne', dv.ne']
    <;> ring
  rw [hEq, abs_div, abs_of_pos (mul_pos du dv)]
  exact div_le_div_of_nonneg_right hnum (mul_pos du dv).le

def targetMargin (b : ℝ) : ℝ := 1 - |squash b|

theorem targetMargin_pos (b : ℝ) : 0 < targetMargin b :=
  sub_pos.mpr (squash_abs_lt_one b)

theorem targetMargin_eq (b : ℝ) :
    targetMargin b = 1/(1+|b|) := by
  unfold targetMargin squash
  have hd : 0 < 1+|b| := by positivity
  rw [abs_div, abs_of_pos hd]
  field_simp [hd.ne']
  <;> ring

/-- Local inverse Lipschitz bound in terms of the target separation from
the two saturation endpoints. No a priori bound on the source x. -/
theorem RAW_DIFFERENCE_OF_SQUASH_ERROR
    (x b η : ℝ)
    (hError : |squash x - squash b| ≤ η)
    (hSmall : η ≤ targetMargin b / 2) :
    |x-b| ≤ η / ((targetMargin b / 2) * targetMargin b) := by
  have hM := targetMargin_pos b
  have hx : targetMargin b / 2 ≤ 1 - |squash x| := by
    have hab := (abs_abs_sub_abs_le_abs_sub (squash x) (squash b)).trans hError
    have hdiff := le_abs_self (|squash x| - |squash b|)
    unfold targetMargin at hSmall ⊢
    linarith
  have hden : 0 < (targetMargin b / 2) * targetMargin b :=
    mul_pos (half_pos hM) hM
  have hden' : (targetMargin b / 2) * targetMargin b ≤
      (1-|squash x|)*(1-|squash b|) := by
    change (targetMargin b / 2) * targetMargin b ≤
      (1-|squash x|)*targetMargin b
    exact mul_le_mul_of_nonneg_right hx hM.le
  calc
    |x-b| = |unsquash (squash x) - unsquash (squash b)| := by
      rw [unsquash_squash, unsquash_squash]
    _ ≤ |squash x - squash b| /
        ((1-|squash x|)*(1-|squash b|)) :=
      UNSQUASH_DIFFERENCE_BOUND (squash_abs_lt_one x) (squash_abs_lt_one b)
    _ ≤ |squash x - squash b| /
        ((targetMargin b / 2) * targetMargin b) :=
      div_le_div_of_nonneg_left (abs_nonneg _) hden hden'
    _ ≤ _ := div_le_div_of_nonneg_right hError hden.le

theorem encodedMass_difference_factor (m : ℕ) (x b : ℝ) :
    encodedMass m x - encodedMass m b =
      dyadicWeight m * (squash x - squash b) := by
  unfold encodedMass
  ring

theorem RAW_DIFFERENCE_OF_ENCODED_MASS_ERROR
    (m : ℕ) (x b ε : ℝ)
    (hError : |encodedMass m x - encodedMass m b| ≤ ε)
    (hSmall : ε / dyadicWeight m ≤ targetMargin b / 2) :
    |x-b| ≤ (ε / dyadicWeight m) /
      ((targetMargin b / 2)*targetMargin b) := by
  have hw := dyadicWeight_pos m
  rw [encodedMass_difference_factor, abs_mul, abs_of_pos hw] at hError
  apply RAW_DIFFERENCE_OF_SQUASH_ERROR x b (ε / dyadicWeight m) _ hSmall
  apply (le_div_iff₀ hw).mpr
  simpa only [mul_comm] using hError

/-- Fixed-height finite probes recover any chosen packed raw coordinate
to an explicit tolerance, provided the target is separated from
saturation at the requested encoded tolerance. -/
theorem PACKED_FIXED_HEIGHT_RAW_COORDINATE_STABILITY
    (M : HausdorffMomentData) (r N m : ℕ) {ε : ℝ} (hε : 0 < ε)
    (hTail : ∀ n : ℕ, N ≤ n → 2 * dyadicWeight n ≤ ε/2)
    (hHead : ∀ n : ℕ, n < N →
      fixedHeight *
        |(packedHerglotzProfile M r (Complex.mk (n : ℝ) fixedHeight)).im -
          (packedHerglotzTarget M (Complex.mk (n : ℝ) fixedHeight)).im| ≤ ε/4)
    (hSmall : (ε/2) / dyadicWeight m ≤ targetMargin (packedTarget M m)/2) :
    |packedMoment M r m - packedTarget M m| ≤
      ((ε/2) / dyadicWeight m) /
        ((targetMargin (packedTarget M m)/2)*targetMargin (packedTarget M m)) :=
  RAW_DIFFERENCE_OF_ENCODED_MASS_ERROR m (packedMoment M r m) (packedTarget M m)
    (ε/2) (PACKED_FIXED_HEIGHT_FINITE_PREFIX_CONTROL M r N hε hTail hHead m)
    hSmall

#print axioms UNSQUASH_DIFFERENCE_BOUND
#print axioms RAW_DIFFERENCE_OF_SQUASH_ERROR
#print axioms RAW_DIFFERENCE_OF_ENCODED_MASS_ERROR
#print axioms PACKED_FIXED_HEIGHT_RAW_COORDINATE_STABILITY

end MasterPackage.IndependentRawCoordinateStability
