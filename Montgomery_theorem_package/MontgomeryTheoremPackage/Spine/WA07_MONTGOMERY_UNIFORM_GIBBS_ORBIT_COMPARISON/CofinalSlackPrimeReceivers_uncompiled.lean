import MontgomeryTheoremPackage.Spine.WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON.FaceCoreChenDiagonalCofinal_uncompiled
import MontgomeryTheoremPackage.Spine.WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON.ActualPrimeLowerReceiver_uncompiled
import MontgomeryTheoremPackage.Spine.WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON.ActualPrimeNegativeReceiver_uncompiled

set_option autoImplicit false
noncomputable section

open Set

namespace MontgomeryTheoremPackage
namespace Spine
namespace WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON

/--
Positive scale calibration uniform for every sufficiently large face slack.

This is theoremic real asymptotic work: faceTimeExponent is antitone and tends
to one, so once a slack is sufficiently large, every larger slack improves
the normalization loss.
-/
def FaceLowerCriticalScaleCalibrationCofinal : Prop :=
  ∀ ε : ℝ, 0 < ε →
    ∃ slack₀ : ℕ, ∃ η : ℝ, 0 < η ∧
      ∃ N : ℕ, ∀ slack H : ℕ,
        slack₀ ≤ slack →
        N ≤ H →
        ∀ t r : ℝ,
          t ∈ uIoo
            (positiveFaceRequest slack H).left
            (positiveFaceRequest slack H).right →
          t / 2 ≤ r →
          r ≤ 3 * t / 2 →
          (montgomeryConstant - 3 * η) *
              (faceLogScale H) ^ 2 ≤ actualLogPrimeError r →
          montgomeryConstant - ε ≤
            normalizedPrimeError actualPrimeCountingProfile
              (Real.exp r)

/-- Negative triple-time companion, uniform for sufficiently large slack. -/
def FaceNegativeTripleCriticalScaleCalibrationCofinal : Prop :=
  ∀ ε : ℝ, 0 < ε →
    ∃ slack₀ : ℕ, ∃ η : ℝ, 0 < η ∧
      ∃ N : ℕ, ∀ slack H : ℕ,
        slack₀ ≤ slack →
        N ≤ H →
        ∀ t r : ℝ,
          t ∈ uIoo
            (positiveFaceRequest slack H).left
            (positiveFaceRequest slack H).right →
          (3 * t) / 2 ≤ r →
          r ≤ 3 * (3 * t) / 2 →
          actualLogPrimeError r ≤
            -(montgomeryConstant - 3 * η) *
              (faceLogScale H) ^ 2 →
          normalizedPrimeError actualPrimeCountingProfile
              (Real.exp r) ≤
            -montgomeryConstant + ε

/--
Cofinal-slack recurrence is sufficient for the actual positive WA02 endpoint.
-/
theorem cofinalSlackRecurrence_to_actual_WA02
    (hRH : RiemannHypothesis)
    (hMass : SplineFaceMassSharpLower)
    (hLi81 : Li81SplinePrimeExcursionReceiver hRH)
    (hScale : FaceLowerCriticalScaleCalibrationCofinal)
    (hCofinal : FaceBlockPrimeCofinality)
    (hTime : FaceBlockTimeLower)
    (hRec : CofinalSlackPositiveFaceRecurrence) :
    WA02_MONTGOMERY_POSITIVE_RECURRENCE.Holds
      actualPrimeCountingProfile := by
  intro ε hε X
  obtain ⟨slack₀, η, hη, Nscale, hScale⟩ := hScale ε hε
  obtain ⟨slack, hslack, Nrec, hRec⟩ :=
    hRec slack₀ (η / 2) (by positivity)
  obtain ⟨Nmass, hMass⟩ := hMass η hη
  obtain ⟨Nli, hLi81⟩ := hLi81 η hη
  obtain ⟨Ncof, hCof⟩ := hCofinal slack X
  let N := max Nscale (max Nrec (max Nmass (max Nli Ncof)))
  let H := max N 2
  have hHN : N ≤ H := le_max_left _ _
  have hH2 : 2 ≤ H := le_max_right _ _
  have hScaleH := hScale slack H hslack
    ((le_max_left Nscale _).trans hHN)
  have hRecH := hRec H
    ((le_max_left Nrec (max Nmass (max Nli Ncof))).trans
      ((le_max_right Nscale _).trans hHN))
    hH2
  have hMassH := hMass H
    ((le_max_left Nmass (max Nli Ncof)).trans
      ((le_max_right Nrec _).trans
        ((le_max_right Nscale _).trans hHN)))
  have hLiH := hLi81 H
    ((le_max_left Nli Ncof).trans
      ((le_max_right Nmass _).trans
        ((le_max_right Nrec _).trans
          ((le_max_right Nscale _).trans hHN))))
  have hCofH := hCof H
    ((le_max_right Nli Ncof).trans
      ((le_max_right Nmass _).trans
        ((le_max_right Nrec _).trans
          ((le_max_right Nscale _).trans hHN))))
  obtain ⟨t, ht, hDefFejer⟩ := hRecH
  have hDefSpline :
      (splineFaceWeightedPacket H).positiveDefect t ≤
        η * (faceLogScale H) ^ 2 := by
    calc
      _ ≤ 2 * (positiveFaceWeightedPacket H).positiveDefect t :=
        splineFace_positiveDefect_le_two_fejer H t
      _ ≤ 2 * ((η / 2) * (faceLogScale H) ^ 2) :=
        mul_le_mul_of_nonneg_left hDefFejer (by norm_num)
      _ = η * (faceLogScale H) ^ 2 := by ring
  have htLarge : 1 ≤ t := hTime slack H t hH2 ht
  obtain ⟨r, hrlo, hrhi, hErr⟩ := hLiH t htLarge hDefSpline
  have hErrLower :
      (montgomeryConstant - 3 * η) *
          (faceLogScale H) ^ 2 ≤ actualLogPrimeError r := by
    linarith [hMassH]
  have hNorm :=
    hScaleH t r ht hrlo hrhi hErrLower
  have hX := hCofH t r ht hrlo
  exact ⟨Real.exp r, hX, hNorm⟩

/--
The same cofinal-slack positive-face recurrence gives the actual negative WA03
endpoint through cubic triple-time transfer.
-/
theorem cofinalSlackRecurrence_to_actual_WA03
    (hRH : RiemannHypothesis)
    (hMass : SplineFaceMassSharpLower)
    (hLi81 : Li81SplinePrimeNegativeExcursionReceiver hRH)
    (hScale : FaceNegativeTripleCriticalScaleCalibrationCofinal)
    (hCofinal : FaceTripleBlockPrimeCofinality)
    (hTime : FaceBlockTimeLower)
    (hRec : CofinalSlackPositiveFaceRecurrence) :
    WA03_MONTGOMERY_NEGATIVE_RECURRENCE.Holds
      actualPrimeCountingProfile := by
  intro ε hε X
  obtain ⟨slack₀, η, hη, Nscale, hScale⟩ := hScale ε hε
  obtain ⟨slack, hslack, Nrec, hRec⟩ :=
    hRec slack₀ (η / 18) (by positivity)
  obtain ⟨Nmass, hMass⟩ := hMass η hη
  obtain ⟨Nli, hLi81⟩ := hLi81 η hη
  obtain ⟨Ncof, hCof⟩ := hCofinal slack X
  let N := max Nscale (max Nrec (max Nmass (max Nli Ncof)))
  let H := max N 2
  have hHN : N ≤ H := le_max_left _ _
  have hH2 : 2 ≤ H := le_max_right _ _
  have hScaleH := hScale slack H hslack
    ((le_max_left Nscale _).trans hHN)
  have hRecH := hRec H
    ((le_max_left Nrec (max Nmass (max Nli Ncof))).trans
      ((le_max_right Nscale _).trans hHN))
    hH2
  have hMassH := hMass H
    ((le_max_left Nmass (max Nli Ncof)).trans
      ((le_max_right Nrec _).trans
        ((le_max_right Nscale _).trans hHN)))
  have hLiH := hLi81 H
    ((le_max_left Nli Ncof).trans
      ((le_max_right Nmass _).trans
        ((le_max_right Nrec _).trans
          ((le_max_right Nscale _).trans hHN))))
  have hCofH := hCof H
    ((le_max_right Nli Ncof).trans
      ((le_max_right Nmass _).trans
        ((le_max_right Nrec _).trans
          ((le_max_right Nscale _).trans hHN))))
  obtain ⟨t, ht, hDefPos⟩ := hRecH
  have hDefNeg :
      (splineFaceWeightedPacket H).negativeDefect (3 * t) ≤
        η * (faceLogScale H) ^ 2 := by
    calc
      _ ≤ 18 * (positiveFaceWeightedPacket H).positiveDefect t :=
        splineFace_negativeDefect_triple_le_eighteen_fejer H t
      _ ≤ 18 * ((η / 18) * (faceLogScale H) ^ 2) :=
        mul_le_mul_of_nonneg_left hDefPos (by norm_num)
      _ = η * (faceLogScale H) ^ 2 := by ring
  have htLarge : 1 ≤ 3 * t := by
    have ht1 := hTime slack H t hH2 ht
    nlinarith
  obtain ⟨r, hrlo, hrhi, hErr⟩ :=
    hLiH (3 * t) htLarge hDefNeg
  have hErrUpper :
      actualLogPrimeError r ≤
        -(montgomeryConstant - 3 * η) *
          (faceLogScale H) ^ 2 := by
    linarith [hMassH]
  have hNorm := hScaleH t r ht hrlo hrhi hErrUpper
  have hX := hCofH t r ht hrlo
  exact ⟨Real.exp r, hX, hNorm⟩

end WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON
end Spine
end MontgomeryTheoremPackage
