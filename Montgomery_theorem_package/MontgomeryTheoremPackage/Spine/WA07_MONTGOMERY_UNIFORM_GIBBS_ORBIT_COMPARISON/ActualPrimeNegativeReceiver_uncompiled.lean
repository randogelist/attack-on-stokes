import MontgomeryTheoremPackage.Spine.WA03_MONTGOMERY_NEGATIVE_RECURRENCE.SUB_PACKAGE_MAIN
import MontgomeryTheoremPackage.Spine.WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON.ActualPrimeLowerReceiver_uncompiled
import MontgomeryTheoremPackage.Spine.WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON.FaceSplineReceiver_uncompiled

set_option autoImplicit false
noncomputable section

open Set

namespace MontgomeryTheoremPackage
namespace Spine
namespace WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON

/--
Negative Li_81 smoothing receiver for the same cubic-B-spline packet.

A small negative-face defect gives a nearby actual negative log-prime-error
excursion.  This is the sign-reversed companion of
Li81SplinePrimeExcursionReceiver.
-/
def Li81SplinePrimeNegativeExcursionReceiver
    (hRH : RiemannHypothesis) : Prop :=
  ∀ ε : ℝ, 0 < ε →
    ∃ N : ℕ, ∀ H : ℕ, N ≤ H →
      ∀ t : ℝ,
        1 ≤ t →
        (splineFaceWeightedPacket H).negativeDefect t ≤
          ε * (faceLogScale H) ^ 2 →
        ∃ r : ℝ,
          t / 2 ≤ r ∧ r ≤ 3 * t / 2 ∧
          actualLogPrimeError r ≤
            -(splineFaceWeightedPacket H).mass +
              (splineFaceWeightedPacket H).negativeDefect t +
              ε * (faceLogScale H) ^ 2

/--
Critical scale calibration for the triple-time negative receiver.
-/
def FaceNegativeTripleCriticalScaleCalibration : Prop :=
  ∀ ε : ℝ, 0 < ε →
    ∃ slack : ℕ, ∃ η : ℝ, 0 < η ∧
      ∃ N : ℕ, ∀ H : ℕ, N ≤ H →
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

/-- Triple-time nearby points are also cofinal on the prime scale. -/
def FaceTripleBlockPrimeCofinality : Prop :=
  ∀ slack : ℕ, ∀ X : ℝ,
    ∃ N : ℕ, ∀ H : ℕ, N ≤ H →
      ∀ t r : ℝ,
        t ∈ uIoo
          (positiveFaceRequest slack H).left
          (positiveFaceRequest slack H).right →
        (3 * t) / 2 ≤ r →
        X ≤ Real.exp r

/--
One WA05 positive-face witness gives actual negative WA03 through cubic sign
transfer; no second recurrence assumption occurs.
-/
theorem WA05_to_actual_WA03
    (hRH : RiemannHypothesis)
    (hMass : SplineFaceMassSharpLower)
    (hLi81 : Li81SplinePrimeNegativeExcursionReceiver hRH)
    (hScale : FaceNegativeTripleCriticalScaleCalibration)
    (hCofinal : FaceTripleBlockPrimeCofinality)
    (hTime : FaceBlockTimeLower)
    (hWA05 :
      WA05_MONTGOMERY_WEIGHTED_POSITIVE_PHASE_RECURRENCE.Holds) :
    WA03_MONTGOMERY_NEGATIVE_RECURRENCE.Holds
      actualPrimeCountingProfile := by
  intro ε hε X
  obtain ⟨slack, η, hη, Nscale, hScale⟩ := hScale ε hε
  obtain ⟨Nmass, hMass⟩ := hMass η hη
  obtain ⟨Nli, hLi81⟩ := hLi81 η hη
  obtain ⟨Ncof, hCof⟩ := hCofinal slack X
  obtain ⟨Nwa, hWA⟩ := hWA05 slack (η / 18) (by positivity)
  let N := max Nscale (max Nmass (max Nli (max Ncof Nwa)))
  let H := max N 2
  have hHN : N ≤ H := le_max_left _ _
  have hH2 : 2 ≤ H := le_max_right _ _
  have hScaleH := hScale H
    ((le_max_left Nscale _).trans hHN)
  have hMassH := hMass H
    ((le_max_left Nmass (max Nli (max Ncof Nwa))).trans
      ((le_max_right Nscale _).trans hHN))
  have hLiH := hLi81 H
    ((le_max_left Nli (max Ncof Nwa)).trans
      ((le_max_right Nmass _).trans
        ((le_max_right Nscale _).trans hHN)))
  have hCofH := hCof H
    ((le_max_left Ncof Nwa).trans
      ((le_max_right Nli _).trans
        ((le_max_right Nmass _).trans
          ((le_max_right Nscale _).trans hHN))))
  have hWaH := hWA H
    ((le_max_right Ncof Nwa).trans
      ((le_max_right Nli _).trans
        ((le_max_right Nmass _).trans
          ((le_max_right Nscale _).trans hHN))))
    hH2
  obtain ⟨t, ht, hDefPos⟩ := hWaH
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
    have hmass := hMassH
    linarith
  have hNorm :=
    hScaleH t r ht hrlo hrhi hErrUpper
  have hX := hCofH t r ht hrlo
  exact ⟨Real.exp r, hX, hNorm⟩

end WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON
end Spine
end MontgomeryTheoremPackage
