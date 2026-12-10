import MontgomeryTheoremPackage.Spine.WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON.FaceCoreCofinalEntropyGap_uncompiled
import MontgomeryTheoremPackage.Spine.WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON.CofinalSlackPrimeReceivers_uncompiled

set_option autoImplicit false
noncomputable section

open Set

namespace MontgomeryTheoremPackage
namespace Spine
namespace WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON

/--
Height-cofinal recurrence is sufficient for the actual positive WA02 endpoint.

The selected recurrence height is chosen only after every theoremic threshold
and the requested prime-size threshold are known.
-/
theorem cofinalHeightRecurrence_to_actual_WA02
    (hRH : RiemannHypothesis)
    (hMass : SplineFaceMassSharpLower)
    (hLi81 : Li81SplinePrimeExcursionReceiver hRH)
    (hScale : FaceLowerCriticalScaleCalibrationCofinal)
    (hCofinal : FaceBlockPrimeCofinality)
    (hTime : FaceBlockTimeLower)
    (hRec : CofinalHeightPositiveFaceRecurrence) :
    WA02_MONTGOMERY_POSITIVE_RECURRENCE.Holds
      actualPrimeCountingProfile := by
  intro ε hε X
  obtain ⟨slack₀, η, hη, Nscale, hScale⟩ := hScale ε hε
  obtain ⟨slack, hslack, hRecSlack⟩ :=
    hRec slack₀ (η / 2) (by positivity)
  obtain ⟨Nmass, hMass⟩ := hMass η hη
  obtain ⟨Nli, hLi81⟩ := hLi81 η hη
  obtain ⟨Ncof, hCof⟩ := hCofinal slack X
  let H₀ := max Nscale (max Nmass (max Nli (max Ncof 2)))
  obtain ⟨H, hH₀, hActive, t, ht, hDefFejer⟩ :=
    hRecSlack H₀
  have hScaleH :=
    hScale slack H hslack
      ((le_max_left Nscale _).trans hH₀)
  have hMassH :=
    hMass H
      ((le_max_left Nmass (max Nli (max Ncof 2))).trans
        ((le_max_right Nscale _).trans hH₀))
  have hLiH :=
    hLi81 H
      ((le_max_left Nli (max Ncof 2)).trans
        ((le_max_right Nmass _).trans
          ((le_max_right Nscale _).trans hH₀)))
  have hCofH :=
    hCof H
      ((le_max_left Ncof 2).trans
        ((le_max_right Nli _).trans
          ((le_max_right Nmass _).trans
            ((le_max_right Nscale _).trans hH₀))))
  have hH2 : 2 ≤ H := by
    exact (le_max_right Ncof 2).trans
      ((le_max_right Nli _).trans
        ((le_max_right Nmass _).trans
          ((le_max_right Nscale _).trans hH₀)))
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
  have hNorm := hScaleH t r ht hrlo hrhi hErrLower
  have hX := hCofH t r ht hrlo
  exact ⟨Real.exp r, hX, hNorm⟩

/--
The same height-cofinal positive-face recurrence gives the actual negative
WA03 endpoint through cubic triple-time transfer.
-/
theorem cofinalHeightRecurrence_to_actual_WA03
    (hRH : RiemannHypothesis)
    (hMass : SplineFaceMassSharpLower)
    (hLi81 : Li81SplinePrimeNegativeExcursionReceiver hRH)
    (hScale : FaceNegativeTripleCriticalScaleCalibrationCofinal)
    (hCofinal : FaceTripleBlockPrimeCofinality)
    (hTime : FaceBlockTimeLower)
    (hRec : CofinalHeightPositiveFaceRecurrence) :
    WA03_MONTGOMERY_NEGATIVE_RECURRENCE.Holds
      actualPrimeCountingProfile := by
  intro ε hε X
  obtain ⟨slack₀, η, hη, Nscale, hScale⟩ := hScale ε hε
  obtain ⟨slack, hslack, hRecSlack⟩ :=
    hRec slack₀ (η / 18) (by positivity)
  obtain ⟨Nmass, hMass⟩ := hMass η hη
  obtain ⟨Nli, hLi81⟩ := hLi81 η hη
  obtain ⟨Ncof, hCof⟩ := hCofinal slack X
  let H₀ := max Nscale (max Nmass (max Nli (max Ncof 2)))
  obtain ⟨H, hH₀, hActive, t, ht, hDefPos⟩ :=
    hRecSlack H₀
  have hScaleH :=
    hScale slack H hslack
      ((le_max_left Nscale _).trans hH₀)
  have hMassH :=
    hMass H
      ((le_max_left Nmass (max Nli (max Ncof 2))).trans
        ((le_max_right Nscale _).trans hH₀))
  have hLiH :=
    hLi81 H
      ((le_max_left Nli (max Ncof 2)).trans
        ((le_max_right Nmass _).trans
          ((le_max_right Nscale _).trans hH₀)))
  have hCofH :=
    hCof H
      ((le_max_left Ncof 2).trans
        ((le_max_right Nli _).trans
          ((le_max_right Nmass _).trans
            ((le_max_right Nscale _).trans hH₀))))
  have hH2 : 2 ≤ H := by
    exact (le_max_right Ncof 2).trans
      ((le_max_right Nli _).trans
        ((le_max_right Nmass _).trans
          ((le_max_right Nscale _).trans hH₀)))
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
