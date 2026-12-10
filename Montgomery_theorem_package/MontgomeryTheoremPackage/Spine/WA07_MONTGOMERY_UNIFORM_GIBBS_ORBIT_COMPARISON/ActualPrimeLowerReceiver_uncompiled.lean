import MontgomeryTheoremPackage.Spine.Core
import MontgomeryTheoremPackage.Spine.WA02_MONTGOMERY_POSITIVE_RECURRENCE.SUB_PACKAGE_MAIN
import MontgomeryTheoremPackage.Spine.WA05_MONTGOMERY_WEIGHTED_POSITIVE_PHASE_RECURRENCE.SUB_PACKAGE_MAIN_uncompiled
import MontgomeryTheoremPackage.Spine.WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON.FaceSplineReceiver_uncompiled
import MontgomeryTheoremPackage.Spine.WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON.CriticalScale_uncompiled
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.LSeries.RiemannZeta

set_option autoImplicit false
noncomputable section

open Set

namespace MontgomeryTheoremPackage
namespace Spine
namespace WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON

/-- The actual prime-counting profile used by the ordinary Montgomery target. -/
abbrev actualPrimeCountingProfile : PrimeCountingProfile :=
  Chebyshev.psi

/-- Classical normalized prime error in logarithmic time. -/
def actualLogPrimeError (t : ℝ) : ℝ :=
  Real.exp (-t / 2) *
    (Chebyshev.psi (Real.exp t) - Real.exp t)

/--
Exact normalization identity to be used by the final lower receiver.

This is elementary real-function algebra; it is exposed separately so no
normalization is hidden in the analytic Li_81 bridge.
-/
def ActualPrimeNormalization : Prop :=
  ∀ t : ℝ, 1 < t →
    normalizedPrimeError actualPrimeCountingProfile (Real.exp t) =
      actualLogPrimeError t /
        (Real.log (Real.log t)) ^ 2

/--
Sharp lower mass for the smoother cubic-B-spline face packet.

The classical reciprocal-zero mass asymptotic plus
1-m(v)=O(v^2) gives this statement under the exact critical-zero support.
It is classical/theorem-port support, not a recurrence assumption.
-/
def SplineFaceMassSharpLower : Prop :=
  ∀ ε : ℝ, 0 < ε →
    ∃ N : ℕ, ∀ H : ℕ, N ≤ H →
      (montgomeryConstant - ε) * (faceLogScale H) ^ 2 ≤
        (splineFaceWeightedPacket H).mass

/--
Li_81 smoothing receiver specialized to the cubic-B-spline multiplier.

Under literal RH, a small spline-face defect produces a nearby actual
log-prime-error excursion.  The quartic-sinc time kernel is nonnegative,
has total mass one after normalization, and has enough decay for the RH
polynomial log-time error bound.
-/
def Li81SplinePrimeExcursionReceiver
    (hRH : RiemannHypothesis) : Prop :=
  ∀ ε : ℝ, 0 < ε →
    ∃ N : ℕ, ∀ H : ℕ, N ≤ H →
      ∀ t : ℝ,
        t ∈ uIoo
          (positiveFaceRequest 0 H).left
          (positiveFaceRequest 0 H).right →
        (splineFaceWeightedPacket H).positiveDefect t ≤
          ε * (faceLogScale H) ^ 2 →
        ∃ r : ℝ,
          t / 2 ≤ r ∧ r ≤ 3 * t / 2 ∧
          (splineFaceWeightedPacket H).mass -
              (splineFaceWeightedPacket H).positiveDefect t -
              ε * (faceLogScale H) ^ 2
            ≤ actualLogPrimeError r

/--
Pure critical-scale calibration.

For every requested final error, choose a fixed face slack and a smaller
internal error so that a log-time excursion at size
  (c0-3*eta) L_H^2
normalizes to at least c0-epsilon at every sufficiently large nearby point.
-/
def FaceLowerCriticalScaleCalibration : Prop :=
  ∀ ε : ℝ, 0 < ε →
    ∃ slack : ℕ, ∃ η : ℝ, 0 < η ∧
      ∃ N : ℕ, ∀ H : ℕ, N ≤ H →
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

/-- Critical face blocks escape every prescribed prime-scale threshold. -/
def FaceBlockPrimeCofinality : Prop :=
  ∀ slack : ℕ, ∀ X : ℝ,
    ∃ N : ℕ, ∀ H : ℕ, N ≤ H →
      ∀ t r : ℝ,
        t ∈ uIoo
          (positiveFaceRequest slack H).left
          (positiveFaceRequest slack H).right →
        t / 2 ≤ r →
        X ≤ Real.exp r

/--
Li_81 receiver in the exact current WA05/WA02 spine.

The only analytical input is the RH smoothing receiver.  Mass asymptotics,
critical-scale conversion and cofinality are kept as separate theoremic ports.
-/
theorem WA05_to_actual_WA02
    (hRH : RiemannHypothesis)
    (hMass : SplineFaceMassSharpLower)
    (hLi81 : Li81SplinePrimeExcursionReceiver hRH)
    (hScale : FaceLowerCriticalScaleCalibration)
    (hCofinal : FaceBlockPrimeCofinality)
    (hWA05 :
      WA05_MONTGOMERY_WEIGHTED_POSITIVE_PHASE_RECURRENCE.Holds) :
    WA02_MONTGOMERY_POSITIVE_RECURRENCE.Holds
      actualPrimeCountingProfile := by
  intro ε hε X
  obtain ⟨slack, η, hη, Nscale, hScale⟩ := hScale ε hε
  obtain ⟨Nmass, hMass⟩ := hMass η hη
  obtain ⟨Nli, hLi81⟩ := hLi81 η hη
  obtain ⟨Ncof, hCof⟩ := hCofinal slack X
  obtain ⟨Nwa, hWA⟩ := hWA05 slack (η / 2) (by positivity)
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
  obtain ⟨t, ht, hDefFejer⟩ := hWaH
  have hDefSpline :
      (splineFaceWeightedPacket H).positiveDefect t ≤
        η * (faceLogScale H) ^ 2 := by
    calc
      _ ≤ 2 * (positiveFaceWeightedPacket H).positiveDefect t :=
        splineFace_positiveDefect_le_two_fejer H t
      _ ≤ 2 * ((η / 2) * (faceLogScale H) ^ 2) :=
        mul_le_mul_of_nonneg_left hDefFejer (by norm_num)
      _ = η * (faceLogScale H) ^ 2 := by ring
  -- Li_81 is stated for slack zero only in the first source adapter.
  -- Reuse the same actual time with the chosen slack through a dedicated
  -- transport theorem in the next source layer.
  have hSlackTransport :
      t ∈ uIoo
          (positiveFaceRequest 0 H).left
          (positiveFaceRequest 0 H).right := by
    -- theoremic fixed-slack block embedding target
    sorry
  obtain ⟨r, hrlo, hrhi, hErr⟩ :=
    hLiH t hSlackTransport hDefSpline
  have hErrLower :
      (montgomeryConstant - 3 * η) *
          (faceLogScale H) ^ 2 ≤ actualLogPrimeError r := by
    have hmass := hMassH
    linarith
  have hNorm :=
    hScaleH t r ht hrlo hrhi hErrLower
  have hX := hCofH t r ht hrlo
  exact ⟨Real.exp r, hX, hNorm⟩

end WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON
end Spine
end MontgomeryTheoremPackage
