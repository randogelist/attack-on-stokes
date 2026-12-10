import MontgomeryTheoremPackage.Spine.WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON.ZeroCountSquareMass_uncompiled

set_option autoImplicit false
noncomputable section

open scoped BigOperators

namespace MontgomeryTheoremPackage
namespace Spine
namespace WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON

/-- Multiplicity-square count of distinct critical-line ordinates up to T. -/
noncomputable def criticalMultiplicitySquareMass (T : ℝ) : ℝ :=
  ∑ s : ZetaCriticalZeroUpToHeight T,
    (analyticOrderNatAt riemannZeta s.1 : ℝ) ^ 2

/--
Montgomery pair-correlation multiplicity-square support under literal RH.

Classically, Montgomery's RH pair-correlation theorem gives

  sum_{0<gamma<=T} m_gamma^2 << T log T.

This structure records only that consequence on the literal Mathlib zero
carrier. It is theorem-port support, not a Montgomery research endpoint.
-/
structure RHPairCorrelationMultiplicitySquarePort
    (hRH : RiemannHypothesis) : Type where
  C : ℝ
  C_nonneg : 0 ≤ C
  threshold : ℕ
  square_mass_upper :
    ∀ T : ℝ, (threshold : ℝ) ≤ T →
      criticalMultiplicitySquareMass T ≤
        C * T * (1 + |Real.log T|)

/-- Literature-port proposition for Montgomery's proved RH theorem. -/
def MontgomeryRHPairCorrelationMultiplicitySquarePort : Prop :=
  ∀ hRH : RiemannHypothesis,
    Nonempty (RHPairCorrelationMultiplicitySquarePort hRH)

/--
RH pair-correlation sharpened H4 coefficient-square law.

Compared with the coarse classical O(log^2 h / h) law, the cumulative
multiplicity-square theorem removes one full logarithm.
-/
def CriticalHighShellRHPairCorrelationSquareMassLaw : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧
    ∃ N : ℕ, ∀ Y shell : ℕ,
      N ≤ Y →
      upperFourthActive Y shell →
      upperFourthCoefficientSquareMass Y shell ≤
        C * upperFourthLogWeight Y shell /
          (1 + upperShellHeight Y shell)

/--
Finite transport target from the cumulative multiplicity-square theorem to
the canonical wavelet square mass.

The proof uses the already proved grouped coefficient identity and the
uniform base-factor bound |b_h(gamma)| <= 20/(1+h) on gamma<=2h.
-/
def RHPairCorrelationToHighShellSquareMassBridge : Prop :=
  ∀ hRH : RiemannHypothesis,
    RHPairCorrelationMultiplicitySquarePort hRH →
      CriticalHighShellRHPairCorrelationSquareMassLaw

/--
The sharpened RH square-mass law theoremically implies the older coarse
square-mass support used by all existing receivers.
-/
theorem rhPairCorrelationSquareMass_to_squareMass
    (h : CriticalHighShellRHPairCorrelationSquareMassLaw) :
    CriticalHighShellSquareMassLaw := by
  rcases h with ⟨C, hC, N, hN⟩
  refine ⟨C, hC, N, ?_⟩
  intro Y shell hY hActive
  have hsq := hN Y shell hY hActive
  have hL : 1 ≤ upperFourthLogWeight Y shell := by
    unfold upperFourthLogWeight
    linarith [abs_nonneg (Real.log (2 + upperShellHeight Y shell))]
  have hLL :
      C * upperFourthLogWeight Y shell ≤
        C * (upperFourthLogWeight Y shell) ^ 2 := by
    have hpow :
        upperFourthLogWeight Y shell ≤
          (upperFourthLogWeight Y shell) ^ 2 := by
      nlinarith
    exact mul_le_mul_of_nonneg_left hpow hC
  have hden : 0 < 1 + upperShellHeight Y shell := by positivity
  exact hsq.trans (div_le_div_of_nonneg_right hLL hden.le)

end WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON
end Spine
end MontgomeryTheoremPackage
