import ODD_ZETA_SERIOUS_CANDIDATE_KGRH.Spine.AHVRPNT_KGRH_RR_Herglotz
import Mathlib.MeasureTheory.Integral.Bochner.Basic

set_option autoImplicit false
noncomputable section

open scoped BigOperators

namespace AttackOnZetaSeriousCandidateKGRH

/-- The actual HVR source spectral space is the compact interval [0,1]. -/
abbrev KGRHHVRInterval := Set.Icc (0 : ℝ) 1

/--
The canonical Fourier phase readout of the HVR interval variable.

For x in [0,1], the nth phase is exp(2*pi*i*n*x). This is a unit-modulus
character, so integrating it against a finite positive HVR measure gives
a bounded complex Fourier moment.
-/
def kgrhHVRPhaseKernel (n : ℕ) (x : KGRHHVRInterval) : ℂ :=
  Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
    ((n : ℝ) * (x : ℝ)))

/--
A source-side HVR readout for the normalized KGRH RR coefficients.

Unlike the earlier arbitrary phaseMap interface, this fixes the Fourier
kernel explicitly on the existing HVR interval [0,1]. The remaining
substantive bridge is the exact scaled-moment identity with the canonical
KGRH RR coefficients.
-/
/-- Every HVR Fourier phase has unit modulus. -/
theorem kgrhHVRPhaseKernel_norm (n : ℕ) (x : KGRHHVRInterval) :
    ‖kgrhHVRPhaseKernel n x‖ = 1 := by
  unfold kgrhHVRPhaseKernel
  rw [Complex.norm_exp]
  simp [Complex.mul_re]

structure KGRHHVRIntervalReadout (k L : ℕ)
    (I : AHVRPNTKGRHRRIntertwiner k L) (rho : ℝ) where
  rho_pos : 0 < rho
  rho_lt_one : rho < 1
  sourceMeasure : MeasureTheory.Measure KGRHHVRInterval
  sourceFinite : sourceMeasure Set.univ < ∞
  sourcePositive : 0 ≤ sourceMeasure Set.univ
  mass : ℝ
  mass_nonneg : 0 ≤ mass
  phaseMoment : ℕ → ℂ
  phaseMoment_eq_integral : ∀ n : ℕ,
    phaseMoment n =
      ∫ x : KGRHHVRInterval, kgrhHVRPhaseKernel n x ∂sourceMeasure
  phaseMomentBound : ∀ n : ℕ, ‖phaseMoment n‖ ≤ mass
  exactScaledRRIdentity : ∀ n : ℕ,
    phaseMoment n = (rho : ℂ) ^ n * I.rrCoeff n

/-- All-scale HVR interval readout for the normalized KGRH RR coefficients. -/
def KGRHHVRIntervalHerglotzFamily (k L : ℕ)
    (I : AHVRPNTKGRHRRIntertwiner k L) : Prop :=
  ∀ rho : ℝ, 0 < rho → rho < 1 →
    Nonempty (KGRHHVRIntervalReadout k L I rho)

/-- A bounded interval Fourier readout gives the coefficient estimate. -/
theorem KGRHHVRIntervalReadout.coefficientBound
    {k L : ℕ} {I : AHVRPNTKGRHRRIntertwiner k L} {rho : ℝ}
    (H : KGRHHVRIntervalReadout k L I rho) (n : ℕ) :
    ‖I.rrCoeff n‖ ≤ H.mass * rho⁻¹ ^ n := by
  have hpow : 0 < rho ^ n := pow_pos H.rho_pos _
  have hprod : rho ^ n * ‖I.rrCoeff n‖ ≤ H.mass := by
    calc
      rho ^ n * ‖I.rrCoeff n‖ =
          ‖(rho : ℂ) ^ n * I.rrCoeff n‖ := by
            simp [norm_mul, Complex.norm_real, abs_of_pos H.rho_pos]
      _ = ‖H.phaseMoment n‖ := by
            rw [H.exactScaledRRIdentity n]
      _ ≤ H.mass := H.phaseMomentBound n
  have hdiv : ‖I.rrCoeff n‖ ≤ H.mass / rho ^ n :=
    (le_div_iff₀ hpow).2 (by simpa [mul_comm] using hprod)
  calc
    ‖I.rrCoeff n‖ ≤ H.mass / rho ^ n := hdiv
    _ = H.mass * rho⁻¹ ^ n := by
      rw [div_eq_mul_inv, inv_pow]

/-- Every scale interval readout yields subexponential normalized RR growth. -/
theorem KGRHHVRIntervalHerglotzFamily.rrSubexponential
    {k L : ℕ} {I : AHVRPNTKGRHRRIntertwiner k L}
    (h : KGRHHVRIntervalHerglotzFamily k L I) :
    KGRHRRSubexponential I.rrCoeff := by
  intro b hb
  have hbpos : 0 < b := lt_trans zero_lt_one hb
  let rho : ℝ := b⁻¹
  have hrho : 0 < rho := by
    dsimp [rho]
    exact inv_pos.mpr hbpos
  have hrho_lt : rho < 1 := by
    dsimp [rho]
    exact (inv_lt_one₀ hbpos).2 hb
  obtain ⟨H⟩ := h rho hrho hrho_lt
  refine ⟨H.mass + 1, by linarith [H.mass_nonneg], ?_⟩
  intro n
  have hcoeff := H.coefficientBound n
  have hpow : rho⁻¹ = b := by simp [rho]
  rw [hpow] at hcoeff
  calc
    ‖I.rrCoeff n‖ ≤ H.mass * b ^ n := hcoeff
    _ ≤ (H.mass + 1) * b ^ n := by
      have hbpow : 0 ≤ b ^ n := pow_nonneg hbpos.le n
      nlinarith [H.mass_nonneg, hbpow]

/--
Universal interval-HVR admission, with no restriction on the odd-zeta
weight k or progression modulus L.
-/
def KGRHUniversalIntervalHVRAdmission : Prop :=
  ∀ k : ℕ, 1 ≤ k →
    ∀ L : ℕ, 2 ≤ L →
      ∃ I : AHVRPNTKGRHRRIntertwiner k L,
        KGRHHVRIntervalHerglotzFamily k L I

/-- Universal interval-HVR admission gives the normalized RR growth
receiver for every arithmetic pair (k,L). -/
theorem KGRHUniversalIntervalHVRAdmission.rrSubexponential
    (h : KGRHUniversalIntervalHVRAdmission) :
    ∀ (k : ℕ) (hk : 1 ≤ k) (L : ℕ) (hL : 2 ≤ L),
      ∃ I : AHVRPNTKGRHRRIntertwiner k L,
        KGRHRRSubexponential I.rrCoeff := by
  intro k hk L hL
  obtain ⟨I, hI⟩ := h k hk L hL
  exact ⟨I, hI.rrSubexponential⟩

end AttackOnZetaSeriousCandidateKGRH
