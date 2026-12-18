import LanglandsAssembly.NativeEndpoints
import ODD_ZETA_SERIOUS_CANDIDATE_KGRH.Spine.AHVRPNT_KGRH_RR_Herglotz
import Mathlib.MeasureTheory.Integral.Bochner.Basic

set_option autoImplicit false
noncomputable section

open scoped BigOperators

namespace AttackOnZetaSeriousCandidateKGRH

/-- Unit-modulus Fourier kernel applied to the HVR spectral phase. -/
def nativeHVRKGRHPhaseKernel (n : ℕ) (theta : ℝ) : ℂ :=
  Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((n : ℝ) * theta))

/--
Direct attachment to the existing native HVRPositiveResolvent endpoint.

This reuses exactly the registered HVR probability law, its [0,1]
support, and its normalized moment sequence. The new arithmetic datum
is the scale-dependent phase readout and its exact KGRH RR identity.
-/
structure KGRHNativeHVRPhaseAttachment (k L : ℕ)
    (I : AHVRPNTKGRHRRIntertwiner k L) where
  hvr : LanglandsAssembly.HVRPositiveResolvent
  phaseMap : ℝ → ℝ → ℝ
  phaseMap_measurable : ∀ rho : ℝ, Measurable (phaseMap rho)
  phaseMomentBound : ∀ (rho : ℝ) (n : ℕ),
    ‖∫ x : ℝ,
      nativeHVRKGRHPhaseKernel n (phaseMap rho x) ∂hvr.sigma‖ ≤ 1
  exactScaledRRIdentity : ∀ (rho : ℝ), 0 < rho → rho < 1 →
    ∀ n : ℕ,
      (∫ x : ℝ,
        nativeHVRKGRHPhaseKernel n (phaseMap rho x) ∂hvr.sigma) =
          (rho : ℂ) ^ n * I.rrCoeff n

/-- The actual native HVR phase attachment yields the RR coefficient bound. -/
theorem KGRHNativeHVRPhaseAttachment.coefficientBound
    {k L : ℕ} {I : AHVRPNTKGRHRRIntertwiner k L}
    (T : KGRHNativeHVRPhaseAttachment k L I)
    {rho : ℝ} (hrho : 0 < rho) (hrho_lt : rho < 1)
    (n : ℕ) :
    ‖I.rrCoeff n‖ ≤ rho⁻¹ ^ n := by
  have hpow : 0 < rho ^ n := pow_pos hrho _
  have hprod : rho ^ n * ‖I.rrCoeff n‖ ≤ 1 := by
    calc
      rho ^ n * ‖I.rrCoeff n‖ =
          ‖(rho : ℂ) ^ n * I.rrCoeff n‖ := by
            simp [norm_mul, Complex.norm_real, abs_of_pos hrho]
      _ = ‖∫ x : ℝ,
          nativeHVRKGRHPhaseKernel n (T.phaseMap rho x) ∂T.hvr.sigma‖ := by
            rw [← T.exactScaledRRIdentity rho hrho hrho_lt n]
      _ ≤ 1 := T.phaseMomentBound rho n
  have hdiv : ‖I.rrCoeff n‖ ≤ 1 / rho ^ n :=
    (le_div_iff₀ hpow).2 (by simpa [mul_comm] using hprod)
  calc
    ‖I.rrCoeff n‖ ≤ 1 / rho ^ n := hdiv
    _ = rho⁻¹ ^ n := by rw [one_div, inv_pow]

/-- The fixed native HVR probability measure, with its exact phase
readout at every scale, implies subexponential RR coefficient growth. -/
theorem KGRHNativeHVRPhaseAttachment.rrSubexponential
    {k L : ℕ} {I : AHVRPNTKGRHRRIntertwiner k L}
    (T : KGRHNativeHVRPhaseAttachment k L I) :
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
  refine ⟨2, by norm_num, ?_⟩
  intro n
  have hcoeff := T.coefficientBound hrho hrho_lt n
  have hpow : rho⁻¹ = b := by simp [rho]
  rw [hpow] at hcoeff
  have hbpow : 0 ≤ b ^ n := pow_nonneg hbpos.le n
  calc
    ‖I.rrCoeff n‖ ≤ b ^ n := hcoeff
    _ ≤ 2 * b ^ n := by nlinarith

/--
Universal native-HVR admission, keeping the complete all-weight,
all-modulus scope. The HVR source is the existing registered positive
resolvent, not a newly invented measure.
-/
def KGRHUniversalNativeHVRAdmission : Prop :=
  ∀ k : ℕ, 1 ≤ k →
    ∀ L : ℕ, 2 ≤ L →
      ∃ I : AHVRPNTKGRHRRIntertwiner k L,
        Nonempty (KGRHNativeHVRPhaseAttachment k L I)

end AttackOnZetaSeriousCandidateKGRH
