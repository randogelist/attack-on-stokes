import LanglandsAssembly.NativeEndpoints
import ODD_ZETA_SERIOUS_CANDIDATE_KGRH.Spine.AHVRPNT_KGRH_RR_Herglotz
import Mathlib.MeasureTheory.Integral.Bochner.Basic

set_option autoImplicit false
noncomputable section

open scoped BigOperators

namespace AttackOnZetaSeriousCandidateKGRH

/-- Unit-modulus Fourier kernel applied to a real spectral phase. -/
def nativeHVRKGRHPhaseKernel (n : ℕ) (theta : ℝ) : ℂ :=
  Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((n : ℝ) * theta))

/--
The phase is now explicitly read from the existing HVR resolvent:
the argument of the resolvent at the scaled real spectral point rho*x.
This avoids introducing an unrelated free phase function.
-/
def nativeHVRResolventPhase
    (H : LanglandsAssembly.HVRPositiveResolvent)
    (rho x : ℝ) : ℝ :=
  Complex.arg (H.resolvent ((rho * x : ℝ) : ℂ)) / (2 * Real.pi)

/--
The HVR phase map must be measurable. This is a regularity obligation
on the existing resolvent readout, not a free choice of a new phase.
-/
structure KGRHNativeHVRPhaseAttachment (k L : ℕ)
    (I : AHVRPNTKGRHRRIntertwiner k L) where
  hvr : LanglandsAssembly.HVRPositiveResolvent
  phaseMeasurable : ∀ rho : ℝ,
    Measurable (fun x : ℝ => nativeHVRResolventPhase hvr rho x)
  exactScaledRRIdentity : ∀ (rho : ℝ), 0 < rho → rho < 1 →
    ∀ n : ℕ,
      (∫ x : ℝ,
        nativeHVRKGRHPhaseKernel n (nativeHVRResolventPhase hvr rho x)
          ∂hvr.sigma) =
          (rho : ℂ) ^ n * I.rrCoeff n

/-- The resolvent-derived Fourier phase has unit modulus. -/
theorem nativeHVRKGRHPhaseKernel_norm (n : ℕ) (theta : ℝ) :
    ‖nativeHVRKGRHPhaseKernel n theta‖ = 1 := by
  unfold nativeHVRKGRHPhaseKernel
  rw [Complex.norm_exp]
  simp only [Complex.mul_re, Complex.I_re, Complex.ofReal_im,
    mul_zero, zero_mul, sub_zero, Real.exp_zero]

/--
Probability of the existing HVR measure supplies the Fourier moment
bound automatically. This is no longer an independent admission field.
-/
theorem KGRHNativeHVRPhaseAttachment.phaseMomentBound
    {k L : ℕ} {I : AHVRPNTKGRHRRIntertwiner k L}
    (T : KGRHNativeHVRPhaseAttachment k L I)
    (rho : ℝ) (n : ℕ) :
    ‖∫ x : ℝ,
      nativeHVRKGRHPhaseKernel n (nativeHVRResolventPhase T.hvr rho x)
        ∂T.hvr.sigma‖ ≤ 1 := by
  letI : IsProbabilityMeasure T.hvr.sigma := T.hvr.probability
  calc
    ‖∫ x : ℝ,
        nativeHVRKGRHPhaseKernel n (nativeHVRResolventPhase T.hvr rho x)
          ∂T.hvr.sigma‖
      ≤ ∫ x : ℝ,
          ‖nativeHVRKGRHPhaseKernel n
            (nativeHVRResolventPhase T.hvr rho x)‖ ∂T.hvr.sigma :=
        MeasureTheory.norm_integral_le_integral_norm _
    _ = 1 := by
      simp [nativeHVRKGRHPhaseKernel_norm]

/-- The native HVR attachment yields the normalized RR coefficient bound. -/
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
          nativeHVRKGRHPhaseKernel n
            (nativeHVRResolventPhase T.hvr rho x) ∂T.hvr.sigma‖ := by
            rw [← T.exactScaledRRIdentity rho hrho hrho_lt n]
      _ ≤ 1 := T.phaseMomentBound rho n
  have hdiv : ‖I.rrCoeff n‖ ≤ 1 / rho ^ n :=
    (le_div_iff₀ hpow).2 (by simpa [mul_comm] using hprod)
  calc
    ‖I.rrCoeff n‖ ≤ 1 / rho ^ n := hdiv
    _ = rho⁻¹ ^ n := by rw [one_div, inv_pow]

/-- The fixed native HVR probability measure, with its resolvent-derived
phase readout at every scale, implies subexponential RR coefficient growth. -/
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

/-- Universal native-HVR admission, preserving every k and L. -/
def KGRHUniversalNativeHVRAdmission : Prop :=
  ∀ k : ℕ, 1 ≤ k →
    ∀ L : ℕ, 2 ≤ L →
      ∃ I : AHVRPNTKGRHRRIntertwiner k L,
        Nonempty (KGRHNativeHVRPhaseAttachment k L I)

end AttackOnZetaSeriousCandidateKGRH
