import ODD_ZETA_SERIOUS_CANDIDATE_KGRH.Spine.AHVRPNT_KGRH_RR_Herglotz
import Mathlib.MeasureTheory.Integral.Bochner.Basic

set_option autoImplicit false
noncomputable section

open scoped BigOperators

namespace AttackOnZetaSeriousCandidateKGRH

/-- The source spectral space used by the HVR positive-resolvent package. -/
abbrev KGRHHVRInterval := Set.Icc (0 : ℝ) 1

/-- Fourier character evaluated at a real phase. -/
def kgrhHVRPhaseKernel (n : ℕ) (theta : ℝ) : ℂ :=
  Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((n : ℝ) * theta))

/-- The Fourier phase has unit modulus for every index and phase. -/
theorem kgrhHVRPhaseKernel_norm (n : ℕ) (theta : ℝ) :
    ‖kgrhHVRPhaseKernel n theta‖ = 1 := by
  unfold kgrhHVRPhaseKernel
  rw [Complex.norm_exp]
  simp [Complex.mul_re]

/--
One fixed positive HVR spectral measure, with a scale-dependent phase
transport. This is stricter than choosing an unrelated measure at every
rho: every scale must be read from the same underlying HVR measure.
-/
structure KGRHFixedHVRPhaseTransport (k L : ℕ)
    (I : AHVRPNTKGRHRRIntertwiner k L) where
  sourceMeasure : MeasureTheory.Measure KGRHHVRInterval
  sourceFinite : sourceMeasure Set.univ < ∞
  sourcePositive : 0 ≤ sourceMeasure Set.univ
  mass : ℝ
  mass_nonneg : 0 ≤ mass
  phaseMap : ℝ → KGRHHVRInterval → ℝ
  phaseMap_measurable : ∀ rho : ℝ, Measurable (phaseMap rho)
  phaseMomentBound : ∀ (rho : ℝ) (n : ℕ),
    ‖∫ x : KGRHHVRInterval,
      kgrhHVRPhaseKernel n (phaseMap rho x) ∂sourceMeasure‖ ≤ mass

/--
The exact scaled-moment identity tying the one HVR measure to the
normalized KGRH RR coefficients at every interior scale.
-/
def KGRHFixedHVRPhaseTransport.HasExactRRReadout
    {k L : ℕ} {I : AHVRPNTKGRHRRIntertwiner k L}
    (T : KGRHFixedHVRPhaseTransport k L I) : Prop :=
  ∀ rho : ℝ, 0 < rho → rho < 1 →
    ∀ n : ℕ,
      (∫ x : KGRHHVRInterval,
        kgrhHVRPhaseKernel n (T.phaseMap rho x) ∂T.sourceMeasure) =
          (rho : ℂ) ^ n * I.rrCoeff n

/--
The fixed-measure HVR transport gives the scale-wise coefficient bound.
The proof uses only the exact moment identity and the finite-mass Fourier
bound; it does not infer arithmetic cancellation from positivity alone.
-/
theorem KGRHFixedHVRPhaseTransport.coefficientBound
    {k L : ℕ} {I : AHVRPNTKGRHRRIntertwiner k L}
    (T : KGRHFixedHVRPhaseTransport k L I)
    (hT : T.HasExactRRReadout)
    {rho : ℝ} (hrho : 0 < rho) (hrho_lt : rho < 1)
    (n : ℕ) :
    ‖I.rrCoeff n‖ ≤ T.mass * rho⁻¹ ^ n := by
  have hpow : 0 < rho ^ n := pow_pos hrho _
  have hprod : rho ^ n * ‖I.rrCoeff n‖ ≤ T.mass := by
    calc
      rho ^ n * ‖I.rrCoeff n‖ =
          ‖(rho : ℂ) ^ n * I.rrCoeff n‖ := by
            simp [norm_mul, Complex.norm_real, abs_of_pos hrho]
      _ = ‖∫ x : KGRHHVRInterval,
          kgrhHVRPhaseKernel n (T.phaseMap rho x) ∂T.sourceMeasure‖ := by
            rw [← hT rho hrho hrho_lt n]
      _ ≤ T.mass := T.phaseMomentBound rho n
  have hdiv : ‖I.rrCoeff n‖ ≤ T.mass / rho ^ n :=
    (le_div_iff₀ hpow).2 (by simpa [mul_comm] using hprod)
  calc
    ‖I.rrCoeff n‖ ≤ T.mass / rho ^ n := hdiv
    _ = T.mass * rho⁻¹ ^ n := by
      rw [div_eq_mul_inv, inv_pow]

/-- A fixed HVR measure with exact all-scale readout gives the
normalized KGRH RR coefficient-growth criterion. -/
theorem KGRHFixedHVRPhaseTransport.rrSubexponential
    {k L : ℕ} {I : AHVRPNTKGRHRRIntertwiner k L}
    (T : KGRHFixedHVRPhaseTransport k L I)
    (hT : T.HasExactRRReadout) :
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
  refine ⟨T.mass + 1, by linarith [T.mass_nonneg], ?_⟩
  intro n
  have hcoeff := T.coefficientBound hT hrho hrho_lt n
  have hpow : rho⁻¹ = b := by simp [rho]
  rw [hpow] at hcoeff
  calc
    ‖I.rrCoeff n‖ ≤ T.mass * b ^ n := hcoeff
    _ ≤ (T.mass + 1) * b ^ n := by
      have hbpow : 0 ≤ b ^ n := pow_nonneg hbpos.le n
      nlinarith [T.mass_nonneg, hbpow]

/-- Universal fixed-HVR-measure transport admission, with all (k,L)
quantifiers and every scale 0<rho<1 retained. -/
def KGRHUniversalFixedHVRTransport : Prop :=
  ∀ k : ℕ, 1 ≤ k →
    ∀ L : ℕ, 2 ≤ L →
      ∃ I : AHVRPNTKGRHRRIntertwiner k L,
        ∃ T : KGRHFixedHVRPhaseTransport k L I,
          T.HasExactRRReadout

/-- Universal fixed-measure HVR transport yields universal normalized
RR coefficient growth. -/
theorem KGRHUniversalFixedHVRTransport.rrSubexponential
    (h : KGRHUniversalFixedHVRTransport) :
    ∀ (k : ℕ) (hk : 1 ≤ k) (L : ℕ) (hL : 2 ≤ L),
      ∃ I : AHVRPNTKGRHRRIntertwiner k L,
        KGRHRRSubexponential I.rrCoeff := by
  intro k hk L hL
  obtain ⟨I, T, hT⟩ := h k hk L hL
  exact ⟨I, T.rrSubexponential hT⟩

end AttackOnZetaSeriousCandidateKGRH
