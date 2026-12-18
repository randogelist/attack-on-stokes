import ODD_ZETA_SERIOUS_CANDIDATE_KGRH.Spine.AHVRPNT_KGRH_RR_Herglotz

set_option autoImplicit false
noncomputable section

open scoped BigOperators

namespace AttackOnZetaSeriousCandidateKGRH

/-- Source-side HVR measure space on the compact interval [0,1]. -/
abbrev KGRHHVRSourceSpace := Set.Icc (0 : ℝ) 1

/--
The missing spectral transport from the existing HVR [0,1] measure to
the circle measure required by the KGRH Toeplitz-Herglotz criterion.

The phase map is deliberately left as data: constructing it and proving
the transported-moment identity is the central cross-family obligation.
-/
structure KGRHHVRSpectralTransport (k L : ℕ)
    (I : AHVRPNTKGRHRRIntertwiner k L) (rho : ℝ) where
  sourceMeasure : MeasureTheory.Measure KGRHHVRSourceSpace
  sourceFinite : sourceMeasure Set.univ < ∞
  phaseMap : KGRHHVRSourceSpace → UnitCircle
  phaseMap_measurable : Measurable phaseMap
  targetMeasure : MeasureTheory.Measure UnitCircle
  target_is_pushforward :
    targetMeasure = MeasureTheory.Measure.map phaseMap sourceMeasure
  sourceMoment : ℕ → ℝ
  sourceMomentIdentity : ∀ n : ℕ,
    (∫ x : KGRHHVRSourceSpace, (x : ℝ) ^ n ∂sourceMeasure) =
      sourceMoment n
  /--
  Exact intertwining identity. Positivity of both measures does not
  imply this identity; it must be proved from the actual HVR readout.
  -/
  transportedMomentIdentity : ∀ n : ℕ,
    (∫ z : UnitCircle, (z : ℂ) ^ n ∂targetMeasure) =
      (rho : ℂ) ^ n * I.rrCoeff n

/--
All-weight/all-modulus HVR transport admission, with a finite spectral
moment bound at every scale. The bound is explicit and is not inferred
from the positivity of the source measure alone.
-/
def KGRHUniversalHVRTransportWithMass : Prop :=
  ∀ k : ℕ, 1 ≤ k →
    ∀ L : ℕ, 2 ≤ L →
      ∃ I : AHVRPNTKGRHRRIntertwiner k L,
        ∀ rho : ℝ, 0 < rho → rho < 1 →
          ∃ T : KGRHHVRSpectralTransport k L I rho,
            ∃ mass : ℝ, 0 ≤ mass ∧
              ∀ n : ℕ,
                ‖∫ z : UnitCircle, (z : ℂ) ^ n ∂T.targetMeasure‖ ≤ mass

/-- Subexponential root-growth criterion in epsilon-base form. -/
def KGRHRRSubexponential (a : ℕ → ℂ) : Prop :=
  ∀ b : ℝ, 1 < b →
    ∃ C : ℝ, 0 < C ∧
      ∀ n : ℕ, ‖a n‖ ≤ C * b ^ n

/--
At a fixed scale rho, the transported HVR measure bounds the normalized
RR coefficients by rho^(-n) times its spectral mass.
-/
theorem KGRHHVRSpectralTransport.coefficientBound
    {k L : ℕ} {I : AHVRPNTKGRHRRIntertwiner k L} {rho : ℝ}
    (T : KGRHHVRSpectralTransport k L I rho)
    (hrho : 0 < rho)
    (mass : ℝ)
    (hbound : ∀ n : ℕ,
      ‖∫ z : UnitCircle, (z : ℂ) ^ n ∂T.targetMeasure‖ ≤ mass)
    (n : ℕ) :
    ‖I.rrCoeff n‖ ≤ mass * rho⁻¹ ^ n := by
  have hpow : 0 < rho ^ n := pow_pos hrho _
  have hprod : rho ^ n * ‖I.rrCoeff n‖ ≤ mass := by
    calc
      rho ^ n * ‖I.rrCoeff n‖ =
          ‖(rho : ℂ) ^ n * I.rrCoeff n‖ := by
            simp [norm_mul, Complex.norm_real, abs_of_pos hrho]
      _ = ‖∫ z : UnitCircle, (z : ℂ) ^ n ∂T.targetMeasure‖ := by
            rw [T.transportedMomentIdentity n]
      _ ≤ mass := hbound n
  have hdiv : ‖I.rrCoeff n‖ ≤ mass / rho ^ n :=
    (le_div_iff₀ hpow).2 (by simpa [mul_comm] using hprod)
  calc
    ‖I.rrCoeff n‖ ≤ mass / rho ^ n := hdiv
    _ = mass * rho⁻¹ ^ n := by
      rw [div_eq_mul_inv, inv_pow]

/--
Universal HVR transport plus its uniform-in-depth finite-mass bound
implies subexponential growth of the normalized KGRH RR coefficients.
-/
theorem KGRHUniversalHVRTransportWithMass.rrSubexponential
    (h : KGRHUniversalHVRTransportWithMass) :
    ∀ k : ℕ, 1 ≤ k →
      ∀ L : ℕ, 2 ≤ L →
        ∃ I : AHVRPNTKGRHRRIntertwiner k L,
          KGRHRRSubexponential I.rrCoeff := by
  intro k hk L hL
  obtain ⟨I, hI⟩ := h k hk L hL
  refine ⟨I, ?_⟩
  intro b hb
  have hbpos : 0 < b := lt_trans zero_lt_one hb
  let rho : ℝ := b⁻¹
  have hrho : 0 < rho := by
    dsimp [rho]
    exact inv_pos.mpr hbpos
  have hrho_lt : rho < 1 := by
    dsimp [rho]
    exact (inv_lt_one₀ hbpos).2 hb
  obtain ⟨T, mass, hmass, hbound⟩ := hI rho hrho hrho_lt
  refine ⟨mass + 1, by linarith, ?_⟩
  intro n
  have hcoeff := T.coefficientBound hrho mass hmass hbound n
  have hpow : rho⁻¹ = b := by
    simp [rho]
  rw [hpow] at hcoeff
  calc
    ‖I.rrCoeff n‖ ≤ mass * b ^ n := hcoeff
    _ ≤ (mass + 1) * b ^ n := by
      have hbpow : 0 ≤ b ^ n := pow_nonneg hbpos.le n
      nlinarith [hmass, hbpow]

end AttackOnZetaSeriousCandidateKGRH
