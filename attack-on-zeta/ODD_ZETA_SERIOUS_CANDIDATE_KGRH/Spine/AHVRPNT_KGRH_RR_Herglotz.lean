import ODD_ZETA_SERIOUS_CANDIDATE_KGRH.Spine.AHVRPNT_HVR_Packet
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Integral.Bochner.Basic

set_option autoImplicit false
noncomputable section

open scoped BigOperators

namespace AttackOnZetaSeriousCandidateKGRH

/-- Complex unit circle, used as the Herglotz spectral space. -/
abbrev UnitCircle := {z : ℂ // ‖z‖ = 1}

/-- Correct parameterized AHVRPNT-to-RR triangular intertwiner. -/
structure AHVRPNTKGRHRRIntertwiner (k L : ℕ) where
  ahvrpnt : AHVRPNTKGRHAttachmentSlice k L
  rrCoeff : ℕ → ℂ
  matrix : ℕ → ℕ → ℂ
  lowerTriangular : ∀ n j : ℕ, n < j → matrix n j = 0
  coefficientIdentity : ∀ n : ℕ,
    rrCoeff n =
      ∑ j ∈ Finset.range (n + 1), matrix n j * ahvrpnt.moment j

/--
A scale-wise Herglotz measure for the normalized RR coefficients.
The moments are rho^n times rrCoeff n, not the untransformed AHVRPNT
coefficients. This is the correct location for the KGRH BX25 criterion.
-/
structure KGRHRRScaleHerglotz (k L : ℕ)
    (I : AHVRPNTKGRHRRIntertwiner k L) (rho : ℝ) where
  rho_pos : 0 < rho
  rho_lt_one : rho < 1
  measure : MeasureTheory.Measure UnitCircle
  mass : ℝ
  mass_nonneg : 0 ≤ mass
  momentIdentity : ∀ n : ℕ,
    (∫ z : UnitCircle, (z : ℂ) ^ n ∂measure) =
      (rho : ℂ) ^ n * I.rrCoeff n
  momentBound : ∀ n : ℕ,
    ‖∫ z : UnitCircle, (z : ℂ) ^ n ∂measure‖ ≤ mass

/-- All-scale Herglotz admission for the normalized KGRH RR sequence. -/
def KGRHAllScaleRRHerglotz (k L : ℕ)
    (I : AHVRPNTKGRHRRIntertwiner k L) : Prop :=
  ∀ rho : ℝ, 0 < rho → rho < 1 →
    Nonempty (KGRHRRScaleHerglotz k L I rho)

/-- Subexponential root-growth criterion in epsilon-base form. -/
def KGRHRRSubexponential (a : ℕ → ℂ) : Prop :=
  ∀ b : ℝ, 1 < b →
    ∃ C : ℝ, 0 < C ∧
      ∀ n : ℕ, ‖a n‖ ≤ C * b ^ n

/--
A finite positive measure has bounded Fourier moments by its total mass.
This transfers the Herglotz representation to a scale-dependent bound
on the normalized RR coefficients.
-/
theorem KGRRAllScaleRRHerglotz.rrSubexponential
    {k L : ℕ} {I : AHVRPNTKGRHRRIntertwiner k L}
    (h : KGRHAllScaleRRHerglotz k L I) :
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
  let C : ℝ := H.mass + 1
  have hCpos : 0 < C := by
    dsimp [C]
    linarith [H.mass_nonneg]
  refine ⟨C, hCpos, ?_⟩
  intro n
  have hnorm : ‖(rho : ℂ) ^ n * I.rrCoeff n‖ ≤ H.mass := by
    calc
      ‖(rho : ℂ) ^ n * I.rrCoeff n‖ =
          ‖∫ z : UnitCircle, (z : ℂ) ^ n ∂H.measure‖ := by
            rw [H.momentIdentity n]
      _ ≤ H.mass := H.momentBound n
  have hscaled : rho ^ n * ‖I.rrCoeff n‖ ≤ H.mass := by
    simpa [norm_mul, Complex.norm_real, abs_of_pos hrho] using hnorm
  have hpow : 0 < rho ^ n := pow_pos hrho _
  have hdiv : ‖I.rrCoeff n‖ ≤ H.mass / rho ^ n :=
    (le_div_iff₀ hpow).2 (by simpa [mul_comm] using hscaled)
  have hrpow : rho ^ n = (b ^ n)⁻¹ := by
    simp [rho, inv_pow]
  rw [hrpow] at hdiv
  have hbound : ‖I.rrCoeff n‖ ≤ H.mass * b ^ n := by
    simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using hdiv
  calc
    ‖I.rrCoeff n‖ ≤ H.mass * b ^ n := hbound
    _ ≤ (H.mass + 1) * b ^ n := by
      have hbpow : 0 ≤ b ^ n := pow_nonneg hbpos.le n
      nlinarith [H.mass_nonneg, hbpow]

/--
The Herglotz-to-growth implication is now on the correct normalized RR
coefficients. The remaining cross-family obligation is the finite
triangular coefficient intertwiner and its uniform-in-(k,L) HVR source.
-/
def KGRHUniversalRRHerglotzAdmission : Prop :=
  ∀ k : ℕ, 1 ≤ k →
    ∀ L : ℕ, 2 ≤ L →
      ∃ I : AHVRPNTKGRHRRIntertwiner k L,
        KGRHAllScaleRRHerglotz k L I

end AttackOnZetaSeriousCandidateKGRH
