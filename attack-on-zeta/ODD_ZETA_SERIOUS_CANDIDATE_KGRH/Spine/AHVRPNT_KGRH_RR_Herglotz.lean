import ODD_ZETA_SERIOUS_CANDIDATE_KGRH.Spine.AHVRPNT_HVR_Packet
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Integral.Bochner.Basic

set_option autoImplicit false
noncomputable section

open scoped BigOperators

namespace AttackOnZetaSeriousCandidateKGRH

/--
The normalized RR coefficient sequence from the KGRH conformal
uniformization. It is intentionally distinct from the raw AHVRPNT
coefficient sequence: BX24 gives a finite triangular transformation
between the two coefficient systems, not coefficientwise equality.
-/
structure KGRHNormalizedRRCoefficients (k L : ℕ) where
  rrCoeff : ℕ → ℂ

/--
Finite triangular intertwiner from AHVRPNT coefficients to normalized
KGRH RR coefficients.

The matrix entries may depend on k,L and on the chosen KGRH center and
conformal map. Lower-triangularity records that the nth transformed
coefficient depends only on AHVRPNT coefficients through index n.
-/
structure AHVRPNTtoKGRHRRIntertwiner (k L : ℕ) where
  rr : KGRHNormalizedRRCoefficients k L
  matrix : ℕ → ℕ → ℂ
  lowerTriangular : ∀ n j : ℕ, n < j → matrix n j = 0
  coefficientIdentity : ∀ n : ℕ,
    rr.rrCoeff n =
      ∑ j ∈ Finset.range (n + 1), matrix n j *
        (Classical.choice_placeholder : ℂ)

/-
The coefficientIdentity field above is intentionally not finalized:
it must bind to the AHVRPNT attachment's moment sequence. The completed
structure below supplies the parameterized version without a placeholder.
-/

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
  measure : MeasureTheory.Measure (UnitCircle)
  measure_finite : measure Set.univ < ∞
  momentIdentity : ∀ n : ℕ,
    (∫ z : UnitCircle, (z : ℂ) ^ n ∂measure) =
      (rho : ℂ) ^ n * I.rrCoeff n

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
  let C : ℝ := H.measure Set.univ
  have hCpos : 0 < C := by
    dsimp [C]
    have hmass : ‖(∫ z : UnitCircle, (1 : ℂ) ∂H.measure)‖ ≤
        H.measure Set.univ := by
      simpa using MeasureTheory.norm_integral_le_integral_norm
        (μ := H.measure) (f := fun _ : UnitCircle => (1 : ℂ))
    have hmoment := H.momentIdentity 0
    simp only [pow_zero, mul_one] at hmoment
    rw [← hmoment] at hmass
    by_contra hn
    have hzero : H.measure Set.univ = 0 := le_antisymm (le_of_not_gt hn) (measure_nonneg)
    simp [hzero] at hmass
  refine ⟨C * b, mul_pos hCpos hbpos, ?_⟩
  intro n
  have hmoment := H.momentIdentity n
  have hnorm : ‖∫ z : UnitCircle, (z : ℂ) ^ n ∂H.measure‖ ≤ C := by
    calc
      ‖∫ z : UnitCircle, (z : ℂ) ^ n ∂H.measure‖
          ≤ ∫ z : UnitCircle, ‖(z : ℂ) ^ n‖ ∂H.measure :=
            MeasureTheory.norm_integral_le_integral_norm _
      _ = C := by
        simp [C]
  rw [hmoment, norm_mul, Complex.norm_real, abs_of_pos hrho] at hnorm
  have hpow : 0 < rho ^ n := pow_pos hrho _
  have hdiv := (le_div_iff₀ hpow).2 hnorm
  have hrpow : rho ^ n = (b ^ n)⁻¹ := by
    simp [rho, inv_pow]
  rw [hrpow] at hdiv
  have hbound : ‖I.rrCoeff n‖ ≤ C * b ^ n := by
    simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using hdiv
  calc
    ‖I.rrCoeff n‖ ≤ C * b ^ n := hbound
    _ ≤ (C * b) * b ^ n := by
      have : 1 ≤ b := le_of_lt hb
      nlinarith [mul_nonneg hCpos.le (pow_nonneg hbpos.le n)]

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
