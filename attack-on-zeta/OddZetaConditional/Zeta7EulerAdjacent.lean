import OddZetaConditional.Zeta7EulerTailBounds
import OddZetaConditional.Zeta7EulerHankelRefinements

/-!
# Adjacent Euler--Hankel roots as exact rational error certificates

The actual positive moment model is constructed from the existing Euler
identity. Support in (0, 1/2), together with the variational bridge, gives
one-half contraction of root errors under J -> J+1. The difference of two
adjacent rational roots is therefore a certified error envelope.

This route does not require the Chebyshev trial bridge. Its remaining
inputs are the determinant/variational bridge and a sufficient cofinal
arithmetic admission for these adjacent-root certificates.
PREPARED_SOURCE: native work evidence must match the submitted revision.
-/

set_option autoImplicit false

namespace AttackOnZeta.Zeta7EulerAdjacent

open Zeta7EulerHankel Zeta7EulerMomentConstruction Zeta7EulerTailBounds

/-- Exact rational distance between neighboring J-roots of the same degree. -/
def adjacentGap (J m : ℕ) : ℚ :=
  hankelRoot (J + 1) m - hankelRoot J m

/-- A finite certificate using only actual rational determinant roots. -/
def AdjacentCheck (B J m : ℕ) : Prop :=
  (B : ℚ) * ((hankelRoot (J + 1) m).den : ℚ) * adjacentGap J m < 1

instance (B J m : ℕ) : Decidable (AdjacentCheck B J m) := by
  unfold AdjacentCheck
  infer_instance

def adjacentCheck (B J m : ℕ) : Bool :=
  decide (AdjacentCheck B J m)

theorem adjacentCheck_iff (B J m : ℕ) :
    adjacentCheck B J m = true ↔ AdjacentCheck B J m := by
  simp [adjacentCheck]

/-- An alternative sufficient arithmetic admission. No equivalence to the
original Chebyshev admission or to irrationality is asserted. -/
def AdjacentAdmission : Prop :=
  ∀ B : ℕ, 1 ≤ B → ∃ J m : ℕ, AdjacentCheck B J m

/-- A positive rational remainder profile determined by one Euler increment. -/
def incrementRemainder (J : ℕ) : ℚ :=
  2 * eulerIncrement J

noncomputable section

open MeasureTheory Set

/-- Pointwise support contraction passes to every Gram quadratic form. -/
theorem gramEnergy_half_contraction
    (M : EulerMomentModel) (J m : ℕ) (a : Fin (m + 1) → ℝ) :
    gramEnergy (J + 1) m a ≤ gramEnergy J m a / 2 := by
  have hpoint :
      (fun t => energyIntegrand (J + 1) m a t)
        ≤ᵐ[Zeta7EulerEnclosure.positiveMeasure]
          (fun t => energyIntegrand J m a t / 2) := by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t ht
    have hy := attenuation_bounds t ht
    have hnonneg : 0 ≤ energyIntegrand J m a t := by
      exact mul_nonneg (momentIntegrand_pos J t ht).le (sq_nonneg _)
    have he : energyIntegrand (J + 1) m a t =
        energyIntegrand J m a t * attenuation t := by
      simp only [energyIntegrand, momentIntegrand, pow_succ]
      ring
    rw [he]
    calc
      energyIntegrand J m a t * attenuation t ≤
          energyIntegrand J m a t * (1 / 2) :=
        mul_le_mul_of_nonneg_left hy.2.le hnonneg
      _ = energyIntegrand J m a t / 2 := by ring
  have h := integral_mono_ae
    (M.energy_integrable (J + 1) m a)
    ((M.energy_integrable J m a).div_const 2) hpoint
  rw [integral_div, ← M.energy_readout (J + 1) m a,
    ← M.energy_readout J m a] at h
  exact h

/-- An attained minimizer at J is an admissible trial vector at J+1. -/
theorem rootError_half_contraction
    (M : EulerMomentModel) (D : EulerHankelVariational) (J m : ℕ) :
    rootError (J + 1) m ≤ rootError J m / 2 := by
  obtain ⟨a, ha, heq⟩ := D.attained J m
  calc
    rootError (J + 1) m ≤ gramEnergy (J + 1) m a :=
      D.lower_bound (J + 1) m a ha
    _ ≤ gramEnergy J m a / 2 := gramEnergy_half_contraction M J m a
    _ = rootError J m / 2 := by rw [heq]

/-- The exact rational gap bounds the error at the more advanced root. -/
def AdjacentApproximation : Prop :=
  ∀ J m : ℕ, 0 < rootError (J + 1) m ∧
    rootError (J + 1) m ≤ (adjacentGap J m : ℝ)

theorem adjacentApproximation_of_models
    (M : EulerMomentModel) (D : EulerHankelVariational) :
    AdjacentApproximation := by
  intro J m
  refine ⟨D.error_pos (J + 1) m, ?_⟩
  have h := rootError_half_contraction M D J m
  simp only [rootError, adjacentGap, Rat.cast_sub] at h ⊢
  linarith only [h]

theorem adjacentGap_pos
    (H : AdjacentApproximation) (J m : ℕ) : 0 < adjacentGap J m := by
  have h : (0 : ℝ) < (adjacentGap J m : ℝ) :=
    (H J m).1.trans_le (H J m).2
  exact_mod_cast h

/-- Adjacent actual rational roots enclose the actual zeta value. -/
theorem ZETA7_ADJACENT_HANKEL_ENCLOSURE
    (D : MomentToDeterminantBridge) (J m : ℕ) :
    (hankelRoot (J + 1) m : ℝ) < oddZeta 3 ∧
      oddZeta 3 ≤ 2 * (hankelRoot (J + 1) m : ℝ) -
        (hankelRoot J m : ℝ) := by
  have H := adjacentApproximation_of_models
    ZETA7_EULER_POSITIVE_MOMENT_IDENTIFICATION
    (D ZETA7_EULER_POSITIVE_MOMENT_IDENTIFICATION)
  have h := H J m
  simp only [rootError, adjacentGap, Rat.cast_sub] at h
  constructor <;> linarith only [h.1, h.2]

theorem adjacentCheck_iff_real (B J m : ℕ) :
    AdjacentCheck B J m ↔
      (B : ℝ) * ((hankelRoot (J + 1) m).den : ℝ) *
        (adjacentGap J m : ℝ) < 1 := by
  unfold AdjacentCheck
  constructor <;> intro h <;> exact_mod_cast h

/-- One successful adjacent-root test excludes all bounded denominators. -/
theorem ZETA7_ADJACENT_FINITE_DENOMINATOR_EXCLUSION
    (H : AdjacentApproximation) (B J m : ℕ) (hc : AdjacentCheck B J m) :
    ∀ q : ℚ, q.den ≤ B → oddZeta 3 ≠ (q : ℝ) := by
  intro q hq
  have hgap : 0 ≤ (adjacentGap J m : ℝ) :=
    ((H J m).1.trans_le (H J m).2).le
  have hqR : (q.den : ℝ) ≤ (B : ℝ) := by exact_mod_cast hq
  have hfactor :
      (q.den : ℝ) * ((hankelRoot (J + 1) m).den : ℝ) ≤
        (B : ℝ) * ((hankelRoot (J + 1) m).den : ℝ) :=
    mul_le_mul_of_nonneg_right hqR (by positivity)
  have hsmall := (mul_le_mul_of_nonneg_right hfactor hgap).trans_lt
    ((adjacentCheck_iff_real B J m).1 hc)
  exact PositiveRationalApproximation.ne_rational_of_positive_gap_budget
    (oddZeta 3) q (hankelRoot (J + 1) m) (adjacentGap J m : ℝ)
    (H J m).1 (H J m).2 hsmall

theorem irrational_of_adjacent_approximation
    (H : AdjacentApproximation) (A : AdjacentAdmission) :
    Irrational (oddZeta 3) := by
  apply PositiveRationalApproximation.irrational_of_positive_rational_approximations
    (oddZeta 3) (fun J m => hankelRoot (J + 1) m)
    (fun J m => (adjacentGap J m : ℝ))
    (fun J m => (H J m).1) (fun J m => (H J m).2)
  intro B hB
  obtain ⟨J, m, hc⟩ := A B hB
  exact ⟨J, m, (adjacentCheck_iff_real B J m).1 hc⟩

/-- A two-input receiver: moment construction is supplied, and no
Chebyshev trial hypothesis is used by this adjacent-root route. -/
theorem ZETA7_EULER_ADJACENT_CONDITIONAL_IRRATIONALITY
    (D : MomentToDeterminantBridge) (A : AdjacentAdmission) :
    Irrational (oddZeta 3) :=
  irrational_of_adjacent_approximation
    (adjacentApproximation_of_models
      ZETA7_EULER_POSITIVE_MOMENT_IDENTIFICATION
      (D ZETA7_EULER_POSITIVE_MOMENT_IDENTIFICATION)) A

/-- The original selected route now receives its actual moment model. -/
theorem ZETA7_EULER_HANKEL_THREE_INPUT_IRRATIONALITY
    (D : MomentToDeterminantBridge) (C : MomentToChebyshevBridge)
    (A : DenominatorAdmission) : Irrational (oddZeta 3) :=
  ZETA7_EULER_HANKEL_CONDITIONAL_IRRATIONALITY
    ZETA7_EULER_POSITIVE_MOMENT_IDENTIFICATION D C A

/-- The new rational remainder profile is unconditional. -/
theorem incrementRemainder_bound : RationalRemainderBound incrementRemainder := by
  intro J
  have h := (eulerError_increment_bounds J).2
  simpa only [incrementRemainder, Rat.cast_mul, Rat.cast_ofNat] using h

/-- The original Chebyshev route can consume the adaptive Euler increment. -/
theorem ZETA7_EULER_INCREMENT_CONDITIONAL_IRRATIONALITY
    (D : MomentToDeterminantBridge) (C : MomentToChebyshevBridge)
    (A : RationalEnvelopeAdmission incrementRemainder) :
    Irrational (oddZeta 3) :=
  ZETA7_IRRATIONAL_OF_RATIONAL_REMAINDER_ENVELOPE
    (D ZETA7_EULER_POSITIVE_MOMENT_IDENTIFICATION)
    (C ZETA7_EULER_POSITIVE_MOMENT_IDENTIFICATION)
    incrementRemainder incrementRemainder_bound A

end

end AttackOnZeta.Zeta7EulerAdjacent
