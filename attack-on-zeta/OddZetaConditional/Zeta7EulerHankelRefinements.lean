import OddZetaConditional.Zeta7EulerHankel

/-!
# Euler--Hankel refinements using certified rational remainder bounds

The degree-zero determinant root is exactly the original Euler lower sum.
The variational and Chebyshev models are then separated from the coarse
geometric Euler envelope: any proved rational upper bound for the actual
Euler remainder gives a finite rational-denominator checker and a receiving
irrationality theorem. A finite-lookahead upper bound is supplied directly
from the existing unconditional Euler enclosure.

This module declares no research axiom. Every unresolved model or cofinal
arithmetic admission is an ordinary theorem argument.
PREPARED_SOURCE: static inspection only until an assigned native work check.
-/

set_option autoImplicit false

namespace AttackOnZeta.Zeta7EulerHankel

/-- At degree zero the determinant pencil is the Euler scalar itself. -/
@[simp] theorem pencilDet_zero_degree (J : ℕ) (X : ℚ) :
    pencilDet J 0 X = X - eulerLower J := by
  letI : Subsingleton (Fin (0 + 1)) := ⟨by
    intro a b
    apply Fin.ext
    have ha := a.isLt
    have hb := b.isLt
    omega⟩
  unfold pencilDet
  rw [Matrix.det_eq_elem_of_subsingleton (pencil J 0 X) 0]
  simp [pencil]

@[simp] theorem pencilSlope_zero_degree (J : ℕ) :
    pencilSlope J 0 = 1 := by
  simp only [pencilSlope, pencilDet_zero_degree]
  ring

/-- The Hankel family contains the original exact rational Euler sequence. -/
@[simp] theorem hankelRoot_zero_degree (J : ℕ) :
    hankelRoot J 0 = eulerLower J := by
  simp [hankelRoot]

/-- Rational upper bound obtained by computing K further Euler terms and
using the established geometric enclosure at that later index. -/
def lookaheadRemainder (K J : ℕ) : ℚ :=
  eulerLower (J + K) - eulerLower J +
    (64 / 63 : ℚ) / (2 : ℚ) ^ (J + K)

@[simp] theorem lookaheadRemainder_zero (J : ℕ) :
    lookaheadRemainder 0 J = (64 / 63 : ℚ) / (2 : ℚ) ^ J := by
  simp [lookaheadRemainder]

/-- Finite rational arithmetic: a certified remainder profile u supplies
the available error budget, with the same actual determinant root. -/
def RationalEnvelopeCheck (u : ℕ → ℚ) (B J m : ℕ) : Prop :=
  (B : ℚ) * ((hankelRoot J m).den : ℚ) * u J <
    (chebyshevInteger m : ℚ) ^ 2

instance (u : ℕ → ℚ) (B J m : ℕ) :
    Decidable (RationalEnvelopeCheck u B J m) := by
  unfold RationalEnvelopeCheck
  infer_instance

def rationalEnvelopeCheck (u : ℕ → ℚ) (B J m : ℕ) : Bool :=
  decide (RationalEnvelopeCheck u B J m)

theorem rationalEnvelopeCheck_iff (u : ℕ → ℚ) (B J m : ℕ) :
    rationalEnvelopeCheck u B J m = true ↔ RationalEnvelopeCheck u B J m := by
  simp [rationalEnvelopeCheck]

/-- A sufficient cofinal admission for the chosen rational remainder profile.
No necessity or equivalence with irrationality is asserted. -/
def RationalEnvelopeAdmission (u : ℕ → ℚ) : Prop :=
  ∀ B : ℕ, 1 ≤ B → ∃ J m : ℕ, RationalEnvelopeCheck u B J m

/-- Sharpening a rational upper profile preserves every successful certificate. -/
theorem rationalEnvelopeCheck_mono (u v : ℕ → ℚ)
    (huv : ∀ J : ℕ, u J ≤ v J) (B J m : ℕ)
    (hcheck : RationalEnvelopeCheck v B J m) :
    RationalEnvelopeCheck u B J m := by
  unfold RationalEnvelopeCheck at hcheck ⊢
  have hfactor : 0 ≤ (B : ℚ) * ((hankelRoot J m).den : ℚ) := by positivity
  exact
    (mul_le_mul_of_nonneg_left (huv J) hfactor).trans_lt hcheck

/-- A smaller certified profile requires no stronger cofinal arithmetic input. -/
theorem rationalEnvelopeAdmission_mono (u v : ℕ → ℚ)
    (huv : ∀ J : ℕ, u J ≤ v J) (A : RationalEnvelopeAdmission v) :
    RationalEnvelopeAdmission u := by
  intro B hB
  obtain ⟨J, m, hcheck⟩ := A B hB
  exact ⟨J, m, rationalEnvelopeCheck_mono u v huv B J m hcheck⟩

noncomputable section

@[simp] theorem rootError_zero_degree (J : ℕ) :
    rootError J 0 = eulerError J := by
  simp [rootError, eulerError]

/-- A concrete rational profile bounds the actual Euler remainder. -/
def RationalRemainderBound (u : ℕ → ℚ) : Prop :=
  ∀ J : ℕ, eulerError J ≤ (u J : ℝ)

/-- The finite-lookahead profile is certified by the already passed enclosure. -/
theorem lookaheadRemainder_bound (K : ℕ) :
    RationalRemainderBound (lookaheadRemainder K) := by
  intro J
  have h := eulerError_upper (J + K)
  have hcast :
      (lookaheadRemainder K J : ℝ) =
        (eulerLower (J + K) : ℝ) - (eulerLower J : ℝ) +
          (64 / 63 : ℝ) / (2 : ℝ) ^ (J + K) := by
    norm_num [lookaheadRemainder]
  rw [hcast]
  dsimp [eulerError] at h ⊢
  linarith only [h]

/-- The structural models deliver a bound by the exact Euler error before
any numerical or geometric envelope is chosen. -/
theorem rootError_scaled_of_models
    (D : EulerHankelVariational) (C : ChebyshevTrialModel) (J m : ℕ) :
    (chebyshevInteger m : ℝ) ^ 2 * rootError J m ≤ eulerError J := by
  obtain ⟨a, ha, htrial⟩ := C.trial J m
  exact
    (mul_le_mul_of_nonneg_left (D.lower_bound J m a ha) (sq_nonneg _)).trans
      htrial

/-- Any certified rational remainder envelope can replace the original
coarse geometric envelope, with no change to the approximant family. -/
theorem rootError_le_rational_envelope
    (D : EulerHankelVariational) (C : ChebyshevTrialModel)
    (u : ℕ → ℚ) (hu : RationalRemainderBound u) (J m : ℕ) :
    rootError J m ≤ (u J : ℝ) / (chebyshevInteger m : ℝ) ^ 2 := by
  have hC : 0 < (chebyshevInteger m : ℝ) := by
    exact_mod_cast chebyshevInteger_pos m
  have hC2 : 0 < (chebyshevInteger m : ℝ) ^ 2 := by positivity
  apply (le_div_iff₀ hC2).2
  calc
    rootError J m * (chebyshevInteger m : ℝ) ^ 2 =
        (chebyshevInteger m : ℝ) ^ 2 * rootError J m := mul_comm _ _
    _ ≤ eulerError J := rootError_scaled_of_models D C J m
    _ ≤ (u J : ℝ) := hu J

/-- Exact conversion of the rational checker to the real denominator budget. -/
theorem rationalEnvelopeCheck_iff_real (u : ℕ → ℚ) (B J m : ℕ) :
    RationalEnvelopeCheck u B J m ↔
      (B : ℝ) * ((hankelRoot J m).den : ℝ) *
        ((u J : ℝ) / (chebyshevInteger m : ℝ) ^ 2) < 1 := by
  have hC : 0 < (chebyshevInteger m : ℝ) := by
    exact_mod_cast chebyshevInteger_pos m
  have hC2 : 0 < (chebyshevInteger m : ℝ) ^ 2 := by positivity
  have he :
      (B : ℝ) * ((hankelRoot J m).den : ℝ) *
          ((u J : ℝ) / (chebyshevInteger m : ℝ) ^ 2) =
        ((B : ℝ) * ((hankelRoot J m).den : ℝ) * (u J : ℝ)) /
          (chebyshevInteger m : ℝ) ^ 2 := by ring
  unfold RationalEnvelopeCheck
  rw [he, div_lt_iff₀ hC2, one_mul]
  constructor <;> intro h <;> exact_mod_cast h

/-- One rational-envelope certificate excludes every candidate denominator
at most B. The exact Euler remainder bound and structural models are explicit. -/
theorem ZETA7_RATIONAL_ENVELOPE_FINITE_DENOMINATOR_EXCLUSION
    (D : EulerHankelVariational) (C : ChebyshevTrialModel)
    (u : ℕ → ℚ) (hu : RationalRemainderBound u) (B J m : ℕ)
    (hcheck : RationalEnvelopeCheck u B J m) :
    ∀ q : ℚ, q.den ≤ B → oddZeta 3 ≠ (q : ℝ) := by
  intro q hqB
  have hupper := rootError_le_rational_envelope D C u hu J m
  have hu0 : 0 ≤ (u J : ℝ) / (chebyshevInteger m : ℝ) ^ 2 :=
    le_of_lt ((D.error_pos J m).trans_le hupper)
  have hqBR : (q.den : ℝ) ≤ (B : ℝ) := by exact_mod_cast hqB
  have hfactor :
      (q.den : ℝ) * ((hankelRoot J m).den : ℝ) ≤
        (B : ℝ) * ((hankelRoot J m).den : ℝ) :=
    mul_le_mul_of_nonneg_right hqBR (by positivity)
  have hsmall :
      (q.den : ℝ) * ((hankelRoot J m).den : ℝ) *
          ((u J : ℝ) / (chebyshevInteger m : ℝ) ^ 2) < 1 :=
    (mul_le_mul_of_nonneg_right hfactor hu0).trans_lt
      ((rationalEnvelopeCheck_iff_real u B J m).1 hcheck)
  exact
    PositiveRationalApproximation.ne_rational_of_positive_gap_budget
      (oddZeta 3) q (hankelRoot J m)
      ((u J : ℝ) / (chebyshevInteger m : ℝ) ^ 2)
      (D.error_pos J m) hupper hsmall

/-- Cofinal arithmetic for any certified rational remainder profile closes
the receiving implication. The profile can use sharper identities locally. -/
theorem ZETA7_IRRATIONAL_OF_RATIONAL_REMAINDER_ENVELOPE
    (D : EulerHankelVariational) (C : ChebyshevTrialModel)
    (u : ℕ → ℚ) (hu : RationalRemainderBound u)
    (A : RationalEnvelopeAdmission u) :
    Irrational (oddZeta 3) := by
  apply PositiveRationalApproximation.irrational_of_positive_rational_approximations
    (oddZeta 3) hankelRoot
    (fun J m => (u J : ℝ) / (chebyshevInteger m : ℝ) ^ 2)
    (fun J m => D.error_pos J m)
    (fun J m => rootError_le_rational_envelope D C u hu J m)
  intro B hB
  obtain ⟨J, m, hcheck⟩ := A B hB
  exact ⟨J, m, (rationalEnvelopeCheck_iff_real u B J m).1 hcheck⟩

end

end AttackOnZeta.Zeta7EulerHankel
