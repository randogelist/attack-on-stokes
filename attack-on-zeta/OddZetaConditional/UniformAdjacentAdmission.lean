import OddZetaConditional
import OddZetaConditional.PositiveRationalApproximation

/-!
# Uniform adjacent certificates for positive rational approximations

PREPARED_SOURCE: static inspection only; this module has not been executed.
Import signatures were read at attack-on-stokes commit
6fc1f88596335383180a6a02d06c9a41c681fcca.

The rational family is an explicit parameter. Positivity, half-contraction,
and the cofinal arithmetic admission are ordinary hypotheses. This module
does not identify the family with the Euler--Hankel roots or construct any
AHVRPNT provider. Both admissions use the denominator of the NEXT root.
No research axiom or omitted proof is introduced.
-/

set_option autoImplicit false

noncomputable section

namespace AttackOnZeta.UniformAdjacentAdmission

def rootError (alpha : ℝ) (r : ℕ → ℕ → ℚ) (J m : ℕ) : ℝ :=
  alpha - (r J m : ℝ)

def adjacentGap (r : ℕ → ℕ → ℚ) (J m : ℕ) : ℚ :=
  r (J + 1) m - r J m

def PositiveErrors (alpha : ℝ) (r : ℕ → ℕ → ℚ) : Prop :=
  ∀ J m : ℕ, 0 < rootError alpha r J m

def HalfContraction (alpha : ℝ) (r : ℕ → ℕ → ℚ) : Prop :=
  ∀ J m : ℕ, rootError alpha r (J + 1) m ≤ rootError alpha r J m / 2

theorem adjacentGap_eq_error_sub_next
    (alpha : ℝ) (r : ℕ → ℕ → ℚ) (J m : ℕ) :
    (adjacentGap r J m : ℝ) =
      rootError alpha r J m - rootError alpha r (J + 1) m := by
  simp only [adjacentGap, rootError, Rat.cast_sub]
  ring

theorem adjacent_next_error_bounds
    (alpha : ℝ) (r : ℕ → ℕ → ℚ)
    (hpos : PositiveErrors alpha r) (hhalf : HalfContraction alpha r)
    (J m : ℕ) :
    0 < rootError alpha r (J + 1) m ∧
      rootError alpha r (J + 1) m ≤ (adjacentGap r J m : ℝ) := by
  refine ⟨hpos (J + 1) m, ?_⟩
  have he := adjacentGap_eq_error_sub_next alpha r J m
  have hc := hhalf J m
  linarith only [he, hc]

theorem adjacent_previous_error_bounds
    (alpha : ℝ) (r : ℕ → ℕ → ℚ)
    (hpos : PositiveErrors alpha r) (hhalf : HalfContraction alpha r)
    (J m : ℕ) :
    rootError alpha r J m / 2 ≤ (adjacentGap r J m : ℝ) ∧
      (adjacentGap r J m : ℝ) ≤ rootError alpha r J m := by
  have he := adjacentGap_eq_error_sub_next alpha r J m
  have hc := hhalf J m
  have hp := hpos (J + 1) m
  constructor <;> linarith only [he, hc, hp]

/-- A finite rational certificate, using the reduced denominator of the
advanced root whose error is enclosed by the adjacent gap. -/
def AdjacentCheck (r : ℕ → ℕ → ℚ) (B J m : ℕ) : Prop :=
  (B : ℚ) * ((r (J + 1) m).den : ℚ) * adjacentGap r J m < 1

instance (r : ℕ → ℕ → ℚ) (B J m : ℕ) :
    Decidable (AdjacentCheck r B J m) := by
  unfold AdjacentCheck
  infer_instance

theorem adjacentCheck_iff_real (r : ℕ → ℕ → ℚ) (B J m : ℕ) :
    AdjacentCheck r B J m ↔
      (B : ℝ) * ((r (J + 1) m).den : ℝ) *
        (adjacentGap r J m : ℝ) < 1 := by
  unfold AdjacentCheck
  constructor <;> intro h <;> exact_mod_cast h

def AdjacentAdmission (r : ℕ → ℕ → ℚ) : Prop :=
  ∀ B : ℕ, 1 ≤ B → ∃ J m : ℕ, AdjacentCheck r B J m

/-- The previous error is paired with the SAME advanced denominator.
No assertion comparing adjacent reduced denominators is required. -/
def PreviousErrorAdmission (alpha : ℝ) (r : ℕ → ℕ → ℚ) : Prop :=
  ∀ B : ℕ, 1 ≤ B → ∃ J m : ℕ,
    (B : ℝ) * ((r (J + 1) m).den : ℝ) * rootError alpha r J m < 1

theorem adjacentAdmission_of_previousErrorAdmission
    (alpha : ℝ) (r : ℕ → ℕ → ℚ)
    (hpos : PositiveErrors alpha r) (hhalf : HalfContraction alpha r)
    (h : PreviousErrorAdmission alpha r) : AdjacentAdmission r := by
  intro B hB
  obtain ⟨J, m, hsmall⟩ := h B hB
  have hbound := (adjacent_previous_error_bounds alpha r hpos hhalf J m).2
  have hfactor : 0 ≤ (B : ℝ) * ((r (J + 1) m).den : ℝ) := by positivity
  have hmul := mul_le_mul_of_nonneg_left hbound hfactor
  exact ⟨J, m, (adjacentCheck_iff_real r B J m).2 (hmul.trans_lt hsmall)⟩

theorem previousErrorAdmission_of_adjacentAdmission
    (alpha : ℝ) (r : ℕ → ℕ → ℚ)
    (hpos : PositiveErrors alpha r) (hhalf : HalfContraction alpha r)
    (h : AdjacentAdmission r) : PreviousErrorAdmission alpha r := by
  intro B hB
  obtain ⟨J, m, hcheck⟩ := h (2 * B) (by omega)
  have hsmall :
      (2 * (B : ℝ)) * ((r (J + 1) m).den : ℝ) *
        (adjacentGap r J m : ℝ) < 1 := by
    simpa only [Nat.cast_mul, Nat.cast_ofNat] using
      (adjacentCheck_iff_real r (2 * B) J m).1 hcheck
  have hbound : rootError alpha r J m ≤ 2 * (adjacentGap r J m : ℝ) := by
    have hb := (adjacent_previous_error_bounds alpha r hpos hhalf J m).1
    linarith only [hb]
  have hfactor : 0 ≤ (B : ℝ) * ((r (J + 1) m).den : ℝ) := by positivity
  refine ⟨J, m, ?_⟩
  calc
    (B : ℝ) * ((r (J + 1) m).den : ℝ) * rootError alpha r J m ≤
        (B : ℝ) * ((r (J + 1) m).den : ℝ) *
          (2 * (adjacentGap r J m : ℝ)) :=
      mul_le_mul_of_nonneg_left hbound hfactor
    _ = (2 * (B : ℝ)) * ((r (J + 1) m).den : ℝ) *
        (adjacentGap r J m : ℝ) := by ring
    _ < 1 := hsmall

theorem ADJACENT_ADMISSION_IFF_PREVIOUS_ERROR_ADMISSION
    (alpha : ℝ) (r : ℕ → ℕ → ℚ)
    (hpos : PositiveErrors alpha r) (hhalf : HalfContraction alpha r) :
    AdjacentAdmission r ↔ PreviousErrorAdmission alpha r :=
  ⟨previousErrorAdmission_of_adjacentAdmission alpha r hpos hhalf,
    adjacentAdmission_of_previousErrorAdmission alpha r hpos hhalf⟩

theorem irrational_of_adjacent_admission
    (alpha : ℝ) (r : ℕ → ℕ → ℚ)
    (hpos : PositiveErrors alpha r) (hhalf : HalfContraction alpha r)
    (hbudget : AdjacentAdmission r) : Irrational alpha := by
  apply PositiveRationalApproximation.irrational_of_positive_rational_approximations
    alpha (fun J m => r (J + 1) m)
    (fun J m => (adjacentGap r J m : ℝ))
    (fun J m => (adjacent_next_error_bounds alpha r hpos hhalf J m).1)
    (fun J m => (adjacent_next_error_bounds alpha r hpos hhalf J m).2)
  intro B hB
  obtain ⟨J, m, hc⟩ := hbudget B hB
  exact ⟨J, m, (adjacentCheck_iff_real r B J m).1 hc⟩

/-- A family-level receiver for the actual odd zeta values. Every
structural and arithmetic provider remains an explicit argument. -/
theorem ALL_ODD_ZETA_IRRATIONAL_OF_UNIFORM_ADJACENT_ADMISSION
    (r : ℕ → ℕ → ℕ → ℚ)
    (hpos : ∀ k : ℕ, 1 ≤ k → PositiveErrors (oddZeta k) (r k))
    (hhalf : ∀ k : ℕ, 1 ≤ k → HalfContraction (oddZeta k) (r k))
    (hbudget : ∀ k : ℕ, 1 ≤ k → AdjacentAdmission (r k)) :
    ∀ k : ℕ, 1 ≤ k → Irrational (oddZeta k) := by
  intro k hk
  exact irrational_of_adjacent_admission
    (oddZeta k) (r k) (hpos k hk) (hhalf k hk) (hbudget k hk)

end AttackOnZeta.UniformAdjacentAdmission
