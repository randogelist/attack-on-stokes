import OddZetaConditional.Zeta7PositiveEuler
import OddZetaConditional.PositiveRationalApproximation
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Actual zeta(7): Euler--Hankel conditional spine

Concrete rational Euler data, determinant roots, and an integer checker
are defined here. Four open inputs are exposed as ordinary arguments:
M: actual positive moment model;
D: moment-to-determinant variational bridge;
C: moment-to-Chebyshev trial bridge;
A: cofinal reduced-denominator admission.

The existing Euler enclosure supplies its own unconditional error bound.
The rational-separation contradiction is proved from the displayed inputs.
No research axiom or unfinished proof is declared in this module.
PREPARED_SOURCE: not yet checked on an assigned native E: worker.
-/

set_option autoImplicit false

open scoped BigOperators

namespace AttackOnZeta.Zeta7EulerHankel

/-- The established exact rational Euler lower endpoint. -/
def eulerLower (J : ℕ) : ℚ :=
  (64 / 63 : ℚ) * Zeta7PositiveEuler.positiveEulerPartial J

def pencil (J m : ℕ) (X : ℚ) :
    Matrix (Fin (m + 1)) (Fin (m + 1)) ℚ :=
  fun i j => X - eulerLower (J + i.val + j.val)

def pencilDet (J m : ℕ) (X : ℚ) : ℚ :=
  Matrix.det (pencil J m X)

def pencilSlope (J m : ℕ) : ℚ :=
  pencilDet J m 1 - pencilDet J m 0

/-- Total rational definition. The D bridge separately proves positive
slope, the root identity, and the actual positive approximation error. -/
def hankelRoot (J m : ℕ) : ℚ :=
  -(pencilDet J m 0) / pencilSlope J m

/-- Coefficients of (3 + 2 sqrt(2))^m, using only natural arithmetic. -/
def pellPair : ℕ → ℕ × ℕ
  | 0 => (1, 0)
  | n + 1 =>
      (3 * (pellPair n).1 + 4 * (pellPair n).2,
       2 * (pellPair n).1 + 3 * (pellPair n).2)

/-- The integer normalization C_m = T_m(3). Its elementary recurrence
is proved below; the polynomial trial construction is the C bridge. -/
def chebyshevInteger (m : ℕ) : ℕ :=
  (pellPair m).1

@[simp] theorem chebyshevInteger_zero : chebyshevInteger 0 = 1 := rfl
@[simp] theorem chebyshevInteger_one : chebyshevInteger 1 = 3 := rfl

theorem pellPair_first_pos (m : ℕ) : 0 < (pellPair m).1 := by
  induction m with
  | zero => norm_num [pellPair]
  | succ m ih =>
      change 0 < 3 * (pellPair m).1 + 4 * (pellPair m).2
      omega

theorem chebyshevInteger_pos (m : ℕ) : 0 < chebyshevInteger m :=
  pellPair_first_pos m

/-- Subtraction-free Chebyshev recurrence. -/
theorem chebyshevInteger_recurrence (m : ℕ) :
    chebyshevInteger (m + 2) + chebyshevInteger m =
      6 * chebyshevInteger (m + 1) := by
  change
    3 * (3 * (pellPair m).1 + 4 * (pellPair m).2) +
        4 * (2 * (pellPair m).1 + 3 * (pellPair m).2) +
        (pellPair m).1 =
      6 * (3 * (pellPair m).1 + 4 * (pellPair m).2)
  ring

def integerBudget (J m : ℕ) : ℕ :=
  63 * 2 ^ J * chebyshevInteger m ^ 2

theorem integerBudget_pos (J m : ℕ) : 0 < integerBudget J m := by
  have hC := chebyshevInteger_pos m
  unfold integerBudget
  positivity

/-- Exact test using the reduced denominator of the actual determinant root. -/
def HankelCheck (B J m : ℕ) : Prop :=
  64 * B * (hankelRoot J m).den < integerBudget J m

instance (B J m : ℕ) : Decidable (HankelCheck B J m) := by
  unfold HankelCheck
  infer_instance

def hankelCheck (B J m : ℕ) : Bool :=
  decide (HankelCheck B J m)

theorem hankelCheck_iff (B J m : ℕ) :
    hankelCheck B J m = true ↔ HankelCheck B J m := by
  simp [hankelCheck]

/-- A4: the genuinely open arithmetic admission. This definition contains
only rational determinants, reduced denominators, and integer arithmetic.
It is a sufficient condition, not an asserted irrationality equivalence. -/
def DenominatorAdmission : Prop :=
  ∀ B : ℕ, 1 ≤ B → ∃ J m : ℕ, HankelCheck B J m

noncomputable section

open MeasureTheory

def eulerError (J : ℕ) : ℝ :=
  oddZeta 3 - (eulerLower J : ℝ)

def rootError (J m : ℕ) : ℝ :=
  oddZeta 3 - (hankelRoot J m : ℝ)

def errorEnvelope (J m : ℕ) : ℝ :=
  64 / (63 * (2 : ℝ) ^ J * (chebyshevInteger m : ℝ) ^ 2)

/-- Exact connection to the already established rational evaluator. -/
theorem eulerLower_cast (J : ℕ) :
    (eulerLower J : ℝ) =
      (64 / 63 : ℝ) * (Zeta7PositiveEuler.positiveEulerPartial J : ℝ) := by
  norm_num [eulerLower]

/-- The existing Euler theorem supplies this bound without new inputs. -/
theorem eulerError_upper (J : ℕ) :
    eulerError J ≤ (64 / 63 : ℝ) / (2 : ℝ) ^ J := by
  have h := (Zeta7PositiveEuler.zeta7_positiveEuler_bounds J).2
  rw [← eulerLower_cast J] at h
  dsimp [eulerError]
  linarith only [h]

theorem eulerError_scaled_bound (J : ℕ) :
    63 * (2 : ℝ) ^ J * eulerError J ≤ 64 := by
  have hp : 0 < (2 : ℝ) ^ J := by positivity
  have h : eulerError J * (2 : ℝ) ^ J ≤ (64 / 63 : ℝ) :=
    (le_div_iff₀ hp).mp (eulerError_upper J)
  nlinarith only [h]

/-- Same t>0 coordinates as Zeta7EulerEnclosure; no unspecified measure. -/
def attenuation (t : ℝ) : ℝ :=
  (1 - Zeta7EulerEnclosure.decay t) / 2

def momentIntegrand (J : ℕ) (t : ℝ) : ℝ :=
  (64 / 63 : ℝ) * Zeta7EulerEnclosure.etaKernel t * attenuation t ^ J

def polynomialValue (m : ℕ) (a : Fin (m + 1) → ℝ) (y : ℝ) : ℝ :=
  ∑ i : Fin (m + 1), a i * y ^ i.val

def errorGram (J m : ℕ) :
    Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
  fun i j => eulerError (J + i.val + j.val)

def gramEnergy (J m : ℕ) (a : Fin (m + 1) → ℝ) : ℝ :=
  ∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
    a i * errorGram J m i j * a j

def energyIntegrand (J m : ℕ) (a : Fin (m + 1) → ℝ) (t : ℝ) : ℝ :=
  momentIntegrand J t * (polynomialValue m a (attenuation t)) ^ 2

def Normalized (m : ℕ) (a : Fin (m + 1) → ℝ) : Prop :=
  (∑ i : Fin (m + 1), a i) = 1

/-- A1: actual Euler moment and Gram model. These identified integral and
positivity facts are open formalization obligations, with a paper proof.
Every readout is tied to the concrete Euler sequence and actual oddZeta 3. -/
structure EulerMomentModel : Prop where
  moment_integrable : ∀ J : ℕ,
    Integrable (momentIntegrand J) Zeta7EulerEnclosure.positiveMeasure
  moment_readout : ∀ J : ℕ,
    eulerError J =
      ∫ t, momentIntegrand J t ∂Zeta7EulerEnclosure.positiveMeasure
  energy_integrable : ∀ (J m : ℕ) (a : Fin (m + 1) → ℝ),
    Integrable (energyIntegrand J m a) Zeta7EulerEnclosure.positiveMeasure
  energy_readout : ∀ (J m : ℕ) (a : Fin (m + 1) → ℝ),
    gramEnergy J m a =
      ∫ t, energyIntegrand J m a t ∂Zeta7EulerEnclosure.positiveMeasure
  strict_energy : ∀ (J m : ℕ) (a : Fin (m + 1) → ℝ),
    a ≠ 0 → 0 < gramEnergy J m a

/-- Actual determinant and attained variational minimum. The universal
lower-bound field and attainment together express the exact minimum. -/
structure EulerHankelVariational : Prop where
  affine : ∀ (J m : ℕ) (X : ℚ),
    pencilDet J m X = pencilDet J m 0 + pencilSlope J m * X
  slope_pos : ∀ J m : ℕ, 0 < pencilSlope J m
  error_pos : ∀ J m : ℕ, 0 < rootError J m
  lower_bound : ∀ (J m : ℕ) (a : Fin (m + 1) → ℝ),
    Normalized m a → rootError J m ≤ gramEnergy J m a
  attained : ∀ J m : ℕ, ∃ a : Fin (m + 1) → ℝ,
    Normalized m a ∧ rootError J m = gramEnergy J m a

/-- A2: finite determinant/variational construction from the actual model. -/
def MomentToDeterminantBridge : Prop :=
  EulerMomentModel → EulerHankelVariational

/-- A normalized polynomial vector with the Chebyshev energy estimate. -/
structure ChebyshevTrialModel : Prop where
  trial : ∀ J m : ℕ, ∃ a : Fin (m + 1) → ℝ,
    Normalized m a ∧
      (chebyshevInteger m : ℝ) ^ 2 * gramEnergy J m a ≤ eulerError J

/-- A3: construct the Chebyshev trial vector for the same actual moments.
Together with A2 and the existing Euler bound this yields the root bound. -/
def MomentToChebyshevBridge : Prop :=
  EulerMomentModel → ChebyshevTrialModel

/-- The affine identity and positive slope certify the chosen rational root. -/
theorem hankelRoot_is_root (D : EulerHankelVariational) (J m : ℕ) :
    pencilDet J m (hankelRoot J m) = 0 := by
  rw [D.affine J m (hankelRoot J m)]
  unfold hankelRoot
  have hs : pencilSlope J m ≠ 0 := (D.slope_pos J m).ne'
  field_simp [hs] <;> ring

def PositiveApproximation : Prop :=
  ∀ J m : ℕ, 0 < rootError J m ∧ rootError J m ≤ errorEnvelope J m

/-- Compose the variational lower bound and the polynomial trial. -/
theorem positiveApproximation_of_models
    (D : EulerHankelVariational) (C : ChebyshevTrialModel) :
    PositiveApproximation := by
  intro J m
  refine ⟨D.error_pos J m, ?_⟩
  obtain ⟨a, ha, htrial⟩ := C.trial J m
  have hmin := D.lower_bound J m a ha
  have hC : 0 < (chebyshevInteger m : ℝ) := by
    exact_mod_cast chebyshevInteger_pos m
  have hscale :
      (chebyshevInteger m : ℝ) ^ 2 * rootError J m ≤ eulerError J :=
    (mul_le_mul_of_nonneg_left hmin (sq_nonneg _)).trans htrial
  have hfactor : 0 ≤ 63 * (2 : ℝ) ^ J := by positivity
  have hscaled :
      (63 * (2 : ℝ) ^ J * (chebyshevInteger m : ℝ) ^ 2) *
        rootError J m ≤ 64 := by
    calc
      _ = (63 * (2 : ℝ) ^ J) *
          ((chebyshevInteger m : ℝ) ^ 2 * rootError J m) := by ring
      _ ≤ (63 * (2 : ℝ) ^ J) * eulerError J :=
        mul_le_mul_of_nonneg_left hscale hfactor
      _ ≤ 64 := eulerError_scaled_bound J
  have hden : 0 < 63 * (2 : ℝ) ^ J *
      (chebyshevInteger m : ℝ) ^ 2 := by positivity
  change rootError J m ≤
    64 / (63 * (2 : ℝ) ^ J * (chebyshevInteger m : ℝ) ^ 2)
  apply (le_div_iff₀ hden).2
  calc
    _ = (63 * (2 : ℝ) ^ J * (chebyshevInteger m : ℝ) ^ 2) *
        rootError J m := mul_comm _ _
    _ ≤ 64 := hscaled

/-- Conditional formal version of the identified structural theorem.
The new analytic/algebraic bridges remain explicit inputs. -/
theorem ZETA7_EULER_HANKEL_POSITIVE_APPROXIMATION
    (M : EulerMomentModel)
    (D : MomentToDeterminantBridge)
    (C : MomentToChebyshevBridge) :
    EulerHankelVariational ∧ PositiveApproximation :=
  ⟨D M, positiveApproximation_of_models (D M) (C M)⟩

/-- One successful integer check excludes every rational denominator
bounded by B. The positive approximation theorem is an explicit input. -/
theorem ZETA7_EULER_HANKEL_FINITE_DENOMINATOR_EXCLUSION
    (H : PositiveApproximation) (B J m : ℕ)
    (hcheck : HankelCheck B J m) :
    ∀ q : ℚ, q.den ≤ B → oddZeta 3 ≠ (q : ℝ) := by
  intro q hqB
  have hsmall :
      64 * q.den * (hankelRoot J m).den <
        63 * 2 ^ J * chebyshevInteger m ^ 2 := by
    exact lt_of_le_of_lt
      (Nat.mul_le_mul_right (hankelRoot J m).den
        (Nat.mul_le_mul_left 64 hqB)) hcheck
  have hbudget :=
    (PositiveRationalApproximation.envelope_budget_iff_integer
      q.den (hankelRoot J m).den J (chebyshevInteger m)
      (chebyshevInteger_pos m)).2 hsmall
  exact
    PositiveRationalApproximation.ne_rational_of_positive_gap_budget
      (oddZeta 3) q (hankelRoot J m) (errorEnvelope J m)
      (H J m).1 (H J m).2 hbudget

/-- Arithmetic closure, with positive approximation and the exact
cofinal denominator statement as ordinary hypotheses. -/
theorem ZETA7_IRRATIONAL_OF_EULER_HANKEL_DENOMINATOR_ADMISSION
    (H : PositiveApproximation) (A : DenominatorAdmission) :
    Irrational (oddZeta 3) := by
  apply PositiveRationalApproximation.irrational_of_integer_envelope_budget
    (oddZeta 3) hankelRoot chebyshevInteger chebyshevInteger_pos
    (fun J m => (H J m).1) (fun J m => (H J m).2)
  intro B hB
  obtain ⟨J, m, hcheck⟩ := A B hB
  exact ⟨J, m, hcheck⟩

/-- Full four-input spine. No hypothesis is the irrationality conclusion. -/
theorem ZETA7_EULER_HANKEL_CONDITIONAL_IRRATIONALITY
    (M : EulerMomentModel)
    (D : MomentToDeterminantBridge)
    (C : MomentToChebyshevBridge)
    (A : DenominatorAdmission) :
    Irrational (oddZeta 3) :=
  ZETA7_IRRATIONAL_OF_EULER_HANKEL_DENOMINATOR_ADMISSION
    (ZETA7_EULER_HANKEL_POSITIVE_APPROXIMATION M D C).2 A

end

end AttackOnZeta.Zeta7EulerHankel
