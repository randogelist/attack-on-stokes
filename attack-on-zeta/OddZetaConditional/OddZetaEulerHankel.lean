import OddZetaConditional.Zeta7EulerHankel

/-!
# Canonical rational Euler--Hankel family for odd weights

PREPARED_SOURCE: static inspection only; this module has not been executed.
The reused rational recurrence and seventh-zeta definitions were read at
attack-on-stokes commit 723b50b4f451cf3553de632146e42db9805cc158.

The weight is 2*k+1. The final index n is a degree index, so every pencil
has dimension n+1. The family is defined for all natural indices by total
rational arithmetic; the intended odd-zeta range is k >= 1.

The raw finite Euler formula and exact k=3 specialization are proved here.
No analytic provider, conjecture, nonzero-slope assertion, or irrationality
claim is introduced. In particular, the total determinant quotient is a
canonical rational definition; its general root and approximation
properties belong to the separate structural construction.
-/

set_option autoImplicit false

open scoped BigOperators

namespace AttackOnZeta.OddZetaEulerHankel

/-- Exact eta-to-zeta normalization for weight 2*k+1. -/
def normalization (k : ℕ) : ℚ :=
  (2 : ℚ) ^ (2 * k) / ((2 : ℚ) ^ (2 * k) - 1)

/-- Canonical rational Euler sum using the existing general harmonic recurrence. -/
def positiveEulerPartial (k J : ℕ) : ℚ :=
  (Finset.range J).sum (fun j =>
    Zeta7PositiveEuler.harmonic (2 * k) (j + 1) /
      (((j + 1 : ℕ) : ℚ) * (2 : ℚ) ^ (j + 1)))

def eulerLower (k J : ℕ) : ℚ :=
  normalization k * positiveEulerPartial k J

def pencil (k J n : ℕ) (X : ℚ) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℚ :=
  fun i j => X - eulerLower k (J + i.val + j.val)

def pencilDet (k J n : ℕ) (X : ℚ) : ℚ :=
  Matrix.det (pencil k J n X)

def pencilSlope (k J n : ℕ) : ℚ :=
  pencilDet k J n 1 - pencilDet k J n 0

/-- Total rational determinant quotient for the fixed canonical family. -/
def hankelRoot (k J n : ℕ) : ℚ :=
  -(pencilDet k J n 0) / pencilSlope k J n

/-- Existing general inverse-power differences give exactly these Euler terms. -/
theorem positiveEulerPartial_eq_inverseDifference (k J : ℕ) :
    positiveEulerPartial k J =
      (Finset.range J).sum (fun j =>
        Zeta7PositiveEuler.inverseDifference (2 * k + 1) j /
          (2 : ℚ) ^ (j + 1)) := by
  unfold positiveEulerPartial
  apply Finset.sum_congr rfl
  intro j _
  rw [Zeta7PositiveEuler.inverseDifference_eq_harmonic_div (2 * k) j, div_div]

/-- Literal finite Euler formula, without a zeta value or an analytic provider. -/
theorem eulerLower_eq_raw_euler_sum (k J : ℕ) :
    eulerLower k J =
      ((2 : ℚ) ^ (2 * k) / ((2 : ℚ) ^ (2 * k) - 1)) *
        (Finset.range J).sum (fun j =>
          ((Finset.range (j + 1)).sum (fun r =>
            (-1 : ℚ) ^ r * (Nat.choose j r : ℚ) /
              (((r + 1 : ℕ) : ℚ) ^ (2 * k + 1)))) /
            (2 : ℚ) ^ (j + 1)) := by
  simp only [eulerLower, normalization, positiveEulerPartial_eq_inverseDifference,
    Zeta7PositiveEuler.inverseDifference]

@[simp] theorem normalization_three : normalization 3 = (64 / 63 : ℚ) := by
  norm_num [normalization]

@[simp] theorem positiveEulerPartial_three (J : ℕ) :
    positiveEulerPartial 3 J = Zeta7PositiveEuler.positiveEulerPartial J := rfl

@[simp] theorem eulerLower_three (J : ℕ) :
    eulerLower 3 J = Zeta7EulerHankel.eulerLower J := by
  simp only [eulerLower, normalization_three, positiveEulerPartial_three,
    Zeta7EulerHankel.eulerLower]

@[simp] theorem pencil_three (J n : ℕ) (X : ℚ) :
    pencil 3 J n X = Zeta7EulerHankel.pencil J n X := by
  funext i j
  simp only [pencil, Zeta7EulerHankel.pencil, eulerLower_three]

@[simp] theorem pencilDet_three (J n : ℕ) (X : ℚ) :
    pencilDet 3 J n X = Zeta7EulerHankel.pencilDet J n X := by
  simp only [pencilDet, Zeta7EulerHankel.pencilDet, pencil_three]

@[simp] theorem pencilSlope_three (J n : ℕ) :
    pencilSlope 3 J n = Zeta7EulerHankel.pencilSlope J n := by
  simp only [pencilSlope, Zeta7EulerHankel.pencilSlope, pencilDet_three]

@[simp] theorem hankelRoot_three_apply (J n : ℕ) :
    hankelRoot 3 J n = Zeta7EulerHankel.hankelRoot J n := by
  simp only [hankelRoot, Zeta7EulerHankel.hankelRoot, pencilDet_three,
    pencilSlope_three]

/-- Function-level equality for direct reuse of the actual seventh-zeta providers. -/
@[simp] theorem hankelRoot_three : hankelRoot 3 = Zeta7EulerHankel.hankelRoot := by
  funext J n
  exact hankelRoot_three_apply J n

end AttackOnZeta.OddZetaEulerHankel
