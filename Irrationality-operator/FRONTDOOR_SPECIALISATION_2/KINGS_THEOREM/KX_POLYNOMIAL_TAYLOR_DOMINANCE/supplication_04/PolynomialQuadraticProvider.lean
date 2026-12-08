import FRONTDOOR_SPECIALISATION_2.KINGS_THEOREM.KX_POLYNOMIAL_TAYLOR_DOMINANCE.supplication_03.TaylorSmallEndpoint
import Frontdoor.DenominatorEdge
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Scoped KX03 Taylor construction. Prepared proof source; native verification pending. -/
noncomputable section

namespace NumberTheory.FrontdoorSpecialisation2.Kings

open NumberTheory.FrontdoorSpecialisation2
open NumberTheory.Frontdoor
open scoped BigOperators

/-- Actual polynomial increment and remainder, with the frozen gradient. -/
def kx03_polyDelta {b : ℕ} (P : ComplexPolynomial) (c d : FullCode b) : ℂ :=
  polynomialReadout P d - polynomialReadout P c

def kx03_polyRemainder {b : ℕ} (P : ComplexPolynomial) (c d : FullCode b) : ℂ :=
  kx03_polyDelta P c d - linearDelta (polynomialGradient P c) c d

theorem kx03_linearDelta_combination {b : ℕ} (g : DirichletLIndex →₀ ℂ)
    (c d : FullCode b) :
    linearDelta g c d = Finsupp.linearCombination ℂ
      (fun i => dirichletLSeries b 1 d i - dirichletLSeries b 1 c i) g := by
  simp only [linearDelta, Finsupp.linearCombination_apply, smul_eq_mul]

theorem kx03_linearDelta_zero {b : ℕ} (c d : FullCode b) :
    linearDelta 0 c d = 0 := by
  simp [kx03_linearDelta_combination]

theorem kx03_linearDelta_add {b : ℕ} (g h : DirichletLIndex →₀ ℂ)
    (c d : FullCode b) :
    linearDelta (g+h) c d = linearDelta g c d + linearDelta h c d := by
  simp only [kx03_linearDelta_combination, map_add]

theorem kx03_linearDelta_smul {b : ℕ} (z : ℂ) (g : DirichletLIndex →₀ ℂ)
    (c d : FullCode b) :
    linearDelta (z • g) c d = z * linearDelta g c d := by
  simp [kx03_linearDelta_combination, smul_eq_mul]

theorem kx03_linearDelta_single {b : ℕ} (i : DirichletLIndex) (z : ℂ)
    (c d : FullCode b) :
    linearDelta (Finsupp.single i z) c d =
      z * (dirichletLSeries b 1 d i - dirichletLSeries b 1 c i) := by
  simp [kx03_linearDelta_combination, Finsupp.linearCombination_single, smul_eq_mul]

theorem kx03_gradient_C {b : ℕ} (z : ℂ) (c : FullCode b) :
    polynomialGradient (MvPolynomial.C z) c = 0 := by
  apply Finsupp.ext
  intro i
  simp [polynomialGradient_apply, polynomialReadout]

theorem kx03_gradient_add {b : ℕ} (P Q : ComplexPolynomial) (c : FullCode b) :
    polynomialGradient (P+Q) c = polynomialGradient P c + polynomialGradient Q c := by
  apply Finsupp.ext
  intro i
  simp [polynomialGradient_apply, polynomialReadout]

theorem kx03_gradient_mul_X {b : ℕ} (P : ComplexPolynomial)
    (i : DirichletLIndex) (c : FullCode b) :
    polynomialGradient (P * MvPolynomial.X i) c =
      (dirichletLSeries b 1 c i) • polynomialGradient P c +
      Finsupp.single i (polynomialReadout P c) := by
  classical
  apply Finsupp.ext
  intro k
  by_cases hk : k = i
  · subst k
    simp [polynomialGradient_apply, polynomialReadout, MvPolynomial.pderiv_mul,
      Finsupp.single_apply, smul_eq_mul, mul_comm] <;> ring
  · have hki : i ≠ k := Ne.symm hk
    simp [polynomialGradient_apply, polynomialReadout, MvPolynomial.pderiv_mul,
      Finsupp.single_apply, hk, hki, smul_eq_mul, mul_comm]

theorem kx03_polyDelta_add {b : ℕ} (P Q : ComplexPolynomial) (c d : FullCode b) :
    kx03_polyDelta (P+Q) c d = kx03_polyDelta P c d + kx03_polyDelta Q c d := by
  simp only [kx03_polyDelta, polynomialReadout, map_add]
  ring

theorem kx03_polyRemainder_add {b : ℕ} (P Q : ComplexPolynomial) (c d : FullCode b) :
    kx03_polyRemainder (P+Q) c d =
      kx03_polyRemainder P c d + kx03_polyRemainder Q c d := by
  unfold kx03_polyRemainder
  rw [kx03_polyDelta_add, kx03_gradient_add, kx03_linearDelta_add]
  ring

theorem kx03_polyDelta_mul_X {b : ℕ} (P : ComplexPolynomial)
    (i : DirichletLIndex) (c d : FullCode b) :
    kx03_polyDelta (P * MvPolynomial.X i) c d =
      kx03_polyDelta P c d * dirichletLSeries b 1 c i +
      polynomialReadout P c * (dirichletLSeries b 1 d i - dirichletLSeries b 1 c i) +
      kx03_polyDelta P c d * (dirichletLSeries b 1 d i - dirichletLSeries b 1 c i) := by
  simp only [kx03_polyDelta, polynomialReadout, map_mul, MvPolynomial.eval_X]
  ring

/-- Exact product remainder: its new cross-term is a product of two
first-order displacements. No infinite-dimensional differentiability
or formal Taylor theorem is required. -/
theorem kx03_polyRemainder_mul_X {b : ℕ} (P : ComplexPolynomial)
    (i : DirichletLIndex) (c d : FullCode b) :
    kx03_polyRemainder (P * MvPolynomial.X i) c d =
      kx03_polyRemainder P c d * dirichletLSeries b 1 c i +
      kx03_polyDelta P c d * (dirichletLSeries b 1 d i - dirichletLSeries b 1 c i) := by
  unfold kx03_polyRemainder
  rw [kx03_polyDelta_mul_X, kx03_gradient_mul_X, kx03_linearDelta_add,
    kx03_linearDelta_smul, kx03_linearDelta_single]
  ring

/-- Simultaneous linear-increment and quadratic-remainder estimates,
proved by the polynomial induction principle C/add/mul_X.
Only the supplied coordinate bound is used. -/
theorem kx03_polynomial_quadratic_bound {b : ℕ} (c : FullCode b)
    (M : ℝ) (hM : 0 ≤ M)
    (hcoord : ∀ (j : ℕ) (d : FullCode b), firstDifference j c d →
      ∀ i : DirichletLIndex,
        ‖dirichletLSeries b 1 d i - dirichletLSeries b 1 c i‖ ≤ M * digitScale j c d)
    (P : ComplexPolynomial) :
    ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧
      ∀ (j : ℕ) (d : FullCode b), firstDifference j c d →
        digitScale j c d ≤ 1 →
        ‖kx03_polyDelta P c d‖ ≤ A * digitScale j c d ∧
        ‖kx03_polyRemainder P c d‖ ≤ B * (digitScale j c d)^2 := by
  classical
  refine MvPolynomial.induction_on
    (motive := fun Q : ComplexPolynomial =>
      ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧
        ∀ (j : ℕ) (d : FullCode b), firstDifference j c d →
          digitScale j c d ≤ 1 →
          ‖kx03_polyDelta Q c d‖ ≤ A * digitScale j c d ∧
          ‖kx03_polyRemainder Q c d‖ ≤ B * (digitScale j c d)^2)
    P ?_ ?_ ?_
  · intro z
    refine ⟨0, 0, le_rfl, le_rfl, ?_⟩
    intro j d _ _
    simp [kx03_polyDelta, kx03_polyRemainder, polynomialReadout,
      kx03_gradient_C, kx03_linearDelta_zero]
  · intro P Q hP hQ
    obtain ⟨A, B, hA, hB, hPB⟩ := hP
    obtain ⟨A', B', hA', hB', hQB⟩ := hQ
    refine ⟨A+A', B+B', add_nonneg hA hA', add_nonneg hB hB', ?_⟩
    intro j d hj hs
    obtain ⟨hp, hrp⟩ := hPB j d hj hs
    obtain ⟨hq, hrq⟩ := hQB j d hj hs
    constructor
    · rw [kx03_polyDelta_add]
      calc
        _ ≤ ‖kx03_polyDelta P c d‖ + ‖kx03_polyDelta Q c d‖ := norm_add_le _ _
        _ ≤ A * digitScale j c d + A' * digitScale j c d := add_le_add hp hq
        _ = _ := by ring
    · rw [kx03_polyRemainder_add]
      calc
        _ ≤ ‖kx03_polyRemainder P c d‖ + ‖kx03_polyRemainder Q c d‖ := norm_add_le _ _
        _ ≤ B * (digitScale j c d)^2 + B' * (digitScale j c d)^2 := add_le_add hrp hrq
        _ = _ := by ring
  · intro P i hP
    obtain ⟨A, B, hA, hB, hPB⟩ := hP
    let X : ℝ := ‖dirichletLSeries b 1 c i‖
    let Y : ℝ := ‖polynomialReadout P c‖
    have hX : 0 ≤ X := norm_nonneg _
    have hY : 0 ≤ Y := norm_nonneg _
    refine ⟨A*X + Y*M + A*M, B*X + A*M, by positivity, by positivity, ?_⟩
    intro j d hj hs
    let s := digitScale j c d
    let u := kx03_polyDelta P c d
    let r := kx03_polyRemainder P c d
    let v := dirichletLSeries b 1 d i - dirichletLSeries b 1 c i
    let x := dirichletLSeries b 1 c i
    let y := polynomialReadout P c
    have hs0 : 0 ≤ s :=
      div_nonneg (abs_nonneg _) (denom_cast_positive b (j+1)).le
    have hs1 : s ≤ 1 := hs
    have hs2 : s*s ≤ s := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hs1 hs0
    have hu : ‖u‖ ≤ A*s := (hPB j d hj hs).1
    have hr : ‖r‖ ≤ B*s^2 := (hPB j d hj hs).2
    have hv : ‖v‖ ≤ M*s := hcoord j d hj i
    have hux : ‖u*x‖ ≤ A*s*X := by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right hu hX
    have hyv : ‖y*v‖ ≤ Y*(M*s) := by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left hv hY
    have huv : ‖u*v‖ ≤ (A*M)*(s*s) := by
      rw [norm_mul]
      calc
        _ ≤ (A*s)*(M*s) := mul_le_mul hu hv (norm_nonneg _) (mul_nonneg hA hs0)
        _ = _ := by ring
    have huv' : ‖u*v‖ ≤ (A*M)*s :=
      huv.trans (mul_le_mul_of_nonneg_left hs2 (mul_nonneg hA hM))
    have hrx : ‖r*x‖ ≤ B*s^2*X := by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right hr hX
    constructor
    · rw [kx03_polyDelta_mul_X]
      change ‖u*x + y*v + u*v‖ ≤ (A*X + Y*M + A*M)*s
      calc
        _ ≤ ‖u*x + y*v‖ + ‖u*v‖ := norm_add_le _ _
        _ ≤ ‖u*x‖ + ‖y*v‖ + ‖u*v‖ := add_le_add_right (norm_add_le _ _) _
        _ ≤ A*s*X + Y*(M*s) + (A*M)*s :=
          add_le_add (add_le_add hux hyv) huv'
        _ = _ := by ring
    · rw [kx03_polyRemainder_mul_X]
      change ‖r*x + u*v‖ ≤ (B*X + A*M)*s^2
      calc
        _ ≤ ‖r*x‖ + ‖u*v‖ := norm_add_le _ _
        _ ≤ B*s^2*X + (A*M)*(s*s) := add_le_add hrx huv
        _ = _ := by ring

end NumberTheory.FrontdoorSpecialisation2.Kings
