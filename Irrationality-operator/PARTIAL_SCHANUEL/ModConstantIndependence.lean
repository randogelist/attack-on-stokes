import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.RingTheory.AlgebraicIndependent.Basic

noncomputable section

namespace NumberTheory.FrontdoorSpecialisation2.PartialSchanuel

/-- The affine linear polynomial encoding a rational relation modulo a
constant. -/
def rationalAffineRelation {n : ℕ} (q : Fin n → ℚ) (c : ℂ) :
    MvPolynomial (Fin n) ℂ :=
  (∑ i, MvPolynomial.C (q i : ℂ) * MvPolynomial.X i) -
    MvPolynomial.C c

/-- A nonzero rational coefficient vector gives a nonzero affine relation
polynomial, independently of its constant term. -/
theorem rationalAffineRelation_ne_zero {n : ℕ} (q : Fin n → ℚ)
    (hq : q ≠ 0) (c : ℂ) : rationalAffineRelation q c ≠ 0 := by
  classical
  have hq' : ∃ i, q i ≠ 0 := by
    by_contra h
    push_neg at h
    apply hq
    funext i
    exact h i
  obtain ⟨i, hi⟩ := hq'
  intro hP
  have hcoeff := congrArg (MvPolynomial.coeff (Finsupp.single i 1)) hP
  have hqi : (rationalAffineRelation q c).coeff (Finsupp.single i 1) = (q i : ℂ) := by
    simp [rationalAffineRelation, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X, hi]
  rw [hqi] at hcoeff
  have hqi0 : (q i : ℂ) = 0 := by simpa using hcoeff
  exact hi (by exact_mod_cast hqi0)

/-- Algebraic independence over ℂ implies rational linear independence
modulo the constant field ℂ. -/
theorem algebraicIndependent_qLinearIndependent_mod_constants
    {K : Type*} [Field K] [Algebra ℂ K] {n : ℕ}
    (x : Fin n → K) (hAI : AlgebraicIndependent ℂ x) :
    ∀ q : Fin n → ℚ,
      (∑ i, (q i : ℂ) • x i) ∈ Set.range (algebraMap ℂ K) → q = 0 := by
  intro q hsum
  by_contra hq
  obtain ⟨c, hc⟩ := hsum
  let P := rationalAffineRelation q c
  have hEval : MvPolynomial.aeval x P = 0 := by
    simp [P, rationalAffineRelation, map_sub, map_sum, map_mul,
      MvPolynomial.aeval_C, MvPolynomial.aeval_X, ← Algebra.smul_def, hc]
  have hP0 := hAI.eq_zero_of_aeval_eq_zero P hEval
  exact rationalAffineRelation_ne_zero q hq c hP0

end NumberTheory.FrontdoorSpecialisation2.PartialSchanuel

end