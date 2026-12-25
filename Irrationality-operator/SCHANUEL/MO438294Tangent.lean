import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Tactic

/-!
Native algebraic core of MO-438294 R2.
The exponential tangent E = ∂X + α Y ∂Y is implemented on K[X][Y].
Every nonzero polynomial dividing its E-image is a single constant
monomial in Y. No Schanuel, π, or transcendence assumption is imported.
-/
namespace MO438294Tangent
open Polynomial
noncomputable section

variable {K : Type*} [Field K] [CharZero K]

/-- Leading-degree obstruction, including nonzero constant p. -/
theorem derivative_eq_mul_only_zero {p q : Polynomial K}
    (hp : p ≠ 0) (h : p.derivative = q * p) : q = 0 := by
  by_contra hq
  have hD : p.derivative ≠ 0 := by rw [h]; exact mul_ne_zero hq hp
  have hlt := Polynomial.natDegree_derivative_lt ((Polynomial.derivative_ne_zero).mp hD)
  have hmul := Polynomial.natDegree_mul' (p := q) (q := p)
    (mul_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hq)
      (Polynomial.leadingCoeff_ne_zero.mpr hp))
  rw [h, hmul] at hlt
  omega

theorem scalar_step_nonzero {p : Polynomial K} {c : K}
    (hp : p ≠ 0) (hc : c ≠ 0) :
    p.derivative + Polynomial.C c * p ≠ 0 := by
  intro h
  have he : p.derivative = Polynomial.C (-c) * p := by
    rw [map_neg, neg_mul]
    exact eq_neg_of_add_eq_zero_left h
  have hz := derivative_eq_mul_only_zero hp he
  have : -c = 0 := by
    simpa using congrArg (fun q : Polynomial K => q.coeff 0) hz
  exact hc (neg_eq_zero.mp this)

/-- Coefficientwise realization of ∂X+αY∂Y. Inner variable is X. -/
def expTangent (α : K) (P : Polynomial (Polynomial K)) :
    Polynomial (Polynomial K) :=
  P.sum fun j p => Polynomial.monomial j
    (p.derivative + Polynomial.C (α * (j : K)) * p)

theorem coeff_expTangent (α : K) (P : Polynomial (Polynomial K)) (j : ℕ) :
    (expTangent α P).coeff j =
      (P.coeff j).derivative + Polynomial.C (α * (j : K)) * P.coeff j := by
  classical
  unfold expTangent
  simp only [Polynomial.coeff_sum, Polynomial.coeff_monomial]
  rw [Polynomial.sum, Finset.sum_eq_single j]
  · simp
  · intro b _ hb
    simp [hb]
  · intro hj
    have hz : P.coeff j = 0 := by
      by_contra hn
      exact hj (Polynomial.mem_support_iff.mpr hn)
    simp [hz]

theorem expTangent_natDegree_le (α : K) (P : Polynomial (Polynomial K)) :
    (expTangent α P).natDegree ≤ P.natDegree := by
  by_contra! h
  have h0 := Polynomial.coeff_eq_zero_of_natDegree_lt h
  have he : (expTangent α P).coeff (expTangent α P).natDegree = 0 := by
    rw [coeff_expTangent, h0]
    simp
  have hz : expTangent α P = 0 := by
    by_contra hn
    exact (Polynomial.leadingCoeff_ne_zero.mpr hn) (by
      simpa only [Polynomial.leadingCoeff] using he)
  simp [hz] at h

/-- An eigen-polynomial coefficient must be constant, with the unique
possible eigenvalue α*j. The multiplier q may initially be arbitrary. -/
theorem eigen_coefficient {α : K} {P : Polynomial (Polynomial K)}
    {q : Polynomial K} (h : expTangent α P = Polynomial.C q * P)
    {j : ℕ} (hj : P.coeff j ≠ 0) :
    q = Polynomial.C (α * (j : K)) ∧
      P.coeff j = Polynomial.C ((P.coeff j).coeff 0) := by
  have he := congrArg (fun R : Polynomial (Polynomial K) => R.coeff j) h
  rw [coeff_expTangent, Polynomial.coeff_C_mul] at he
  have hd : (P.coeff j).derivative =
      (q - Polynomial.C (α * (j : K))) * P.coeff j := by
    rw [sub_mul]
    exact eq_sub_of_add_eq he
  have hq := sub_eq_zero.mp (derivative_eq_mul_only_zero hj hd)
  have hder : (P.coeff j).derivative = 0 := by rw [hd, hq, sub_self, zero_mul]
  exact ⟨hq, Polynomial.eq_C_of_derivative_eq_zero hder⟩

/-- Native obstruction: any nonzero divisor of its exponential tangent
is a single monomial with a constant-field coefficient. -/
theorem dvd_expTangent_only_monomial {α : K} (hα : α ≠ 0)
    {P : Polynomial (Polynomial K)} (hP : P ≠ 0)
    (h : P ∣ expTangent α P) :
    ∃ (n : ℕ) (c : K), P = Polynomial.monomial n (Polynomial.C c) := by
  obtain ⟨Q, hQ⟩ := h
  have hdQ : Q.natDegree = 0 := by
    by_cases hz : Q = 0
    · simp [hz]
    · have hmul := Polynomial.natDegree_mul' (p := P) (q := Q)
        (mul_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hP)
          (Polynomial.leadingCoeff_ne_zero.mpr hz))
      have hle := expTangent_natDegree_le α P
      rw [hQ, hmul] at hle
      omega
  have hq : Q = Polynomial.C (Q.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hdQ
  have he : expTangent α P = Polynomial.C (Q.coeff 0) * P :=
    hQ.trans ((congrArg (fun R => P * R) hq).trans (mul_comm _ _))
  let n := P.natDegree
  have hn : P.coeff n ≠ 0 := by
    change P.leadingCoeff ≠ 0
    exact Polynomial.leadingCoeff_ne_zero.mpr hP
  obtain ⟨hen, hcn⟩ := eigen_coefficient he hn
  refine ⟨n, (P.coeff n).coeff 0, ?_⟩
  apply Polynomial.ext
  intro j
  by_cases hj : j = n
  · subst j
    simpa only [Polynomial.coeff_monomial_same] using hcn
  · have hz : P.coeff j = 0 := by
      by_contra hj0
      obtain ⟨hej, _⟩ := eigen_coefficient he hj0
      have hh := hen.symm.trans hej
      have hc : α * (n : K) = α * (j : K) := by
        simpa using congrArg (fun R : Polynomial K => R.coeff 0) hh
      have hcast : (n : K) = (j : K) := mul_left_cancel₀ hα hc
      have hnj : n = j := by exact_mod_cast hcast
      exact hj hnj.symm
    rw [hz, Polynomial.coeff_monomial, if_neg (Ne.symm hj)]

theorem not_dvd_of_two_frequencies {α : K} (hα : α ≠ 0)
    {P : Polynomial (Polynomial K)} {i j : ℕ} (hij : i ≠ j)
    (hi : P.coeff i ≠ 0) (hj : P.coeff j ≠ 0) :
    ¬ P ∣ expTangent α P := by
  intro hd
  have hP : P ≠ 0 := by intro h; exact hi (by simp [h])
  obtain ⟨n,c,hP'⟩ := dvd_expTangent_only_monomial hα hP hd
  have hi' : n = i := by
    by_contra hne
    exact hi (by rw [hP', Polynomial.coeff_monomial, if_neg hne])
  have hj' : n = j := by
    by_contra hne
    exact hj (by rw [hP', Polynomial.coeff_monomial, if_neg hne])
  exact hij (hi'.symm.trans hj')

#print axioms derivative_eq_mul_only_zero
#print axioms scalar_step_nonzero
#print axioms coeff_expTangent
#print axioms expTangent_natDegree_le
#print axioms eigen_coefficient
#print axioms dvd_expTangent_only_monomial
#print axioms not_dvd_of_two_frequencies

end
end MO438294Tangent
