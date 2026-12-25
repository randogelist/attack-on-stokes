import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
MO-428490 finite-field pre-Lean Layer.
Static source candidate only; not compiled by Leaner-04.
This layer constructs the quadratic trace unit in an algebraic closure.
It deliberately does not yet claim the Frobenius/order theorem.
-/

noncomputable section

open Polynomial

namespace OMA.MO428490_Prelean_QuadraticUnit

variable {K : Type*} [Field K]

/-- The reciprocal-root polynomial attached to trace c. -/
def tracePolynomial (c : K) : Polynomial (AlgebraicClosure K) :=
  X^2 - C (algebraMap K (AlgebraicClosure K) c) * X + 1

/-- A root t of X²-cX+1 in the algebraic closure. -/
noncomputable def traceUnit (c : K) : AlgebraicClosure K :=
  Classical.choose
    (IsAlgClosed.exists_root (tracePolynomial (K := K) c) (by
      simp [tracePolynomial]))

theorem traceUnit_isRoot (c : K) :
    (tracePolynomial (K := K) c).IsRoot (traceUnit c) :=
  Classical.choose_spec
    (IsAlgClosed.exists_root (tracePolynomial (K := K) c) (by
      simp [tracePolynomial]))

theorem traceUnit_sq (c : K) :
    traceUnit c ^ 2 -
      algebraMap K (AlgebraicClosure K) c * traceUnit c + 1 = 0 := by
  simpa [Polynomial.IsRoot, tracePolynomial] using
    traceUnit_isRoot (K := K) c

theorem traceUnit_ne_zero (c : K) : traceUnit c ≠ 0 := by
  intro h
  have hroot := traceUnit_sq (K := K) c
  rw [h] at hroot
  norm_num at hroot

theorem traceUnit_trace (c : K) :
    traceUnit c + (traceUnit c)⁻¹ = algebraMap K (AlgebraicClosure K) c := by
  have ht := traceUnit_ne_zero (K := K) c
  have hroot := traceUnit_sq (K := K) c
  have hmul :
      traceUnit c ^ 2 + 1 =
        algebraMap K (AlgebraicClosure K) c * traceUnit c := by
    linear_combination hroot
  calc
    traceUnit c + (traceUnit c)⁻¹ =
        (traceUnit c ^ 2 + 1) / traceUnit c := by
          field_simp [ht]
          ring
    _ = algebraMap K (AlgebraicClosure K) c :=
      (div_eq_iff ht).2 hmul

/-- The quadratic trace polynomial splits into the reciprocal pair t,t⁻¹. -/
theorem tracePolynomial_factor (c : K) :
    tracePolynomial (K := K) c =
      (X - C (traceUnit c)) * (X - C ((traceUnit c)⁻¹)) := by
  have ht := traceUnit_ne_zero (K := K) c
  rw [← traceUnit_trace (K := K) c]
  simp only [tracePolynomial, C_add]
  rw [← C_mul, mul_inv_cancel₀ ht]
  ring

/-- Every root of the quadratic trace polynomial is t or t⁻¹. -/
theorem tracePolynomial_root_eq_or_inv (c : K) {x : AlgebraicClosure K}
    (hx : (tracePolynomial (K := K) c).IsRoot x) :
    x = traceUnit c ∨ x = (traceUnit c)⁻¹ := by
  rw [tracePolynomial_factor (K := K) c] at hx
  have hprod : (x - traceUnit c) * (x - (traceUnit c)⁻¹) = 0 := by
    simpa [Polynomial.IsRoot] using hx
  rcases mul_eq_zero.mp hprod with h | h
  · exact Or.inl (sub_eq_zero.mp h)
  · exact Or.inr (sub_eq_zero.mp h)

theorem traceUnit_ne_inv (c : K)
    (hD : c^2 ≠ 4) :
    traceUnit c ≠ (traceUnit c)⁻¹ := by
  intro h
  have ht := traceUnit_ne_zero (K := K) c
  have ht2 : traceUnit c ^ 2 = 1 := by
    calc
      traceUnit c ^ 2 = traceUnit c * traceUnit c := by ring
      _ = traceUnit c * (traceUnit c)⁻¹ := congrArg (fun z => traceUnit c * z) h
      _ = 1 := mul_inv_cancel₀ ht
  have htrace := traceUnit_trace (K := K) c
  have hc : algebraMap K (AlgebraicClosure K) c = 2 * traceUnit c := by
    calc
      algebraMap K (AlgebraicClosure K) c = traceUnit c + (traceUnit c)⁻¹ := htrace.symm
      _ = 2 * traceUnit c := by rw [h]; ring
  apply hD
  have hinj := (algebraMap K (AlgebraicClosure K)).injective
  apply hinj
  calc
    algebraMap K (AlgebraicClosure K) (c^2) =
        (algebraMap K (AlgebraicClosure K) c)^2 := by simp
    _ = (2 * traceUnit c)^2 := by rw [hc]
    _ = algebraMap K (AlgebraicClosure K) 4 := by rw [ht2]; norm_num

end OMA.MO428490_Prelean_QuadraticUnit
