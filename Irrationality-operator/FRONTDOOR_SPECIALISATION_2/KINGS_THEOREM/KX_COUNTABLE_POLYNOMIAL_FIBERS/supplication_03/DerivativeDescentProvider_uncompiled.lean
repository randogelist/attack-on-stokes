import FRONTDOOR_SPECIALISATION_2.KINGS_THEOREM.KX_COUNTABLE_POLYNOMIAL_FIBERS.supplication_02.DerivativeDescent_uncompiled
import Mathlib.Algebra.MvPolynomial.Variables
import Mathlib.Data.Finsupp.Order
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Tactic.NormNum
import Lean.Elab.Tactic.Omega

/-! Prepared source candidate; native verification pending. -/
noncomputable section

namespace NumberTheory.FrontdoorSpecialisation2.Kings

open NumberTheory.FrontdoorSpecialisation2
open scoped BigOperators

/-- Every derivative monomial lifts to a parent monomial of degree one higher. -/
theorem kx04_pderiv_totalDegree_lt_candidate (P : ComplexPolynomial)
    (i : DirichletLIndex) (hpos : 0 < P.totalDegree) :
    (MvPolynomial.pderiv i P).totalDegree < P.totalDegree := by
  classical
  have hb : (MvPolynomial.pderiv i P).totalDegree ≤ P.totalDegree - 1 := by
    change (MvPolynomial.pderiv i P).support.sup
      (fun s => s.sum fun _ e => e) ≤ P.totalDegree - 1
    apply Finset.sup_le
    intro d hd
    have hc : (MvPolynomial.pderiv i P).coeff d ≠ 0 :=
      MvPolynomial.mem_support_iff.mp hd
    rw [MvPolynomial.coeff_pderiv] at hc
    have hpc : P.coeff (d + Finsupp.single i 1) ≠ 0 := by
      intro hz
      apply hc
      simp only [hz, zero_mul]
    have hmem : d + Finsupp.single i 1 ∈ P.support :=
      MvPolynomial.mem_support_iff.mpr hpc
    have hdeg : (d + Finsupp.single i 1).sum (fun _ e => e) ≤ P.totalDegree :=
      MvPolynomial.le_totalDegree hmem
    have hsum : (d + Finsupp.single i 1).sum (fun _ e => e) =
        d.sum (fun _ e => e) + 1 := by
      calc
        (d + Finsupp.single i 1).sum (fun _ e => e) =
          d.sum (fun _ e => e) +
            (Finsupp.single i (1 : ℕ)).sum (fun _ e => e) :=
          Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)
        _ = _ := by rw [Finsupp.sum_single_index (by rfl)]
    rw [hsum] at hdeg
    omega
  omega

/-- A variable in the support of a polynomial over C has a nonzero
partial derivative: the shifted coefficient is multiplied by a positive integer. -/
theorem kx04_pderiv_ne_zero_candidate (P : ComplexPolynomial)
    (i : DirichletLIndex) (hi : i ∈ P.vars) :
    MvPolynomial.pderiv i P ≠ 0 := by
  classical
  obtain ⟨d, hd, hdi⟩ :=
    (MvPolynomial.mem_vars_iff_mem_support (p := P) i).mp hi
  let e := d - Finsupp.single i 1
  have hshift : e + Finsupp.single i 1 = d :=
    Finsupp.sub_add_single_one_cancel (Finsupp.mem_support_iff.mp hdi)
  have hc : P.coeff d ≠ 0 := MvPolynomial.mem_support_iff.mp hd
  have hfactor : (e i : ℂ) + 1 ≠ 0 := by
    exact_mod_cast (show e i + 1 ≠ 0 by omega)
  have hnonzero : (MvPolynomial.pderiv i P).coeff e ≠ 0 := by
    rw [MvPolynomial.coeff_pderiv, hshift]
    exact mul_ne_zero hc hfactor
  intro hz
  exact hnonzero (by simp [hz])

/-- Exact KX04 residual proposition, discharged using characteristic zero. -/
theorem kx04_derivative_descent_candidate : DerivativeDescent := by
  classical
  intro P hP
  by_cases hvars : P.vars = ∅
  · have hEq : P = MvPolynomial.C (P.coeff 0) :=
      (MvPolynomial.vars_eq_empty_iff_eq_C (p := P)).mp hvars
    refine Or.inl ⟨P.coeff 0, ?_, hEq⟩
    intro hz
    exact hP (calc
      P = MvPolynomial.C (P.coeff 0) := hEq
      _ = 0 := by simp [hz])
  · have hp : 0 < P.totalDegree := by
      by_contra hn
      have hzero : P.totalDegree = 0 := by omega
      exact hvars ((MvPolynomial.vars_eq_empty_iff_eq_C (p := P)).mpr
        (MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hzero))
    obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.mpr hvars
    exact Or.inr ⟨i, kx04_pderiv_ne_zero_candidate P i hi,
      kx04_pderiv_totalDegree_lt_candidate P i hp⟩

end NumberTheory.FrontdoorSpecialisation2.Kings
