import OZDI_asym.DensityOne.Monomials
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Absolute mass of the actual Dirichlet coefficients

One power of the argument absorbs the logarithmic derivative factor.
The remaining square denominator is summable uniformly in the jet labels.
Disjoint divisor antidiagonals then give submultiplicativity of the mass.
-/

noncomputable section

namespace Secondgen.Admission.OZDIAsym.DensityOne

private def squareTerm (l : ℕ) : ℝ := 1 / ((l : ℝ) + 1) ^ 2

private theorem squareTerm_summable : Summable squareTerm := by
  have h : Summable (fun n : ℕ => 1 / (n : ℝ) ^ 2) :=
    Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2)
  unfold squareTerm
  simpa only [Nat.cast_add, Nat.cast_one] using (summable_nat_add_iff 1).2 h

def jetMassConstant : ℝ := ∑' l : ℕ, squareTerm l

theorem jetMassConstant_ge_one : 1 ≤ jetMassConstant := by
  have h := squareTerm_summable.sum_le_tsum ({0} : Finset ℕ)
    (fun l _ => show 0 ≤ squareTerm l by unfold squareTerm; positivity)
  simpa [jetMassConstant, squareTerm] using h

private theorem jetTerm_bound (i : Index) (l : ℕ) :
    ‖jetAF i (l + 1)‖ ≤ squareTerm l * (Nat.factorial i.2 : ℝ) := by
  let x : ℝ := (l : ℝ) + 1
  have hx : 1 ≤ x := le_add_of_nonneg_left (Nat.cast_nonneg l)
  have hx' : 0 < x := zero_lt_one.trans_le hx
  have hlog := Real.log_nonneg hx
  have hfact : 0 < (Nat.factorial i.2 : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have he := Real.pow_div_factorial_le_exp (x := Real.log x) hlog i.2
  rw [Real.exp_log hx'] at he
  have hb : (Real.log x) ^ i.2 ≤ x * (Nat.factorial i.2 : ℝ) :=
    (div_le_iff₀ hfact).mp he
  rw [jetAF_succ, Complex.norm_real, Real.norm_eq_abs]
  change |(1 / x ^ 3) * ((-Real.log x) ^ i.2 / x ^ (2 * i.1))| ≤
    1 / x ^ 2 * (Nat.factorial i.2 : ℝ)
  rw [abs_mul, abs_of_nonneg (show 0 ≤ 1 / x ^ 3 by positivity), abs_div,
    abs_pow, abs_neg, abs_of_nonneg hlog, abs_of_nonneg (pow_nonneg hx'.le _)]
  calc
    _ ≤ (1 / x ^ 3) * (Real.log x) ^ i.2 :=
      mul_le_mul_of_nonneg_left
        (div_le_self (pow_nonneg hlog _) (one_le_pow₀ hx)) (by positivity)
    _ ≤ (1 / x ^ 3) * (x * (Nat.factorial i.2 : ℝ)) :=
      mul_le_mul_of_nonneg_left hb (by positivity)
    _ = _ := by field_simp [hx'.ne'] <;> ring

theorem jetAF_mass (i : Index) :
    (∑' l : ℕ, ‖jetAF i (l + 1)‖) ≤ jetMassConstant * (Nat.factorial i.2 : ℝ) := by
  have h : Summable (fun l : ℕ => ‖jetAF i (l + 1)‖) := by
    simpa only [coefficients, MvPolynomial.aeval_X] using
      (coefficients_summable (MvPolynomial.X i))
  exact hasSum_le (jetTerm_bound i) h.hasSum
    (squareTerm_summable.hasSum.mul_right (Nat.factorial i.2 : ℝ))

theorem coefficients_X_mass (i : Index) :
    (∑' l : ℕ, ‖coefficients (MvPolynomial.X i) (l + 1)‖) ≤
      jetMassConstant * (Nat.factorial i.2 : ℝ) := by
  simpa only [coefficients, MvPolynomial.aeval_X] using jetAF_mass i

private theorem full_mass (P : Test) :
    HasSum (fun n : ℕ => ‖coefficients P n‖) (∑' l : ℕ, ‖coefficients P (l + 1)‖) := by
  rw [← hasSum_nat_add_iff' 1, Finset.sum_range_one, ArithmeticFunction.map_zero,
    norm_zero, sub_zero]
  exact (coefficients_summable P).hasSum

theorem coefficients_one_mass : (∑' l : ℕ, ‖coefficients 1 (l + 1)‖) ≤ 1 := by
  have h : HasSum (fun n : ℕ => ‖coefficients 1 n‖) 1 := by
    refine (hasSum_ite_eq (1 : ℕ) (1 : ℝ)).congr_fun ?_
    intro n
    by_cases hn : n = 1 <;> simp [coefficients, ArithmeticFunction.one_apply, hn]
  exact ((full_mass 1).unique h).le

theorem coefficients_mul_mass (P Q : Test) :
    (∑' l : ℕ, ‖coefficients (P * Q) (l + 1)‖) ≤
      (∑' l : ℕ, ‖coefficients P (l + 1)‖) * (∑' l : ℕ, ‖coefficients Q (l + 1)‖) := by
  have hP := full_mass P
  have hQ := full_mass Q
  have hsum := summable_mul_of_summable_norm hP.summable.norm hQ.summable.norm
  have hpair := hP.mul hQ hsum
  refine le_of_tendsto' (coefficients_summable (P * Q)).hasSum.tendsto_sum_nat ?_
  intro n
  let A (l : ℕ) := (l + 1).divisorsAntidiagonal
  have hdis : Set.PairwiseDisjoint (↑(Finset.range n) : Set ℕ) A := by
    intro i _ j _ hij
    apply Finset.disjoint_left.mpr
    intro p hpi hpj
    exact hij (Nat.succ.inj ((Nat.mem_divisorsAntidiagonal.mp hpi).1.symm.trans
      (Nat.mem_divisorsAntidiagonal.mp hpj).1))
  have hm : coefficients (P * Q) = coefficients P * coefficients Q := by
    unfold coefficients
    rw [map_mul]
  calc
    (∑ l ∈ Finset.range n, ‖coefficients (P * Q) (l + 1)‖) ≤
        ∑ l ∈ Finset.range n, ∑ x ∈ A l, ‖coefficients P x.1‖ * ‖coefficients Q x.2‖ := by
      refine Finset.sum_le_sum fun l _ => ?_
      rw [hm, ArithmeticFunction.mul_apply]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun x _ => ?_)
      exact (norm_mul _ _).le
    _ = ∑ x ∈ (Finset.range n).biUnion A, ‖coefficients P x.1‖ * ‖coefficients Q x.2‖ := by
      rw [Finset.sum_biUnion hdis]
    _ ≤ _ := by
      refine le_trans ?_ hpair.tsum_eq.le
      exact hpair.summable.sum_le_tsum _
        (fun _ _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))

end Secondgen.Admission.OZDIAsym.DensityOne

end
