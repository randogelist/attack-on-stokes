import FRONTDOOR_SPECIALISATION_2.AX_DIRICHLET_SHIFT_LEADING_COEFFICIENT.supplication_02.CubicMajorant_uncompiled
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.NumberTheory.LSeries.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Basic

/-! B03.3–B03.4; N05–N10. Exact actual LSeries term normalization and finite HasSum transport.
Initial construction, not natively compiled. -/

noncomputable section

open scoped BigOperators

namespace NumberTheory.FrontdoorSpecialisation2

open scoped LSeries.notation

/-- Natural shifts never increase coefficient norms, including the totalized
zero-coordinate case. -/
theorem ax03_norm_div_natPow_le (z : ℂ) (n m : ℕ) :
    ‖z / (n : ℂ) ^ m‖ ≤ ‖z‖ := by
  by_cases hn : n = 0
  · subst n
    cases m <;> simp
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by
    exact_mod_cast (show 1 ≤ n by omega)
  have hp : (1 : ℝ) ≤ (n : ℝ) ^ m := by
    simpa using pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1) hn1 m
  rw [norm_div, norm_pow, Complex.norm_natCast]
  exact div_le_self (norm_nonneg _) hp

theorem ax03_shift_term (i : DirichletLIndex) (r n : ℕ) :
    LSeries.term ↗(i.primitive.character)
        ((2 * i.weight + 1 + 2 * r : ℕ) : ℂ) n =
      dirichletCoefficient i n / (n : ℂ) ^ (2 * r) := by
  by_cases hn : n = 0
  · subst n
    simp [ax03_coefficient_zero]
  rw [LSeries.term_of_ne_zero hn, Complex.cpow_natCast, pow_add,
    dirichletCoefficient, div_div]

theorem ax03_shift_term_norm_le (i : DirichletLIndex) (r n : ℕ) :
    ‖dirichletCoefficient i n / (n : ℂ) ^ (2 * r)‖ ≤ ax03Cubic n :=
  (ax03_norm_div_natPow_le _ _ _).trans (ax03_coefficient_norm_le i n)

/-- An exact HasSum statement for the existing dirichletLValue definition. -/
theorem ax03_value_hasSum (i : DirichletLIndex) (r : ℕ) :
    HasSum (fun n : ℕ => dirichletCoefficient i n / (n : ℂ) ^ (2 * r))
      (dirichletLValue i r) := by
  have hs : Summable
      (fun n : ℕ => dirichletCoefficient i n / (n : ℂ) ^ (2 * r)) :=
    Summable.of_norm_bounded ax03_cubic_hasSum.summable
      (ax03_shift_term_norm_le i r)
  have heq : (∑' n : ℕ, dirichletCoefficient i n / (n : ℂ) ^ (2 * r)) =
      dirichletLValue i r := by
    unfold dirichletLValue LSeries
    exact tsum_congr (fun n => (ax03_shift_term i r n).symm)
  simpa only [heq] using hs.hasSum

/-- Reusable inner L-series bound for AX04; no outer summability hypothesis. -/
theorem ax03_value_uniform_bound (i : DirichletLIndex) (r : ℕ) :
    ‖dirichletLValue i r‖ ≤ dirichletLBound :=
  (ax03_value_hasSum i r).norm_le_of_bounded ax03_cubic_hasSum
    (ax03_shift_term_norm_le i r)

/-- Finite-support transport; the two sides use the existing relation objects. -/
theorem ax03_relation_hasSum (g : DirichletLIndex →₀ ℂ) (r : ℕ) :
    HasSum (fun n : ℕ => relationCoefficient g n / (n : ℂ) ^ (2 * r))
      (relationShift g r) := by
  classical
  have h : HasSum
      (fun n : ℕ => ∑ i ∈ g.support,
        g i * (dirichletCoefficient i n / (n : ℂ) ^ (2 * r)))
      (∑ i ∈ g.support, g i * dirichletLValue i r) :=
    hasSum_sum (fun i _ => (ax03_value_hasSum i r).mul_left (g i))
  change HasSum _ (∑ i ∈ g.support, g i * dirichletLValue i r)
  refine h.congr_fun ?_
  intro n
  simp only [relationCoefficient, Finsupp.sum, div_eq_mul_inv, Finset.sum_mul,
    mul_assoc]

theorem ax03_relation_uniform_bound (g : DirichletLIndex →₀ ℂ) (r : ℕ) :
    ‖relationShift g r‖ ≤ relationBound g :=
  (ax03_relation_hasSum g r).norm_le_of_bounded (ax03_majorant_hasSum g)
    (fun n => (ax03_norm_div_natPow_le _ _ _).trans
      (ax03_relationCoefficient_norm_le g n))

end NumberTheory.FrontdoorSpecialisation2
