import FRONTDOOR_SPECIALISATION_2.AX_DIRICHLET_SHIFT_LEADING_COEFFICIENT.subspine.SubAxioms_uncompiled
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Independent SUBAX04 provider against the exact two input contracts. Prepared source only; native verification pending. -/

noncomputable section

namespace NumberTheory.FrontdoorSpecialisation2

open scoped BigOperators

theorem AX03_SUBAX_04_native : AX03_SUBAX_04 := by
  classical
  intro h02 h03 g N hN hbelow r
  let C : ℝ := g.sum (fun _ z => ‖z‖)
  let d : ℕ → ℝ := fun n => 1 / (n : ℝ) ^ 3
  let ρ : ℝ := (N : ℝ) / ((N + 1 : ℕ) : ℝ)
  have hC : 0 ≤ C := by
    change 0 ≤ ∑ i ∈ g.support, ‖g i‖
    exact Finset.sum_nonneg (fun _ _ => norm_nonneg _)
  have hd (n : ℕ) : 0 ≤ d n := by
    dsimp [d]
    positivity
  have hρ : 0 ≤ ρ := by
    dsimp [ρ]
    positivity
  have hN0 : (N : ℂ) ≠ 0 := by
    exact_mod_cast (show N ≠ 0 by omega)
  have hbound : ∀ n : ℕ, ‖relationCoefficient g n‖ ≤ C * d n :=
    (h02 g).2
  have hmajorant : HasSum (fun n : ℕ => C * d n) (relationBound g) :=
    (h02 g).1
  have hscaled := (h03 g r).mul_left ((N : ℂ) ^ (2 * r))
  have hsingle : HasSum
      (fun n : ℕ => if n = N then relationCoefficient g N else 0)
      (relationCoefficient g N) :=
    hasSum_ite_eq N (relationCoefficient g N)
  have hmajor := hmajorant.mul_right (ρ ^ (2 * r))
  refine (hscaled.sub hsingle).norm_le_of_bounded hmajor ?_
  intro n
  have hnonneg : 0 ≤ C * d n * ρ ^ (2 * r) :=
    mul_nonneg (mul_nonneg hC (hd n)) (pow_nonneg hρ _)
  change ‖(N : ℂ) ^ (2 * r) * (relationCoefficient g n / (n : ℂ) ^ (2 * r)) -
      (if n = N then relationCoefficient g N else 0)‖ ≤
    C * d n * ρ ^ (2 * r)
  by_cases heq : n = N
  · subst n
    have hp : (N : ℂ) ^ (2 * r) ≠ 0 := pow_ne_zero _ hN0
    have hc : (N : ℂ) ^ (2 * r) *
        (relationCoefficient g N / (N : ℂ) ^ (2 * r)) = relationCoefficient g N := by
      calc
        _ = relationCoefficient g N *
            ((N : ℂ) ^ (2 * r) / (N : ℂ) ^ (2 * r)) := by
          simp only [div_eq_mul_inv]
          ring
        _ = _ := by rw [div_self hp, mul_one]
    rw [if_pos rfl, hc, sub_self, norm_zero]
    exact hnonneg
  by_cases hlt : n < N
  · rw [if_neg heq, hbelow n hlt, zero_div, mul_zero, sub_zero, norm_zero]
    exact hnonneg
  have hNn : N + 1 ≤ n := by omega
  have hcast : ((N + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hNn
  have hn0 : (0 : ℝ) < (n : ℝ) := by
    exact_mod_cast (show 0 < n by omega)
  have hratio : (N : ℝ) / (n : ℝ) ≤ ρ := by
    dsimp [ρ]
    apply (div_le_div_iff₀ hn0 (by positivity)).2
    exact mul_le_mul_of_nonneg_left hcast (by positivity)
  have hratio0 : 0 ≤ (N : ℝ) / (n : ℝ) := by positivity
  rw [if_neg heq, sub_zero]
  calc
    _ = ‖relationCoefficient g n‖ * ((N : ℝ) / (n : ℝ)) ^ (2 * r) := by
      simp only [norm_mul, norm_div, norm_pow, Complex.norm_natCast, div_pow,
        div_eq_mul_inv]
      ring
    _ ≤ _ :=
      mul_le_mul (hbound n)
        (pow_le_pow_left₀ hratio0 hratio (2 * r))
        (pow_nonneg hratio0 _)
        (mul_nonneg hC (hd n))

end NumberTheory.FrontdoorSpecialisation2
