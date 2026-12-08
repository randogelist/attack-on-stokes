import FRONTDOOR_SPECIALISATION_2.AX_DIRICHLET_SHIFT_LEADING_COEFFICIENT.subspine.SubAxioms_uncompiled
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

/-! Independent worker-01 donor for AX03 SUBAX04.
Only the frozen SUBAX02 and SUBAX03 contracts are used, not their proof
candidates. Remove the single leading atom from the normalized series
and compare the remaining terms with the scaled summable cubic majorant.
The proof also covers r = 0 and the zero coefficient at n = 0. -/

noncomputable section

open scoped BigOperators

namespace NumberTheory.FrontdoorSpecialisation2

theorem ax03_worker01_sub04_native : AX03_SUBAX_04 := by
  intro h02 h03 g N hN hbelow r
  classical
  let rho : ℝ := (N : ℝ) / ((N + 1 : ℕ) : ℝ)
  let M : ℕ → ℝ := fun n => g.sum (fun _ z => ‖z‖) * (1 / (n : ℝ) ^ 3)
  have hM : HasSum M (relationBound g) := (h02 g).1
  have hcoeff : ∀ n : ℕ, ‖relationCoefficient g n‖ ≤ M n := (h02 g).2
  have hrho : 0 ≤ rho := by
    dsimp [rho]
    positivity
  have hN0 : (N : ℂ) ≠ 0 := by
    exact_mod_cast (show N ≠ 0 by omega)
  have hscaled := (h03 g r).mul_left ((N : ℂ) ^ (2 * r))
  have hatom : HasSum
      (fun n : ℕ => if n = N then relationCoefficient g N else 0)
      (relationCoefficient g N) :=
    hasSum_ite_eq N (relationCoefficient g N)
  have hmajor := hM.mul_right (rho ^ (2 * r))
  change ‖(N : ℂ) ^ (2 * r) * relationShift g r - relationCoefficient g N‖ ≤
    relationBound g * rho ^ (2 * r)
  refine (hscaled.sub hatom).norm_le_of_bounded hmajor ?_
  intro n
  have hM0 : 0 ≤ M n := (norm_nonneg _).trans (hcoeff n)
  have hnonneg : 0 ≤ M n * rho ^ (2 * r) :=
    mul_nonneg hM0 (pow_nonneg hrho _)
  change ‖(N : ℂ) ^ (2 * r) * (relationCoefficient g n / (n : ℂ) ^ (2 * r)) -
      (if n = N then relationCoefficient g N else 0)‖ ≤ M n * rho ^ (2 * r)
  by_cases heq : n = N
  · subst n
    have hp : (N : ℂ) ^ (2 * r) ≠ 0 := pow_ne_zero _ hN0
    have hc : (N : ℂ) ^ (2 * r) *
        (relationCoefficient g N / (N : ℂ) ^ (2 * r)) = relationCoefficient g N := by
      calc
        _ = relationCoefficient g N * ((N : ℂ) ^ (2 * r) / (N : ℂ) ^ (2 * r)) := by ring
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
  have hratio : (N : ℝ) / (n : ℝ) ≤ rho := by
    dsimp [rho]
    apply (div_le_div_iff₀ hn0 (by positivity)).2
    exact mul_le_mul_of_nonneg_left hcast (by positivity)
  have hratio0 : 0 ≤ (N : ℝ) / (n : ℝ) := by positivity
  rw [if_neg heq, sub_zero]
  calc
    _ = ‖relationCoefficient g n‖ * ((N : ℝ) / (n : ℝ)) ^ (2 * r) := by
      simp only [norm_mul, norm_div, norm_pow, Complex.norm_natCast, div_pow,
        div_eq_mul_inv]
      ring
    _ ≤ _ := mul_le_mul (hcoeff n)
      (pow_le_pow_left₀ hratio0 hratio (2 * r))
      (pow_nonneg hratio0 _) hM0

end NumberTheory.FrontdoorSpecialisation2
