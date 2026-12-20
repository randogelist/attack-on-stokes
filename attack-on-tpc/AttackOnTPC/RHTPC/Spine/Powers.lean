import AttackOnTPC.RHTPC.Spine.Definitions
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Proper prime powers in the shifted prime count

Translation by two injects the exceptional starts into the nonprime
arguments of the von Mangoldt function. Chebyshev's bound for ψ − θ
then controls their total contribution even with the extra logarithm.
-/

set_option autoImplicit false

namespace AttackOnTPC.RHTPC

open Filter

/-- A finite upper bound that keeps the endpoint X + 2. -/
theorem powers_le_chebyshev (X : ℕ) :
    powers X ≤ Real.log (↑(X + 2) : ℝ) *
      (Chebyshev.psi (↑(X + 2) : ℝ) - Chebyshev.theta (↑(X + 2) : ℝ)) := by
  let S := (starts X).filter (fun p => ¬ Nat.Prime (p + 2))
  have hI {p : ℕ} (hp : p ∈ S) : 3 ≤ p ∧ p ≤ X :=
    Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1
  have hsub : S.image (fun p => p + 2) ⊆
      (Finset.Ioc 0 (X + 2)).filter (fun n => ¬ Nat.Prime n) := by
    intro n hn
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hn
    have hu := (hI hp).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨by omega, by omega⟩,
      (Finset.mem_filter.mp hp).2⟩
  have hsum : (∑ p ∈ S, ArithmeticFunction.vonMangoldt (p + 2)) ≤
      Chebyshev.psi (↑(X + 2) : ℝ) - Chebyshev.theta (↑(X + 2) : ℝ) := by
    rw [Chebyshev.psi_sub_theta_eq_sum_not_prime, Nat.floor_natCast]
    have hinj : Set.InjOn (fun p : ℕ => p + 2) (S : Set ℕ) :=
      fun _ _ _ _ h => Nat.add_right_cancel h
    calc
      _ = ∑ n ∈ S.image (fun p => p + 2), ArithmeticFunction.vonMangoldt n := by
        rw [Finset.sum_image hinj]
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub
        (fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg)
  have h1 : (1 : ℝ) ≤ ↑(X + 2) := by exact_mod_cast (show 1 ≤ X + 2 by omega)
  have hlog := Real.log_nonneg h1
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hsum hlog)
  rw [Finset.mul_sum]
  unfold powers
  refine Finset.sum_le_sum fun p hp => ?_
  obtain ⟨hl, hu⟩ := hI hp
  exact mul_le_mul_of_nonneg_right
    (Real.log_le_log (Nat.cast_pos.mpr (by omega : 0 < p))
      (Nat.cast_le.mpr (by omega : p ≤ X + 2))) ArithmeticFunction.vonMangoldt_nonneg

/-- The extra logarithmic weight still leaves a sublinear error. -/
theorem powers_small (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, powers X ≤ ε * (X : ℝ) := by
  have h := (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).mul_isBigO
    Chebyshev.isBigO_psi_sub_theta_sqrt
  obtain ⟨Y, hY⟩ := eventually_atTop.1 (h.bound (half_pos hε))
  obtain ⟨N, hN⟩ := exists_nat_gt Y
  filter_upwards [eventually_ge_atTop N, eventually_ge_atTop (2 : ℕ)] with X hX hX2
  let y : ℝ := ↑(X + 2)
  have hy : 0 ≤ y := Nat.cast_nonneg _
  have hb := hY y (hN.le.trans (Nat.cast_le.mpr (by omega : N ≤ X + 2)))
  change ‖Real.log y * (Chebyshev.psi y - Chebyshev.theta y)‖ ≤
    ε / 2 * ‖y ^ (1 / 2 : ℝ) * Real.sqrt y‖ at hb
  rw [← Real.sqrt_eq_rpow, Real.mul_self_sqrt hy, Real.norm_eq_abs,
    Real.norm_eq_abs, abs_of_nonneg hy] at hb
  refine (powers_le_chebyshev X).trans ((le_abs_self _).trans (hb.trans ?_))
  have h2 : (2 : ℝ) ≤ X := by exact_mod_cast hX2
  unfold y
  push_cast
  nlinarith [mul_nonneg hε.le (sub_nonneg.mpr h2)]

end AttackOnTPC.RHTPC
