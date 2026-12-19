import PreLean.Spine.Admission.PAHVRBRAsymptotics

/-!
# Two test polynomials for the centered difference

The coordinate at ζ(3) exhibits exponential growth after the value correction.
For the constant polynomial the gradient vanishes and only the value term at
integer 3 remains in the raw difference up to a vanishing error.
-/

namespace Secondgen.Admission

open Filter MvPolynomial
open scoped Topology

/-- This example lies outside the relation ideal. -/
theorem brX00_nonrelation : ¬ Relation (X (0, 0)) := by
  rw [relation_iff_eval_eq_zero, evalP, aeval_X]
  change iteratedDeriv 0 riemannZeta (2 * ((0 : ℕ) : ℂ) + 3) ≠ 0
  rw [iteratedDeriv_zero]
  exact riemannZeta_ne_zero_of_one_lt_re (by norm_num)

private theorem brLogTwo_ne : (Real.log 2 : ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne'

/-- Index 1 represents integer 2. -/
theorem brX00_first_atom :
    mangoldtBeta (X (0, 0) : Poly).vars (X (0, 0)) 0 = 0 ∧
    mangoldtBeta (X (0, 0) : Poly).vars (X (0, 0)) 1 = (Real.log 2 : ℂ) / 8 ∧
    mangoldtBeta (X (0, 0) : Poly).vars (X (0, 0)) 1 ≠ 0 := by
  have hΛ : ArithmeticFunction.vonMangoldt (1 + 1) = Real.log 2 := by
    simpa using ArithmeticFunction.vonMangoldt_apply_prime Nat.prime_two
  have hw : (GP.weight 1 : ℂ) = 1 / 8 := by norm_num [GP.weight]
  refine ⟨by simp [mangoldtBeta, ArithmeticFunction.vonMangoldt_apply_one], ?_⟩
  rw [vars_X, BRRow.value_atom, pow_zero, mul_one, BRRow.rowAtom, hΛ, hw,
    ← div_eq_mul_one_div]
  exact ⟨rfl, div_ne_zero brLogTwo_ne (by norm_num)⟩

variable (k l : ℕ → ℕ) (hk : ∀ᶠ N in atTop, N ≤ k N) (hl : ∀ᶠ N in atTop, k N < l N)

include hk hl

theorem brAdjusted_X00_leading :
    Tendsto (fun N => brAdjusted (X (0, 0)) k l N / (5 / 4 : ℂ) ^ N)
      atTop (𝓝 ((Real.log 2 : ℂ) / 27)) := by
  have hz (N : ℕ) : brPrefix (X (0, 0)) 1 N = 0 := by
    rw [brPrefix, Finset.sum_range_one, brX00_first_atom.1, zero_mul]
  have ha : ((1 + point 1 : ℝ) : ℂ) = 5 / 4 := by norm_num [point]
  have hc : (8 / 27 : ℂ) * ((Real.log 2 : ℂ) / 8) = (Real.log 2 : ℂ) / 27 := by ring
  simpa only [hz, mul_zero, sub_zero, ha, brX00_first_atom.2.1, hc] using
    brAdjusted_tail_limit (X (0, 0)) k l hk hl 1

theorem brAdjusted_X00_ratio_and_rate :
    Tendsto (fun N => brAdjusted (X (0, 0)) k l (N + 1) / brAdjusted (X (0, 0)) k l N)
      atTop (𝓝 (5 / 4 : ℂ)) ∧
    Tendsto (fun N => Real.log (1 + ‖brAdjusted (X (0, 0)) k l N‖) / (N : ℝ))
      atTop (𝓝 (Real.log (5 / 4))) := by
  have ha : ((1 + point 1 : ℝ) : ℂ) = 5 / 4 := by norm_num [point]
  have hc : (Real.log 2 : ℂ) / 27 ≠ 0 := div_ne_zero brLogTwo_ne (by norm_num)
  have ht := brAdjusted_X00_leading k l hk hl
  rw [← ha] at ht
  obtain ⟨_, hr, _, hg⟩ := brRatio_and_rate (u := brAdjusted (X (0, 0)) k l) (m := 1) hc ht
  rw [ha] at hr
  rw [show 1 + point 1 = 5 / 4 by norm_num [point]] at hg
  exact ⟨hr, hg⟩

/-- Subtracting the explicit term at 2 reveals the term at 3. -/
theorem brAdjusted_X00_second :
    let u : ℕ → ℂ := fun N => brAdjusted (X (0, 0)) k l N -
      (Real.log 2 : ℂ) / 27 * (5 / 4 : ℂ) ^ N
    Tendsto (fun N => u N / (10 / 9 : ℂ) ^ N) atTop (𝓝 (8 * (Real.log 3 : ℂ) / 729)) ∧
      Tendsto (fun N => u (N + 1) / u N) atTop (𝓝 (10 / 9 : ℂ)) ∧
      Tendsto (fun N => Real.sqrt ((‖u (N + 1) / u N‖ - 1)⁻¹)) atTop (𝓝 3) := by
  intro u
  have ha : ((1 + point 2 : ℝ) : ℂ) = 10 / 9 := by norm_num [point]
  have hb (N : ℕ) : (8 / 27 : ℂ) * brPrefix (X (0, 0)) 2 N =
      (Real.log 2 : ℂ) / 27 * (5 / 4 : ℂ) ^ N := by
    rw [brPrefix, Finset.sum_range_succ _ 1, Finset.sum_range_one, brX00_first_atom.1,
      zero_mul, zero_add, brX00_first_atom.2.1, show ((1 + point 1 : ℝ) : ℂ) = 5 / 4 by
        norm_num [point]]
    ring
  have hc : (8 / 27 : ℂ) * mangoldtBeta (X (0, 0) : Poly).vars (X (0, 0)) 2 =
      8 * (Real.log 3 : ℂ) / 729 := by
    have hΛ : ArithmeticFunction.vonMangoldt (2 + 1) = Real.log 3 := by
      simpa using ArithmeticFunction.vonMangoldt_apply_prime Nat.prime_three
    rw [vars_X, BRRow.value_atom, pow_zero, mul_one, BRRow.rowAtom, hΛ,
      show (GP.weight 2 : ℂ) = 1 / 27 by norm_num [GP.weight]]
    ring
  have ht : Tendsto (fun N => u N / ((1 + point 2 : ℝ) : ℂ) ^ N)
      atTop (𝓝 (8 * (Real.log 3 : ℂ) / 729)) := by
    simpa only [hb, hc] using brAdjusted_tail_limit (X (0, 0)) k l hk hl 2
  have hlog : (Real.log 3 : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.log_pos (by norm_num : (1 : ℝ) < 3)).ne'
  have hne : 8 * (Real.log 3 : ℂ) / 729 ≠ 0 :=
    div_ne_zero (mul_ne_zero (by norm_num) hlog) (by norm_num)
  obtain ⟨_, hr, hq, _⟩ := brRatio_and_rate (u := u) (m := 2) hne ht
  rw [ha] at ht hr
  rw [show (((2 + 1 : ℕ) : ℝ)) = 3 by norm_num] at hq
  exact ⟨ht, hr, hq⟩

theorem brDifference_one_error :
    Tendsto (fun N => brDifference 1 k l N -
      (8 / 27 : ℂ) * (Real.log 3 : ℂ) * (10 / 9 : ℂ) ^ N) atTop (𝓝 0) := by
  have hz (N : ℕ) : brExact 1 N = 0 := by
    simp [brExact, ahvrBinomial, ahvrResponseSeq_eq, PFunctional]
  simpa only [hz, map_one, mul_one, zero_add, mul_assoc] using
    brDifference_error 1 k l hk hl

end Secondgen.Admission
