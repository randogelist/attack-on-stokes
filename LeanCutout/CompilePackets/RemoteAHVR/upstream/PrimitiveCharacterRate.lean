import DonorReciprocal

noncomputable section

namespace NativeCharacterRate

open Complex
open scoped BigOperators Classical

/-- Critical-line statement for primitive characters. -/
abbrev PrimitiveLine : Prop :=
  ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ.IsPrimitive →
    ∀ ρ : ℂ, 0 < ρ.re → ρ.re < 1 →
      DirichletCharacter.LFunction χ ρ = 0 → ρ.re = 1 / 2

private def zeros {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (T : ℝ) : Set ℂ :=
  {ρ | 0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im| < T ∧ DirichletCharacter.LFunction χ ρ = 0}

private def mass {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (T : ℝ) : ℝ :=
  ∑ᶠ ρ ∈ zeros χ T, (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℝ) / ‖ρ‖

private def oscillation {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (x : ℝ) : ℂ :=
  ∑ᶠ ρ ∈ zeros χ x, (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℂ) *
    ((x : ℂ)^ρ / ρ)

private theorem oscillation_le (hl : PrimitiveLine) {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hp : χ.IsPrimitive) (x : ℝ) (hx : 0 < x) (hf : (zeros χ x).Finite) :
    ‖oscillation χ x‖ ≤ x^(1/2 : ℝ) * mass χ x := by
  classical
  unfold oscillation mass
  rw [finsum_mem_eq_finite_toFinset_sum _ hf, finsum_mem_eq_finite_toFinset_sum _ hf, Finset.mul_sum]
  refine norm_sum_le_of_le _ fun ρ hρ => ?_
  have hm : 0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im| < x ∧ DirichletCharacter.LFunction χ ρ = 0 :=
    hf.mem_toFinset.mp hρ
  rw [norm_mul, Complex.norm_natCast, norm_div, Complex.norm_cpow_eq_rpow_re_of_pos hx,
    hl q χ hp ρ hm.1 hm.2.1 hm.2.2.2]
  exact le_of_eq (by ring)

/-- The centered von Mangoldt sum of each primitive character has a square-root
bound at each cutoff, by the explicit formula at height x and reciprocal mass. -/
theorem primitive_character_error (hl : PrimitiveLine) {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hp : χ.IsPrimitive) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, 2 ≤ x →
      ‖(∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod q)) -
        (if χ = 1 then (x : ℂ) else 0)‖ ≤ C * (1 + Real.log x)^2 * x^(1/2 : ℝ) := by
  classical
  obtain ⟨A, hA, hformula⟩ := GlobalTheory.ExplicitFormula.truncated_explicit_formula
  obtain ⟨B, K, hB, hK, hrecip⟩ := NativeDonor.reciprocal χ hp
  let S := mass χ 1
  let L := 1 + Real.log (q : ℝ)
  have hq : 1 ≤ (q : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  have hq0 : 0 < (q : ℝ) := by linarith
  have hlogq := Real.log_nonneg hq
  have hL : 0 ≤ L := by dsimp [L]; linarith
  let C₁ := A * ((2 * L)^2 + L + |S|)
  let C₂ := B * K^2
  have hc₁ : 0 ≤ C₁ := by dsimp [C₁]; positivity
  have hc₂ : 0 ≤ C₂ := by dsimp [C₂]; positivity
  refine ⟨C₁ + C₂, add_nonneg hc₁ hc₂, ?_⟩
  intro x hx
  have hx1 : 1 ≤ x := by linarith
  have hx0 : 0 < x := by linarith
  have hlogx := Real.log_nonneg hx1
  let U := 1 + Real.log x
  let H := x^(1/2 : ℝ)
  have hU : 1 ≤ U := by dsimp [U]; linarith
  have hU2 : 1 ≤ U^2 := one_le_pow₀ hU
  have hUU : U ≤ U^2 := by nlinarith [mul_nonneg (by linarith : 0 ≤ U) (sub_nonneg.mpr hU)]
  have hH : 1 ≤ H := Real.one_le_rpow hx1 (by norm_num)
  have hH0 : 0 ≤ H := by linarith
  have hlog₂ : 0 ≤ Real.log (q * x * x) :=
    Real.log_nonneg (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hq hx1) hx1)
  have hlog₁' : Real.log (q * x) ≤ L * U := by
    rw [Real.log_mul hq0.ne' hx0.ne']
    dsimp [L,U]
    nlinarith [mul_nonneg hlogq hlogx]
  have hlog₂' : Real.log (q * x * x) ≤ (2 * L) * U := by
    rw [Real.log_mul (mul_pos hq0 hx0).ne' hx0.ne', Real.log_mul hq0.ne' hx0.ne']
    dsimp [L,U]
    nlinarith [mul_nonneg hlogq hlogx]
  have hS : S ≤ |S| * U^2 :=
    (le_abs_self S).trans (le_mul_of_one_le_right (abs_nonneg S) hU2)
  let E := (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod q)) -
    (if χ = 1 then (x : ℂ) else 0)
  have hcenter : Formalism.MainNotions.GlobalTheoryTheory.psi0 χ x = E := by
    by_cases hχ : χ = 1
    · simp only [Formalism.MainNotions.GlobalTheoryTheory.psi0, E, if_pos hχ]
    · simp only [Formalism.MainNotions.GlobalTheoryTheory.psi0, E, if_neg hχ]
  obtain ⟨hf,hF⟩ := hformula q χ hp x x hx le_rfl
  rw [hcenter, mul_div_cancel_left₀ _ hx0.ne'] at hF
  have hF' : ‖E + oscillation χ x‖ ≤ C₁ * U^2 * H := by
    calc
      _ ≤ A * (Real.log (q * x * x)^2 + Real.log (q * x) + S) := by
        simpa only [oscillation, S, mass, zeros] using hF
      _ ≤ A * (((2 * L) * U)^2 + L * U^2 + |S| * U^2) :=
        mul_le_mul_of_nonneg_left
          (add_le_add (add_le_add (pow_le_pow_left₀ hlog₂ hlog₂' 2)
            (hlog₁'.trans (mul_le_mul_of_nonneg_left hUU hL))) hS) hA.le
      _ = C₁ * U^2 := by dsimp [C₁]; ring
      _ ≤ _ := le_mul_of_one_le_right (mul_nonneg hc₁ (sq_nonneg _)) hH
  have hKU : K + Real.log x ≤ K * U := by
    dsimp [U]
    nlinarith [mul_nonneg (sub_nonneg.mpr hK) hlogx]
  have hZ : ‖oscillation χ x‖ ≤ C₂ * U^2 * H := by
    calc
      _ ≤ H * mass χ x := oscillation_le hl χ hp x hx0 hf
      _ ≤ H * (B * (K + Real.log x)^2) := mul_le_mul_of_nonneg_left (hrecip x hx) hH0
      _ ≤ H * (B * (K * U)^2) := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) hKU 2) hB) hH0
      _ = C₂ * U^2 * H := by dsimp [C₂]; ring
  have hbound : ‖E‖ ≤ (C₁ + C₂) * U^2 * H := calc
    ‖E‖ = ‖(E + oscillation χ x) - oscillation χ x‖ := by rw [add_sub_cancel_right]
    _ ≤ ‖E + oscillation χ x‖ + ‖oscillation χ x‖ := norm_sub_le _ _
    _ ≤ C₁ * U^2 * H + C₂ * U^2 * H := add_le_add hF' hZ
    _ = _ := by ring
  by_cases hχ : χ = 1
  · simpa only [E, U, H, if_pos hχ] using hbound
  · simpa only [E, U, H, if_neg hχ] using hbound

end NativeCharacterRate
end

#print axioms NativeCharacterRate.primitive_character_error
