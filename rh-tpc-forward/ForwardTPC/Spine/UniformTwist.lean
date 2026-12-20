import ForwardTPC.Spine.UniformMass
import PrimitiveCharacterRate

/-!
# A primitive character estimate uniform for q ≤ X

Adapted from the finite-height argument in PrimitiveCharacterRate.
Both reciprocal sums are bounded by the same uniform mass at height X.
The constant is chosen before the character and the modulus.
-/

set_option autoImplicit false
noncomputable section

namespace AttackOnTPC.RHTPC

open Complex
open scoped BigOperators Classical

def fwdTwist {q : ℕ} (χ : DirichletCharacter ℂ q) (X : ℝ) : ℂ :=
  ∑ n ∈ Finset.Icc 1 ⌊X⌋₊, (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod q)

private def twistZeros {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (T : ℝ) : Set ℂ :=
  {ρ | 0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im| < T ∧ DirichletCharacter.LFunction χ ρ = 0}

private def twistOscillation {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (x : ℝ) : ℂ :=
  ∑ᶠ ρ ∈ twistZeros χ x, (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℂ) *
    ((x : ℂ)^ρ / ρ)

private theorem twistOscillation_le (hl : NativeCharacterRate.PrimitiveLine)
    {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hp : χ.IsPrimitive)
    (x : ℝ) (hx : 0 < x) (hf : (twistZeros χ x).Finite) :
    ‖twistOscillation χ x‖ ≤ Real.sqrt x * lineMass χ x := by
  classical
  change ‖twistOscillation χ x‖ ≤ Real.sqrt x *
    (∑ᶠ ρ ∈ twistZeros χ x, (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℝ) / ‖ρ‖)
  unfold twistOscillation
  rw [finsum_mem_eq_finite_toFinset_sum _ hf, finsum_mem_eq_finite_toFinset_sum _ hf, Finset.mul_sum]
  refine norm_sum_le_of_le _ fun ρ hρ => ?_
  have hm : 0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im| < x ∧ DirichletCharacter.LFunction χ ρ = 0 :=
    hf.mem_toFinset.mp hρ
  rw [norm_mul, Complex.norm_natCast, norm_div, Complex.norm_cpow_eq_rpow_re_of_pos hx,
    hl q χ hp ρ hm.1 hm.2.1 hm.2.2.2, Real.sqrt_eq_rpow]
  exact le_of_eq (by ring)

theorem uniform_primitive (hl : NativeCharacterRate.PrimitiveLine) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
      χ.IsPrimitive → ∀ X : ℝ, 2 ≤ X → (q : ℝ) ≤ X →
      ‖fwdTwist χ X - (if χ = 1 then (X : ℂ) else 0)‖ ≤
        C * (Real.sqrt X * (1 + Real.log X)^2) := by
  classical
  obtain ⟨A, hA, hformula⟩ := GlobalTheory.ExplicitFormula.truncated_explicit_formula
  obtain ⟨B, hB, hmass⟩ := uniform_mass hl
  let C₁ := A * (11 + B)
  have hc₁ : 0 < C₁ := by dsimp [C₁]; positivity
  refine ⟨C₁ + B, add_pos hc₁ hB, ?_⟩
  intro q _ χ hp x hx hqx
  have hq : 1 ≤ (q : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  have hq0 : 0 < (q : ℝ) := by linarith
  have hx1 : 1 ≤ x := by linarith
  have hx0 : 0 < x := by linarith
  have hlogx := Real.log_nonneg hx1
  have hlogq := Real.log_le_log hq0 hqx
  let U := 1 + Real.log x
  have hU : 1 ≤ U := le_add_of_nonneg_right hlogx
  have hUU : U ≤ U^2 := by
    rw [sq]
    exact le_mul_of_one_le_right (zero_le_one.trans hU) hU
  have hH : 1 ≤ Real.sqrt x := Real.one_le_sqrt.mpr hx1
  have hlog₂ : 0 ≤ Real.log (q * x * x) :=
    Real.log_nonneg (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hq hx1) hx1)
  have hlog₁' : Real.log (q * x) ≤ 2 * U^2 := by
    rw [Real.log_mul hq0.ne' hx0.ne']
    dsimp [U] at hUU ⊢
    linarith only [hUU, hlogq]
  have hlog₂' : Real.log (q * x * x) ≤ 3 * U := by
    rw [Real.log_mul (mul_pos hq0 hx0).ne' hx0.ne', Real.log_mul hq0.ne' hx0.ne']
    dsimp [U]
    linarith only [hlogq]
  have hM : lineMass χ x ≤ B * U^2 := hmass q χ hp x hx hqx
  have hS : lineMass χ 1 ≤ B * U^2 := (lineMass_one_le χ hp hx).trans hM
  let E := fwdTwist χ x - (if χ = 1 then (x : ℂ) else 0)
  have hcenter : Formalism.MainNotions.GlobalTheoryTheory.psi0 χ x = E := by
    by_cases hχ : χ = 1
    · simp only [Formalism.MainNotions.GlobalTheoryTheory.psi0, E, fwdTwist, if_pos hχ]
    · simp only [Formalism.MainNotions.GlobalTheoryTheory.psi0, E, fwdTwist, if_neg hχ]
  obtain ⟨hf, hF⟩ := hformula q χ hp x x hx le_rfl
  rw [hcenter, mul_div_cancel_left₀ _ hx0.ne'] at hF
  have hF' : ‖E + twistOscillation χ x‖ ≤ C₁ * U^2 * Real.sqrt x := by
    calc
      _ ≤ A * (Real.log (q * x * x)^2 + Real.log (q * x) + lineMass χ 1) := by
        simpa only [twistOscillation, lineMass, twistZeros] using hF
      _ ≤ A * ((3 * U)^2 + 2 * U^2 + B * U^2) :=
        mul_le_mul_of_nonneg_left
          (add_le_add (add_le_add (pow_le_pow_left₀ hlog₂ hlog₂' 2) hlog₁') hS) hA.le
      _ = C₁ * U^2 := by dsimp [C₁]; ring
      _ ≤ _ := le_mul_of_one_le_right (mul_nonneg hc₁.le (sq_nonneg _)) hH
  have hZ : ‖twistOscillation χ x‖ ≤ Real.sqrt x * (B * U^2) :=
    (twistOscillation_le hl χ hp x hx0 hf).trans
      (mul_le_mul_of_nonneg_left hM (Real.sqrt_nonneg x))
  have hbound : ‖E‖ ≤ (C₁ + B) * (Real.sqrt x * U^2) := calc
    ‖E‖ = ‖(E + twistOscillation χ x) - twistOscillation χ x‖ := by rw [add_sub_cancel_right]
    _ ≤ ‖E + twistOscillation χ x‖ + ‖twistOscillation χ x‖ := norm_sub_le _ _
    _ ≤ C₁ * U^2 * Real.sqrt x + Real.sqrt x * (B * U^2) := add_le_add hF' hZ
    _ = _ := by ring
  by_cases hχ : χ = 1
  · simpa only [E, U, if_pos hχ] using hbound
  · simpa only [E, U, if_neg hχ] using hbound

end AttackOnTPC.RHTPC
end
