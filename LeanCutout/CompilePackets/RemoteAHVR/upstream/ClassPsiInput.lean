import ClassRate
import ConductorCorrection

/-! Remove missing Euler factors at each conductor, then average the centered
character sums by orthogonality in the residue class of one. -/

noncomputable section

namespace NativeCharacterRate

open Filter Finset GRHReorg.SignedLandau
open scoped Classical

private def charSum {q : ℕ} (χ : DirichletCharacter ℂ q) (x : ℝ) : ℂ :=
  ∑ n ∈ Icc 1 ⌊x⌋₊, (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod q)

def PrimitiveCharacterBounds : Prop :=
  ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ.IsPrimitive →
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, 2 ≤ x →
      ‖(∑ n ∈ Icc 1 ⌊x⌋₊, (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod q)) -
          (if χ = 1 then (x : ℂ) else 0)‖ ≤
        C * (1 + Real.log x)^2 * x^(1/2 : ℝ)

private theorem all_character_error (hpr : PrimitiveCharacterBounds) {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, 2 ≤ x →
      ‖charSum χ x - (if χ = 1 then (x : ℂ) else 0)‖ ≤
        C * (Real.sqrt x * (1 + Real.log x)^2) := by
  classical
  letI : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
  obtain ⟨K, hK, hp⟩ := hpr χ.conductor χ.primitiveCharacter χ.primitiveCharacter_isPrimitive
  have hq : 1 ≤ (q : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  have hlq := Real.log_nonneg hq
  have hone : χ.primitiveCharacter = 1 ↔ χ = 1 := by
    constructor
    · intro h
      rw [← χ.changeLevel_primitiveCharacter, h, map_one]
    · rintro rfl
      exact DirichletCharacter.primitiveCharacter_one
  refine ⟨2 * Real.log q + K, by positivity, ?_⟩
  intro x hx
  have h1 : 1 ≤ x := by linarith
  have hlx := Real.log_nonneg h1
  have hKx := hp x hx
  change ‖charSum χ.primitiveCharacter x - (if χ.primitiveCharacter = 1 then (x : ℂ) else 0)‖ ≤ _ at hKx
  simp only [hone, ← Real.sqrt_eq_rpow] at hKx
  have hfl : ⌊x⌋₊ ≠ 0 := by
    have : 1 ≤ ⌊x⌋₊ := Nat.le_floor (by simpa using h1)
    omega
  have ha : (Nat.log 2 ⌊x⌋₊ : ℝ) * Real.log 2 ≤ Real.log x := by
    rw [← Real.log_pow]
    refine Real.log_le_log (by positivity) (le_trans ?_ (Nat.floor_le (zero_le_one.trans h1)))
    exact_mod_cast Nat.pow_log_le_self 2 hfl
  have hb : (Nat.log 2 ⌊x⌋₊ : ℝ) ≤ 2 * Real.log x := by
    have hhalf : 0 ≤ Real.log 2 - 1/2 := by linarith [Real.log_two_gt_d9]
    have hn : 0 ≤ (Nat.log 2 ⌊x⌋₊ : ℝ) := by positivity
    nlinarith only [ha, mul_nonneg hn hhalf]
  have hscale : Real.log x ≤ Real.sqrt x * (1 + Real.log x)^2 := by
    calc
      Real.log x ≤ (1 + Real.log x)^2 := by nlinarith [sq_nonneg (Real.log x)]
      _ ≤ _ := le_mul_of_one_le_left (sq_nonneg _) (Real.one_le_sqrt.mpr h1)
  have hcorr : ‖charSum χ x - charSum χ.primitiveCharacter x‖ ≤
      (2 * Real.log q) * (Real.sqrt x * (1 + Real.log x)^2) := by
    calc
      _ ≤ (Nat.log 2 ⌊x⌋₊ : ℝ) * Real.log q :=
        NativeConductor.norm_sub_primitive_le χ ⌊x⌋₊
      _ ≤ (2 * Real.log x) * Real.log q := mul_le_mul_of_nonneg_right hb hlq
      _ = (2 * Real.log q) * Real.log x := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hscale (by positivity)
  calc
    _ = ‖(charSum χ x - charSum χ.primitiveCharacter x) +
        (charSum χ.primitiveCharacter x - (if χ = 1 then (x : ℂ) else 0))‖ := by
          rw [sub_add_sub_cancel]
    _ ≤ _ := (norm_add_le _ _).trans ((add_le_add hcorr hKx).trans_eq (by ring))

private theorem cast_classPsi (M : ℕ) [NeZero M] (x : ℝ) :
    (classPsi M x : ℂ) = (M.totient : ℂ)⁻¹ * ∑ χ : DirichletCharacter ℂ M, charSum χ x := by
  classical
  rw [NativeClassEuler.classPsi_eq_residueSum, Complex.ofReal_sum]
  calc
    _ = ∑ n ∈ Icc 1 ⌊x⌋₊, (M.totient : ℂ)⁻¹ *
        ∑ χ : DirichletCharacter ℂ M, (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod M) := by
      apply Finset.sum_congr rfl
      intro n _
      simpa only [ZMod.inv_one M, map_one, one_mul, mul_comm] using
        ArithmeticFunction.vonMangoldt.residueClass_apply (isUnit_one : IsUnit (1 : ZMod M)) n
    _ = _ := by
      unfold charSum
      rw [← Finset.mul_sum, Finset.sum_comm]

theorem classPsiEstimate_of_primitive (hpr : PrimitiveCharacterBounds)
    (M : ℕ) [NeZero M] : NativeGRHRate.ClassPsiEstimate M := by
  classical
  choose C hC hbound using (fun χ : DirichletCharacter ℂ M => all_character_error hpr χ)
  let B : ℝ := (M.totient : ℝ)⁻¹ * ∑ χ : DirichletCharacter ℂ M, C χ
  have hi : 0 ≤ (M.totient : ℝ)⁻¹ := by positivity
  refine ⟨B, mul_nonneg hi (Finset.sum_nonneg (fun χ _ => hC χ)), ?_⟩
  filter_upwards [eventually_ge_atTop (2 : ℝ)] with x hx
  have hmain : (∑ χ : DirichletCharacter ℂ M, if χ = 1 then (x : ℂ) else 0) = (x : ℂ) := by simp
  have he :
      ((classPsi M x - x / (M.totient : ℝ) : ℝ) : ℂ) =
        (M.totient : ℂ)⁻¹ * ∑ χ : DirichletCharacter ℂ M,
          (charSum χ x - (if χ = 1 then (x : ℂ) else 0)) := by
    rw [Complex.ofReal_sub, Complex.ofReal_div, Complex.ofReal_natCast, cast_classPsi,
      Finset.sum_sub_distrib, hmain]
    ring
  calc
    |classPsi M x - x / (M.totient : ℝ)| = ‖((classPsi M x - x / (M.totient : ℝ) : ℝ) : ℂ)‖ := by
      rw [Complex.norm_real, Real.norm_eq_abs]
    _ = (M.totient : ℝ)⁻¹ * ‖∑ χ : DirichletCharacter ℂ M,
          (charSum χ x - (if χ = 1 then (x : ℂ) else 0))‖ := by
      rw [he, norm_mul, norm_inv, Complex.norm_natCast]
    _ ≤ (M.totient : ℝ)⁻¹ * ∑ χ : DirichletCharacter ℂ M,
          ‖charSum χ x - (if χ = 1 then (x : ℂ) else 0)‖ :=
      mul_le_mul_of_nonneg_left (norm_sum_le _ _) hi
    _ ≤ (M.totient : ℝ)⁻¹ * ∑ χ : DirichletCharacter ℂ M,
          C χ * (Real.sqrt x * (1 + Real.log x)^2) :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun χ _ => hbound χ x hx) hi
    _ = _ := by rw [← Finset.sum_mul]; dsimp [B]; ring

end NativeCharacterRate
end

#print axioms NativeCharacterRate.classPsiEstimate_of_primitive
