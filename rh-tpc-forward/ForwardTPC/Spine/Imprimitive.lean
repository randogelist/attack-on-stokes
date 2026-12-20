import ForwardTPC.Spine.UniformTwist
import ConductorCorrection

/-!
For q ≤ X the missing Euler factors cost at most 2 log² X. This keeps
the constant uniform in both the character and the modulus.
-/

set_option autoImplicit false
noncomputable section
open scoped Classical

namespace AttackOnTPC.RHTPC

theorem conductor_correction_le_log_sq {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {X : ℝ} (hX : 2 ≤ X) (hqX : (q : ℝ) ≤ X) :
    ‖fwdTwist χ X - fwdTwist χ.primitiveCharacter X‖ ≤ 2 * (Real.log X)^2 := by
  have hq : 1 ≤ (q : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  have h1 : 1 ≤ X := by linarith only [hX]
  have hfl : ⌊X⌋₊ ≠ 0 := by
    have : 1 ≤ ⌊X⌋₊ := Nat.le_floor (by simpa using h1)
    omega
  have ha : (Nat.log 2 ⌊X⌋₊ : ℝ) * Real.log 2 ≤ Real.log X := by
    rw [← Real.log_pow]
    refine Real.log_le_log (by positivity) (le_trans ?_ (Nat.floor_le (zero_le_one.trans h1)))
    exact_mod_cast Nat.pow_log_le_self 2 hfl
  have hb : (Nat.log 2 ⌊X⌋₊ : ℝ) ≤ 2 * Real.log X := by
    have hhalf : 0 ≤ Real.log 2 - 1/2 := by linarith [Real.log_two_gt_d9]
    have hn : 0 ≤ (Nat.log 2 ⌊X⌋₊ : ℝ) := by positivity
    nlinarith only [ha, mul_nonneg hn hhalf]
  calc
    _ ≤ (Nat.log 2 ⌊X⌋₊ : ℝ) * Real.log q :=
      NativeConductor.norm_sub_primitive_le χ ⌊X⌋₊
    _ ≤ (2 * Real.log X) * Real.log X :=
      mul_le_mul hb (Real.log_le_log (zero_lt_one.trans_le hq) hqX)
        (Real.log_nonneg hq) (mul_nonneg (by norm_num) (Real.log_nonneg h1))
    _ = _ := by ring

theorem uniform_all_characters (hl : NativeCharacterRate.PrimitiveLine) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
      ∀ X : ℝ, 2 ≤ X → (q : ℝ) ≤ X →
        ‖fwdTwist χ X - (if χ = 1 then (X : ℂ) else 0)‖ ≤
          C * (Real.sqrt X * (1 + Real.log X)^2) := by
  obtain ⟨K, hK, hp⟩ := uniform_primitive hl
  refine ⟨2 + K, by positivity, ?_⟩
  intro q hq χ X hX hqX
  letI : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
  have hc : χ.conductor ≤ q := Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne q))
    χ.conductor_dvd_level
  have hKx := hp χ.conductor χ.primitiveCharacter χ.primitiveCharacter_isPrimitive X hX
    ((Nat.cast_le.mpr hc).trans hqX)
  have hone : χ.primitiveCharacter = 1 ↔ χ = 1 := by
    constructor
    · intro h
      rw [← χ.changeLevel_primitiveCharacter, h, map_one]
    · rintro rfl
      exact DirichletCharacter.primitiveCharacter_one
  simp only [hone] at hKx
  have h1 : 1 ≤ X := by linarith only [hX]
  have hscale : (Real.log X)^2 ≤ Real.sqrt X * (1 + Real.log X)^2 := by
    calc
      _ ≤ (1 + Real.log X)^2 :=
        pow_le_pow_left₀ (Real.log_nonneg h1) (le_add_of_nonneg_left zero_le_one) 2
      _ ≤ _ := le_mul_of_one_le_left (sq_nonneg _) (Real.one_le_sqrt.mpr h1)
  have hcorr := (conductor_correction_le_log_sq χ hX hqX).trans
    (mul_le_mul_of_nonneg_left hscale (by norm_num : (0 : ℝ) ≤ 2))
  calc
    _ = ‖(fwdTwist χ X - fwdTwist χ.primitiveCharacter X) +
        (fwdTwist χ.primitiveCharacter X - (if χ = 1 then (X : ℂ) else 0))‖ := by
          rw [sub_add_sub_cancel]
    _ ≤ _ := (norm_add_le _ _).trans ((add_le_add hcorr hKx).trans_eq (by ring))

end AttackOnTPC.RHTPC
