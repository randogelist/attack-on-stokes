import Spine.Moments
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Real product-to-sum identities for the weighted boundary Gram matrix. -/

namespace SteklovOdd

open MeasureTheory

/-- Two first moments at each of the sum and difference frequencies
determine all four entries of a real cosine/sine block. -/
theorem weighted_trig_block {w : ℝ → ℝ} {i j : ℕ} (hij : i ≤ j)
    (hi : ∀ a b, IntervalIntegrable w volume a b)
    (hplus : (∫ x in (0 : ℝ)..2 * Real.pi, w x * Real.cos (((i + j : ℕ) : ℝ) * x)) = 0 ∧
      (∫ x in (0 : ℝ)..2 * Real.pi, w x * Real.sin (((i + j : ℕ) : ℝ) * x)) = 0)
    {D : ℝ}
    (hminus : (∫ x in (0 : ℝ)..2 * Real.pi, w x * Real.cos (((j - i : ℕ) : ℝ) * x)) = D ∧
      (∫ x in (0 : ℝ)..2 * Real.pi, w x * Real.sin (((j - i : ℕ) : ℝ) * x)) = 0) :
    (∫ x in (0 : ℝ)..2 * Real.pi, w x * (Real.cos (i * x) * Real.cos (j * x))) = D / 2 ∧
    (∫ x in (0 : ℝ)..2 * Real.pi, w x * (Real.sin (i * x) * Real.sin (j * x))) = D / 2 ∧
    (∫ x in (0 : ℝ)..2 * Real.pi, w x * (Real.cos (i * x) * Real.sin (j * x))) = 0 ∧
    (∫ x in (0 : ℝ)..2 * Real.pi, w x * (Real.sin (i * x) * Real.cos (j * x))) = 0 := by
  have hc (n : ℕ) : Continuous (fun x : ℝ => Real.cos ((n : ℝ) * x)) :=
    Real.continuous_cos.comp (continuous_const.mul continuous_id)
  have hs (n : ℕ) : Continuous (fun x : ℝ => Real.sin ((n : ℝ) * x)) :=
    Real.continuous_sin.comp (continuous_const.mul continuous_id)
  have hcc := (hi 0 (2 * Real.pi)).mul_continuousOn ((hc i).mul (hc j)).continuousOn
  have hss := (hi 0 (2 * Real.pi)).mul_continuousOn ((hs i).mul (hs j)).continuousOn
  have hcs := (hi 0 (2 * Real.pi)).mul_continuousOn ((hc i).mul (hs j)).continuousOn
  have hsc := (hi 0 (2 * Real.pi)).mul_continuousOn ((hs i).mul (hc j)).continuousOn
  have pc := intervalIntegral.integral_sub hcc hss
  have ps := intervalIntegral.integral_add hsc hcs
  have mc := intervalIntegral.integral_add hcc hss
  have ms := intervalIntegral.integral_sub hcs hsc
  have e₁ (x : ℝ) : w x * Real.cos (((i + j : ℕ) : ℝ) * x) =
      w x * (Real.cos (i * x) * Real.cos (j * x)) - w x * (Real.sin (i * x) * Real.sin (j * x)) := by
    rw [Nat.cast_add, add_mul, Real.cos_add, mul_sub]
  have e₂ (x : ℝ) : w x * Real.sin (((i + j : ℕ) : ℝ) * x) =
      w x * (Real.sin (i * x) * Real.cos (j * x)) + w x * (Real.cos (i * x) * Real.sin (j * x)) := by
    rw [Nat.cast_add, add_mul, Real.sin_add]
    ring
  have e₃ (x : ℝ) : w x * Real.cos (((j - i : ℕ) : ℝ) * x) =
      w x * (Real.cos (i * x) * Real.cos (j * x)) + w x * (Real.sin (i * x) * Real.sin (j * x)) := by
    rw [Nat.cast_sub hij, sub_mul, Real.cos_sub]
    ring
  have e₄ (x : ℝ) : w x * Real.sin (((j - i : ℕ) : ℝ) * x) =
      w x * (Real.cos (i * x) * Real.sin (j * x)) - w x * (Real.sin (i * x) * Real.cos (j * x)) := by
    rw [Nat.cast_sub hij, sub_mul, Real.sin_sub]
    ring
  obtain ⟨hp₁, hp₂⟩ := hplus
  obtain ⟨hm₁, hm₂⟩ := hminus
  simp only [e₁] at hp₁
  simp only [e₂] at hp₂
  simp only [e₃] at hm₁
  simp only [e₄] at hm₂
  have c₁ := pc.symm.trans hp₁
  have c₂ := ps.symm.trans hp₂
  have c₃ := mc.symm.trans hm₁
  have c₄ := ms.symm.trans hm₂
  simp only [Pi.mul_apply] at c₁ c₂ c₃ c₄
  exact ⟨by linarith only [c₁, c₃], by linarith only [c₁, c₃],
    by linarith only [c₂, c₄], by linarith only [c₂, c₄]⟩

end SteklovOdd
