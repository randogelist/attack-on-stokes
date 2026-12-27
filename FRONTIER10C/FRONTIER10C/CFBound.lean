import FRONTIER10C.CFCore

/-! Uniform cylinder bounds for positive continued-fraction digits. -/

namespace FRONTIER10C.DTA
noncomputable section
open Filter Topology
set_option autoImplicit false
set_option maxHeartbeats 2000000

private def cfWeight (n : ℕ) (x : ℝ) : ℝ :=
  (Nat.fib (n+1) : ℝ) + (Nat.fib n : ℝ) * x

private theorem cfWeight_lower (n : ℕ) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    (Nat.fib (n+1) : ℝ) ≤ cfWeight n x :=
  le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) hx.1)

private theorem cfWeight_nonneg (n : ℕ) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ cfWeight n x :=
  (Nat.cast_nonneg _).trans (cfWeight_lower n hx)

private theorem cfDigit_pos (k : ℕ) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    0 < (k : ℝ) + 1 + x :=
  add_pos_of_pos_of_nonneg (by positivity) hx.1

private theorem cfWeight_step (n k : ℕ) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    cfWeight (n+1) x ≤ cfWeight n (cfStep k x) * ((k : ℝ) + 1 + x) := by
  change (Nat.fib (n+2) : ℝ) + (Nat.fib (n+1) : ℝ) * x ≤
    ((Nat.fib (n+1) : ℝ) + (Nat.fib n : ℝ) * ((k : ℝ) + 1 + x)⁻¹) *
      ((k : ℝ) + 1 + x)
  rw [Nat.fib_add_two, Nat.cast_add, add_mul, mul_assoc,
    inv_mul_cancel₀ (cfDigit_pos k hx).ne', mul_one]
  have h : 0 ≤ (Nat.fib (n+1) : ℝ) * (k : ℝ) := by positivity
  nlinarith

private theorem cfStep_diff (k : ℕ) {x y : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1)
    (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    |cfStep k x - cfStep k y| * (((k : ℝ) + 1 + x) * ((k : ℝ) + 1 + y)) =
      |x - y| := by
  have h₁ := cfDigit_pos k hx
  have h₂ := cfDigit_pos k hy
  have he : (cfStep k x - cfStep k y) *
      (((k : ℝ) + 1 + x) * ((k : ℝ) + 1 + y)) = y - x := by
    unfold cfStep
    field_simp <;> ring
  rw [← abs_of_pos (mul_pos h₁ h₂), ← abs_mul, he, abs_sub_comm]

/-- The two endpoint weights account for the denominator changes at each step. -/
private theorem cfPrefix_weighted (a : ℕ → ℕ) (n : ℕ) {x y : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    |cfPrefix a n x - cfPrefix a n y| * (cfWeight n x * cfWeight n y) ≤ |x - y| := by
  induction n generalizing x y with
  | zero => simp [cfPrefix_zero, cfWeight]
  | succ n ih =>
    rw [cfPrefix_succ, cfPrefix_succ]
    let k := a n
    let dx := (k : ℝ) + 1 + x
    let dy := (k : ℝ) + 1 + y
    let sx := cfStep k x
    let sy := cfStep k y
    have h₁ := cfWeight_step n k hx
    have h₂ := cfWeight_step n k hy
    calc
      _ ≤ |cfPrefix a n sx - cfPrefix a n sy| *
          ((cfWeight n sx * dx) * (cfWeight n sy * dy)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul h₁ h₂ (cfWeight_nonneg (n+1) hy)
            ((cfWeight_nonneg (n+1) hx).trans h₁)) (abs_nonneg _)
      _ = |cfPrefix a n sx - cfPrefix a n sy| *
          (cfWeight n sx * cfWeight n sy) * (dx * dy) := by ring
      _ ≤ |sx - sy| * (dx * dy) :=
        mul_le_mul_of_nonneg_right (ih (cfStep_mem k hx) (cfStep_mem k hy))
          (mul_pos (cfDigit_pos k hx) (cfDigit_pos k hy)).le
      _ = _ := cfStep_diff k hx hy

theorem cfPrefix_bound (a : ℕ → ℕ) (n : ℕ) {x y : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    |cfPrefix a n x - cfPrefix a n y| ≤ 1 / (Nat.fib (n+1) : ℝ)^2 := by
  have hp : 0 < (Nat.fib (n+1) : ℝ) := Nat.cast_pos.mpr (Nat.fib_pos.mpr (Nat.succ_pos n))
  apply (le_div_iff₀ (pow_pos hp 2)).mpr
  rw [pow_two]
  have hw := mul_le_mul (cfWeight_lower n hx) (cfWeight_lower n hy)
    hp.le (cfWeight_nonneg n hx)
  refine (mul_le_mul_of_nonneg_left hw (abs_nonneg _)).trans
    ((cfPrefix_weighted a n hx hy).trans ?_)
  exact abs_le.mpr ⟨by linarith [hx.1, hy.2], by linarith [hx.2, hy.1]⟩

theorem cfFib_tendsto :
    Tendsto (fun n : ℕ => 1 / (Nat.fib (n+1) : ℝ)^2) atTop (𝓝 0) := by
  have hf : Tendsto (fun n : ℕ => Nat.fib (n+1)) atTop atTop := by
    refine tendsto_atTop.2 ?_
    intro b
    filter_upwards [eventually_ge_atTop b] with n hn
    have h := Nat.le_fib_add_one (n+1)
    omega
  have h : Tendsto (fun n : ℕ => 1 / (Nat.fib (n+1) : ℝ)) atTop (𝓝 0) :=
    (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hf
  simpa only [one_div, inv_pow, zero_pow (by decide : (2 : ℕ) ≠ 0)] using h.pow 2

end
end FRONTIER10C.DTA
