import OZDI_asym.DensityOne.QuantScale

/-!
# Allowance for the cofactors of a prime matrix

For b grid coordinates the numerator bound is b b! (t!)ᵇ. The
estimate leaves exp(-s⁴) as a sufficient lower bound for the
absolute determinant in the denominator.
-/

noncomputable section

namespace Secondgen.Admission.OZDIAsym.DensityOne

open Filter

theorem prime_grid_le {s t : ℕ} (hb : ((t + 2) ^ 6) ^ (t + 1) ≤ s) :
    (grid t).card ≤ s := by
  have h1 : 1 ≤ t + 2 := by omega
  calc
    (grid t).card = (t + 1) ^ 2 := by
      rw [grid, Finset.card_product, Finset.card_range, pow_two]
    _ ≤ (t + 2) ^ 2 := Nat.pow_le_pow_left (by omega) _
    _ ≤ (t + 2) ^ 6 := pow_le_pow_right₀ h1 (by decide)
    _ = ((t + 2) ^ 6) ^ 1 := (pow_one _).symm
    _ ≤ ((t + 2) ^ 6) ^ (t + 1) :=
      pow_le_pow_right₀ (one_le_pow₀ h1) (by omega)
    _ ≤ s := hb

private theorem prime_minor_exponent {s : ℝ} (hs : 8 ≤ s) :
    s + s ^ 2 + s * s ^ 2 ≤ s ^ 5 + -(s ^ 4) := by
  have h1 : 1 ≤ s := by linarith only [hs]
  have h14 : s ≤ s ^ 4 := by
    simpa only [pow_one] using pow_le_pow_right₀ h1 (by decide : 1 ≤ 4)
  have h24 : s ^ 2 ≤ s ^ 4 := pow_le_pow_right₀ h1 (by decide)
  have h34 : s ^ 3 ≤ s ^ 4 := pow_le_pow_right₀ h1 (by decide)
  have h45 : 8 * s ^ 4 ≤ s ^ 5 := by
    rw [show s ^ 5 = s * s ^ 4 by ring]
    exact mul_le_mul_of_nonneg_right hs (by positivity)
  rw [show s * s ^ 2 = s ^ 3 by ring]
  linarith only [h14, h24, h34, h45, show 0 ≤ s ^ 4 by positivity]

private theorem prime_minor_bound {s b t : ℕ} (hs : 8 ≤ s) (hb : b ≤ s) (ht : t ≤ s) :
    (b : ℝ) * (b.factorial : ℝ) * (t.factorial : ℝ) ^ b ≤
      primeLoss s * Real.exp (-((s : ℝ) ^ 4)) := by
  have he : (s : ℝ) ≤ Real.exp s := by linarith only [Real.add_one_le_exp (s : ℝ)]
  have hf (n : ℕ) (hn : n ≤ s) : (n.factorial : ℝ) ≤ Real.exp ((s : ℝ) ^ 2) := by
    have h : (n.factorial : ℝ) ≤ (s : ℝ) ^ s := by
      exact_mod_cast (Nat.factorial_le hn).trans (Nat.factorial_le_pow s)
    rw [pow_two, Real.exp_nat_mul]
    exact h.trans (pow_le_pow_left₀ (Nat.cast_nonneg s) he s)
  have hp : (t.factorial : ℝ) ^ b ≤ Real.exp ((s : ℝ) * (s : ℝ) ^ 2) := by
    refine (pow_le_pow_left₀ (Nat.cast_nonneg _) (hf t ht) b).trans ?_
    rw [← Real.exp_nat_mul]
    exact Real.exp_monotone (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hb) (sq_nonneg _))
  have hbf : (b : ℝ) * (b.factorial : ℝ) ≤ Real.exp s * Real.exp ((s : ℝ) ^ 2) :=
    mul_le_mul ((Nat.cast_le.mpr hb).trans he) (hf b hb)
      (Nat.cast_nonneg _) (Real.exp_pos _).le
  refine (mul_le_mul hbf hp (by positivity) (by positivity)).trans ?_
  unfold primeLoss
  rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
  exact Real.exp_monotone (prime_minor_exponent (by exact_mod_cast hs))

theorem prime_minor_scale : ∀ᶠ i : ℕ in atTop,
    let t := shellDegree i
    let s := shellSize i
    ((grid t).card : ℝ) * ((grid t).card.factorial : ℝ) * (t.factorial : ℝ) ^ (grid t).card ≤
      primeLoss s * Real.exp (-((s : ℝ) ^ 4)) := by
  filter_upwards [shellSize_tendsto.eventually_ge_atTop 8, shellDegree_bound] with i hs hb
  have hg := prime_grid_le hb
  have ht : shellDegree i ≤ (grid (shellDegree i)).card := by
    rw [grid, Finset.card_product, Finset.card_range]
    exact (Nat.le_succ _).trans
      (le_mul_of_one_le_right (Nat.zero_le _) (show 1 ≤ shellDegree i + 1 by omega))
  exact prime_minor_bound hs hg (ht.trans hg)

end Secondgen.Admission.OZDIAsym.DensityOne

end
