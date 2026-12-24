import PCD.Prelude

open Filter Finset
open scoped BigOperators Topology

namespace PCD.Convergence

noncomputable section

/-- Taylor polynomial with terms of degrees zero through n. -/
def expTaylor (n : ℕ) (t : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (n + 1), t ^ k / (Nat.factorial k : ℝ)

/-- An explicit remainder valid on the real interval [0,1]. -/
def expRemainder (n : ℕ) (t : ℝ) : ℝ :=
  2 * t ^ (n + 1) / (Nat.factorial (n + 1) : ℝ)

/-- Upper polynomial obtained by adding the controlled remainder. -/
def expUpper (n : ℕ) (t : ℝ) : ℝ :=
  expTaylor n t + expRemainder n t

/-- Input-independent error budget on [0,1]. -/
def factorialError (n : ℕ) : ℝ :=
  2 / (Nat.factorial (n + 1) : ℝ)

theorem expTaylor_nonneg (n : ℕ) (t : ℝ) (ht0 : 0 ≤ t) :
    0 ≤ expTaylor n t := by
  unfold expTaylor
  exact Finset.sum_nonneg fun k _ =>
    div_nonneg (pow_nonneg ht0 k) (by positivity)

theorem expRemainder_nonneg (n : ℕ) (t : ℝ) (ht0 : 0 ≤ t) :
    0 ≤ expRemainder n t := by
  unfold expRemainder
  exact div_nonneg (mul_nonneg (by norm_num) (pow_nonneg ht0 (n + 1)))
    (by positivity)

theorem expUpper_nonneg (n : ℕ) (t : ℝ) (ht0 : 0 ≤ t) :
    0 ≤ expUpper n t :=
  add_nonneg (expTaylor_nonneg n t ht0) (expRemainder_nonneg n t ht0)

theorem expTaylor_le_exp (n : ℕ) (t : ℝ) (ht0 : 0 ≤ t) :
    expTaylor n t ≤ Real.exp t := by
  exact Real.sum_le_exp_of_nonneg ht0 (n + 1)

theorem exp_le_expUpper (n : ℕ) (t : ℝ)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    Real.exp t ≤ expUpper n t := by
  have hk : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by
    exact_mod_cast (Nat.succ_le_succ (Nat.zero_le n))
  have hkpos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by linarith
  have hf : (0 : ℝ) < (Nat.factorial (n + 1) : ℝ) := by
    exact_mod_cast Nat.factorial_pos (n + 1)
  have hbound := Real.exp_bound' ht0 ht1 (Nat.succ_pos n)
  have htail :
      t ^ (n + 1) * (((n + 1 : ℕ) : ℝ) + 1) /
          ((Nat.factorial (n + 1) : ℝ) * ((n + 1 : ℕ) : ℝ))
        ≤ expRemainder n t := by
    unfold expRemainder
    apply (div_le_div_iff₀ (mul_pos hf hkpos) hf).2
    have hprod : 0 ≤
        (t ^ (n + 1) * (Nat.factorial (n + 1) : ℝ)) *
          (((n + 1 : ℕ) : ℝ) - 1) :=
      mul_nonneg (mul_nonneg (pow_nonneg ht0 (n + 1)) (le_of_lt hf))
        (sub_nonneg.mpr hk)
    nlinarith [hprod]
  unfold expUpper expTaylor
  exact hbound.trans (add_le_add le_rfl htail)

theorem exp_enclosure (n : ℕ) (t : ℝ)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    expTaylor n t ≤ Real.exp t ∧ Real.exp t ≤ expUpper n t :=
  ⟨expTaylor_le_exp n t ht0, exp_le_expUpper n t ht0 ht1⟩

theorem expRemainder_le_factorialError (n : ℕ) (t : ℝ)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    expRemainder n t ≤ factorialError n := by
  have hp : t ^ (n + 1) ≤ 1 := pow_le_one₀ ht0 ht1
  unfold expRemainder factorialError
  apply div_le_div_of_nonneg_right _ (by positivity)
  nlinarith

theorem expUpper_sub_expTaylor (n : ℕ) (t : ℝ) :
    expUpper n t - expTaylor n t = expRemainder n t := by
  unfold expUpper
  ring

theorem exp_enclosure_width (n : ℕ) (t : ℝ)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    0 ≤ expUpper n t - expTaylor n t ∧
      expUpper n t - expTaylor n t ≤ factorialError n := by
  rw [expUpper_sub_expTaylor]
  exact ⟨expRemainder_nonneg n t ht0,
    expRemainder_le_factorialError n t ht0 ht1⟩

theorem expTaylor_succ (n : ℕ) (t : ℝ) :
    expTaylor (n + 1) t = expTaylor n t +
      t ^ (n + 1) / (Nat.factorial (n + 1) : ℝ) := by
  unfold expTaylor
  rw [Finset.sum_range_succ]

theorem expTaylor_monotone (t : ℝ) (ht0 : 0 ≤ t) :
    Monotone (fun n => expTaylor n t) := by
  apply monotone_nat_of_le_succ
  intro n
  rw [expTaylor_succ]
  exact le_add_of_nonneg_right (div_nonneg (pow_nonneg ht0 (n + 1)) (by positivity))

theorem tendsto_factorialError :
    Tendsto factorialError atTop (𝓝 0) := by
  have hshift : Tendsto (fun n : ℕ => n + 1) atTop atTop := by
    apply tendsto_atTop.2
    intro b
    exact eventually_atTop.2 ⟨b, fun n hn => by omega⟩
  have hfac : Tendsto (fun n : ℕ => Nat.factorial (n + 1)) atTop atTop :=
    factorial_tendsto_atTop.comp hshift
  change Tendsto (fun n : ℕ => (2 : ℝ) / (Nat.factorial (n + 1) : ℝ))
    atTop (𝓝 0)
  exact (tendsto_const_div_atTop_nhds_zero_nat (𝕜 := ℝ) (2 : ℝ)).comp hfac

theorem tendsto_expRemainder (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    Tendsto (fun n => expRemainder n t) atTop (𝓝 0) := by
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le
    tendsto_const_nhds tendsto_factorialError
    (fun n => expRemainder_nonneg n t ht0)
    (fun n => expRemainder_le_factorialError n t ht0 ht1)

theorem tendsto_expTaylor (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    Tendsto (fun n => expTaylor n t) atTop (𝓝 (Real.exp t)) := by
  have hc : Tendsto (fun _ : ℕ => Real.exp t) atTop (𝓝 (Real.exp t)) :=
    tendsto_const_nhds
  have hlo : Tendsto (fun n => Real.exp t - expRemainder n t)
      atTop (𝓝 (Real.exp t)) := by
    simpa using hc.sub (tendsto_expRemainder t ht0 ht1)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le hlo tendsto_const_nhds
  · intro n
    have h := exp_le_expUpper n t ht0 ht1
    unfold expUpper at h
    linarith
  · exact fun n => expTaylor_le_exp n t ht0

theorem tendsto_expUpper (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    Tendsto (fun n => expUpper n t) atTop (𝓝 (Real.exp t)) := by
  simpa [expUpper] using
    (tendsto_expTaylor t ht0 ht1).add (tendsto_expRemainder t ht0 ht1)

/-- The same bounds remain convergent when certified inputs are refined. -/
theorem tendsto_expRemainder_varying (t : ℕ → ℝ)
    (ht0 : ∀ n, 0 ≤ t n) (ht1 : ∀ n, t n ≤ 1) :
    Tendsto (fun n => expRemainder n (t n)) atTop (𝓝 0) := by
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le
    tendsto_const_nhds tendsto_factorialError
    (fun n => expRemainder_nonneg n (t n) (ht0 n))
    (fun n => expRemainder_le_factorialError n (t n) (ht0 n) (ht1 n))

theorem tendsto_expTaylor_varying (t : ℕ → ℝ) (limit : ℝ)
    (ht : Tendsto t atTop (𝓝 limit))
    (ht0 : ∀ n, 0 ≤ t n) (ht1 : ∀ n, t n ≤ 1) :
    Tendsto (fun n => expTaylor n (t n)) atTop (𝓝 (Real.exp limit)) := by
  have hcontinuous : Tendsto Real.exp (𝓝 limit) (𝓝 (Real.exp limit)) :=
    Real.continuous_exp.continuousAt
  have hexp : Tendsto (fun n => Real.exp (t n)) atTop (𝓝 (Real.exp limit)) :=
    hcontinuous.comp ht
  have hlo : Tendsto (fun n => Real.exp (t n) - expRemainder n (t n))
      atTop (𝓝 (Real.exp limit)) := by
    simpa using hexp.sub (tendsto_expRemainder_varying t ht0 ht1)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le hlo hexp
  · intro n
    have h := exp_le_expUpper n (t n) (ht0 n) (ht1 n)
    unfold expUpper at h
    linarith
  · exact fun n => expTaylor_le_exp n (t n) (ht0 n)

theorem tendsto_expUpper_varying (t : ℕ → ℝ) (limit : ℝ)
    (ht : Tendsto t atTop (𝓝 limit))
    (ht0 : ∀ n, 0 ≤ t n) (ht1 : ∀ n, t n ≤ 1) :
    Tendsto (fun n => expUpper n (t n)) atTop (𝓝 (Real.exp limit)) := by
  simpa [expUpper] using
    (tendsto_expTaylor_varying t limit ht ht0 ht1).add
      (tendsto_expRemainder_varying t ht0 ht1)

end
end PCD.Convergence
