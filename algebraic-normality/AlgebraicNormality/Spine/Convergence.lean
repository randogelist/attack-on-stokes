import AlgebraicNormality.Spine.Detector
import AlgebraicNormality.Spine.Windows

/-! The geometric sampling sizes suffice for convergence at every prefix. -/
noncomputable section
namespace AlgebraicNormality.Analytic
open Finset Filter Topology NormalNumber
set_option autoImplicit false

theorem grid_bias_zero {b r : ℕ} {hb : 2 ≤ b} {x : ℝ} (hr : 0 < r)
    (hx : Trimmed hb x) (g : Word b r → ℝ)
    (hg : ∀ a, |g a| ≤ 1) (hz : ∑ a, g a = 0) :
    Tendsto (fun m => mean (horizon b r m) (fun i =>
      |blockAvg r m (fun n => g (digits hb x r n)) i|)) atTop (𝓝 0) := by
  obtain ⟨C,E,keep,hsub,hlim,hcap⟩ := hx
  have hidx : Tendsto (fun m : ℕ => r * m) atTop atTop := by
    refine tendsto_atTop.2 ?_
    intro N
    filter_upwards [eventually_ge_atTop N] with m hm
    exact hm.trans (Nat.le_mul_of_pos_left m hr)
  have hdrop := hlim.comp hidx
  apply Metric.tendsto_nhds.mpr
  intro ε he
  have hhalf := half_pos he
  obtain ⟨c,hc,hd⟩ := finite_bias hb x hr g hg hz hhalf
  have hdecay := (polynomial_exp_decay hc r E).const_mul (2 * (C : ℝ))
  have hrest := hdrop.add hdecay
  rw [mul_zero, add_zero] at hrest
  filter_upwards [eventually_gt_atTop (0 : ℕ), hidx.eventually hcap,
      hrest.eventually (gt_mem_nhds hhalf)] with m hm hcapm hsmall
  have hbound := hd m (C * (r*m)^E) hm (keep (r*m))
    (by simpa only [horizon, pow_mul] using hsub (r*m)) hcapm
  have hrem :
      (((range (b ^ (r*m)) \ keep (r*m)).card : ℝ) / ↑(b ^ (r*m))) +
      2 * (C : ℝ) * (((r*m : ℕ) : ℝ)^E / Real.exp (c * m)) < ε / 2 := hsmall
  have hnorm : 0 ≤ mean (horizon b r m) (fun i =>
      |blockAvg r m (fun n => g (digits hb x r n)) i|) := by
    unfold mean
    exact div_nonneg (sum_nonneg fun _ _ => abs_nonneg _) (Nat.cast_nonneg _)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnorm]
  refine hbound.trans_lt ?_
  have h₂ : ε / 2 + ((((range (b ^ (r*m)) \ keep (r*m)).card : ℝ) / ↑(b ^ (r*m))) +
      2 * (C : ℝ) * (((r*m : ℕ) : ℝ)^E / Real.exp (c * m))) < ε := by linarith
  simpa only [horizon, pow_mul, Nat.cast_mul, Nat.cast_pow, mul_div_assoc, mul_assoc]
    using h₂

/-- Bounded observables of a fixed digit block with uniform mean zero. -/
theorem observable_limit {b r : ℕ} {hb : 2 ≤ b} {x : ℝ} (hr : 0 < r)
    (hx : Trimmed hb x) (g : Word b r → ℝ)
    (hg : ∀ a, |g a| ≤ 1) (hz : ∑ a, g a = 0) :
    Tendsto (fun n => mean n (fun i => g (digits hb x r i))) atTop (𝓝 0) :=
  transfer hb hr (fun i => hg (digits hb x r i)) (grid_bias_zero hr hx g hg hz)

/-- BX12 with the same word test as the upstream definition, also at length zero. -/
theorem normal_of_trimmed {b : ℕ} {hb : 2 ≤ b} {x : ℝ} (hx : Trimmed hb x) :
    IsNormalInBase b x := by
  intro r w hw
  by_cases hr : r = 0
  · subst r
    exact emptyFreq b x w
  have hr' : 0 < r := Nat.pos_of_ne_zero hr
  let v : Word b r := fun j => ⟨w j, hw j⟩
  let p := 1 / (b : ℝ)^r
  let g : Word b r → ℝ := fun a => (if a = v then (1 : ℝ) else 0) - p
  have hb' : (1 : ℝ) ≤ b := by exact_mod_cast (show 1 ≤ b by omega)
  have hpow : (1 : ℝ) ≤ (b : ℝ)^r := one_le_pow₀ hb'
  have hpos : (0 : ℝ) < (b : ℝ)^r := by linarith
  have hp : 0 ≤ p := div_nonneg zero_le_one hpos.le
  have hp' : p ≤ 1 := (div_le_one hpos).mpr hpow
  have hg (a : Word b r) : |g a| ≤ 1 := by
    unfold g
    split <;> apply abs_le.mpr <;> constructor <;> linarith
  have hz : ∑ a, g a = 0 := by
    unfold g
    rw [sum_sub_distrib]
    have hcard : Fintype.card (Word b r) = b ^ r := by simp [Word, Fintype.card_fun]
    rw [sum_const, card_univ, hcard, nsmul_eq_mul, Nat.cast_pow]
    have hone : (∑ a : Word b r, if a = v then (1 : ℝ) else 0) = 1 := by simp
    rw [hone, show p = 1 / (b : ℝ)^r from rfl, mul_one_div, div_self hpos.ne', sub_self]
  exact wordFreq (hb := hb) w hw (observable_limit hr' hx g hg hz)

end AlgebraicNormality.Analytic
end
