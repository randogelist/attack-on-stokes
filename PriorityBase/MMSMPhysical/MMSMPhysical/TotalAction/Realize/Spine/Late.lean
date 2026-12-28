import MMSMPhysical.TotalAction.Realize.Spine.LateBounds

/-!
BX35. The Fourier analysis enters via limits on bounded rescaled balls,
exhaustion of the limiting integral and the dyadic large-frequency bound.
The exponent conversion and action asymptotic are proved from these data.
-/
noncomputable section
open Filter MeasureTheory Set Topology
open scoped ENNReal

namespace MMSMPhysical.TotalAction.Realize.Late

set_option autoImplicit false
set_option maxHeartbeats 2400000

variable {ν L T : ℝ} {d : ℕ} {R : ℝ → ℝ} {q : ℝ → ℝ≥0∞}

/-- For the intended realization ball m t is the weighted square integral
of the rescaled velocity on |y| ≤ 2^m √(2K), including the Jacobian.
Mass m is the analogous integral of the limiting Fourier profile.
The threshold in t in the last field may depend on the ball. -/
structure Profile (d : ℕ) (R : ℝ → ℝ) (L : ℝ) where
  ball : ℕ → ℝ → ℝ
  mass : ℕ → ℝ
  ball_limit : ∀ m, Tendsto (ball m) atTop (𝓝 (mass m))
  mass_limit : Tendsto mass atTop (𝓝 L)
  remainder : ∃ C : ℝ, ∀ m : ℕ, ∀ᶠ t : ℝ in atTop,
    |t ^ ((d : ℝ) + 1/2) * R t - ball m t| ≤ C * (1/2 : ℝ)^m

/-- Truncate first and send the physical time to infinity second. -/
theorem Profile.charge_limit (p : Profile d R L) :
    Tendsto (fun t : ℝ => t ^ ((d : ℝ) + 1/2) * R t) atTop (𝓝 L) := by
  obtain ⟨C, hC⟩ := p.remainder
  have hd : Tendsto (fun n : ℕ => C * (1 / 2 : ℝ)^n) atTop (𝓝 0) := by
    have hh := tendsto_pow_atTop_nhds_zero_of_lt_one
      (show 0 ≤ (1/2 : ℝ) by norm_num) (by norm_num)
    simpa only [mul_zero] using hh.const_mul C
  refine Metric.tendsto_nhds.mpr ?_
  intro ε he
  have he3 : 0 < ε / 3 := by positivity
  obtain ⟨m, hm, hm'⟩ := ((hd.eventually (gt_mem_nhds he3)).and
    (Metric.tendsto_nhds.mp p.mass_limit _ he3)).exists
  filter_upwards [hC m, Metric.tendsto_nhds.mp (p.ball_limit m) _ he3] with t ht ht'
  rw [Real.dist_eq] at hm' ht' ⊢
  have h₁ := abs_lt.mp (ht.trans_lt hm)
  have h₂ := abs_lt.mp ht'
  have h₃ := abs_lt.mp hm'
  exact abs_lt.mpr ⟨by linarith only [h₁.1, h₂.1, h₃.1],
    by linarith only [h₁.2, h₂.2, h₃.2]⟩

/-- If the scaled derivative has a limit, comparison from either side
gives the exact leading coefficient of the remaining primitive. -/
theorem power_limit {m A B : ℝ} {F f : ℝ → ℝ}
    (hm : 0 < m) (hF : ∀ x, 0 < x → HasDerivAt F (f x) x)
    (hf : Tendsto F atTop (𝓝 A))
    (h : Tendsto (fun x : ℝ => f x * x ^ (m + 1) / m) atTop (𝓝 B)) :
    Tendsto (fun x : ℝ => x ^ m * (A - F x)) atTop (𝓝 B) := by
  refine tendsto_order.mpr ⟨?_, ?_⟩
  · intro a ha
    obtain ⟨c, hac, hcb⟩ := exists_between ha
    obtain ⟨N, hN⟩ := eventually_atTop.mp (h.eventually (lt_mem_nhds hcb))
    filter_upwards [eventually_ge_atTop N, eventually_gt_atTop (0 : ℝ)] with x hx hx0
    have hneg (z : ℝ) (hz : x ≤ z) : (-f z) * z ^ (m + 1) / m ≤ -c := by
      rw [neg_mul, neg_div]
      have hz' : c < f z * z ^ (m + 1) / m := hN z (hx.trans hz)
      exact neg_le_neg hz'.le
    have hu := power_upper (F := fun z => -F z) (f := fun z => -f z) hm hx0
      (fun z hz => (hF z (hx0.trans_le hz)).neg) hf.neg hneg
    exact hac.trans_le (by linarith only [hu])
  · intro a ha
    obtain ⟨c, hbc, hca⟩ := exists_between ha
    obtain ⟨N, hN⟩ := eventually_atTop.mp (h.eventually (gt_mem_nhds hbc))
    filter_upwards [eventually_ge_atTop N, eventually_gt_atTop (0 : ℝ)] with x hx hx0
    exact lt_of_le_of_lt (power_upper (f := f) hm hx0
      (fun z hz => hF z (hx0.trans_le hz)) hf (fun z hz =>
        le_of_lt (show f z * z ^ (m + 1) / m < c from hN z (hx.trans hz)))) hca

/-- Formula (74) for the actual r4 cost and supremum of windows. -/
theorem tail_limit (hd : 5 ≤ d) (hv : 0 < ν)
    (hc : ContinuousOn R (Ici 0))
    (hq : ∀ t, 0 ≤ t → q t = ENNReal.ofReal (R t ^ 2))
    (hf : total (series ν ⊤ q) < ⊤) (p : Profile d R L) :
    Tendsto (fun t : ℝ => t ^ (2*d) *
      ((total (series ν ⊤ q)).toReal - (cost ν ⊤ q t).toReal)) atTop
      (𝓝 (L ^ 2 / (2 * (d : ℝ) * ν ^ 3))) := by
  have hd' : 0 < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  let m := 2 * (d : ℝ)
  have hm : 0 < m := mul_pos (by norm_num) hd'
  have hlim : Tendsto (fun x : ℝ => R x ^ 2 / ν ^ 3 * x ^ (m + 1) / m)
      atTop (𝓝 (L ^ 2 / (m * ν ^ 3))) := by
    have hs := (p.charge_limit.pow 2).div_const (m * ν ^ 3)
    refine hs.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    change (x ^ ((d : ℝ) + 1/2) * R x) ^ 2 / (m * ν ^ 3) =
       R x ^ 2 / ν ^ 3 * x ^ (m + 1) / m
    have he : x ^ (m + 1) = (x ^ ((d : ℝ) + 1/2)) ^ 2 := by
      rw [show m + 1 = ((d : ℝ) + 1/2) * 2 by unfold m; ring,
        Real.rpow_mul hx.le, Real.rpow_two]
    rw [he]
    field_simp <;> ring
  have h := power_limit (f := fun x => R x ^ 2 / ν ^ 3) hm
    (fun x hx => cost_deriv hv hc hq hx) (cost_limit hf) hlim
  have hm' : m = ((2 * d : ℕ) : ℝ) := by simp [m]
  refine h.congr' (Eventually.of_forall fun x => ?_)
  rw [hm', Real.rpow_natCast]

/-- At the torus rate β = 16π²ν, comparison with an exponential primitive
gives the claimed upper bound with its explicit integrated coefficient. -/
theorem torus_tail {β C : ℝ} (hv : 0 < ν) (hβ : 0 < β)
    (hc : ContinuousOn R (Ici 0))
    (hq : ∀ t, 0 ≤ t → q t = ENNReal.ofReal (R t ^ 2))
    (hf : total (series ν ⊤ q) < ⊤) (ht : 0 < T)
    (h : ∀ t, T ≤ t → R t ^ 2 ≤ C * Real.exp (-(β*t))) :
    (total (series ν ⊤ q)).toReal - (cost ν ⊤ q T).toReal ≤
      C / (β * ν ^ 3) * Real.exp (-(β*T)) := by
  let G := fun x : ℝ => -(C / (β * ν ^ 3)) * Real.exp (-(β*x))
  let g := fun x : ℝ => C * Real.exp (-(β*x)) / ν ^ 3
  have hg (x : ℝ) (_ : T ≤ x) : HasDerivAt G (g x) x := by
    have hl : HasDerivAt (fun z : ℝ => -(β*z)) (-β) x := by
      simpa only [mul_one] using! ((hasDerivAt_id' x).const_mul β).neg
    have he : g x = -(C / (β * ν ^ 3)) * (Real.exp (-(β*x)) * (-β)) := by
      unfold g
      field_simp <;> ring
    rw [he]
    exact hl.exp.const_mul _
  have hlim : Tendsto G atTop (𝓝 0) := by
    have ha : Tendsto (fun x : ℝ => β*x) atTop atTop :=
      tendsto_atTop.2 fun b => (eventually_ge_atTop (b / β)).mono fun x hx =>
        ((div_le_iff₀ hβ).mp hx).trans_eq (mul_comm _ _)
    have he := Real.tendsto_exp_neg_atTop_nhds_zero.comp ha
    simpa only [G, Function.comp_apply, mul_zero] using he.const_mul (-(C / (β * ν ^ 3)))
  have hu := compare_remaining (dF := fun x => R x ^ 2 / ν ^ 3)
    (fun x hx => cost_deriv hv hc hq (ht.trans_le hx)) hg (cost_limit hf) hlim
    (fun x hx => div_le_div_of_nonneg_right (h x hx) (by positivity))
  unfold G at hu
  rw [zero_sub, neg_mul, neg_neg] at hu
  exact hu

end MMSMPhysical.TotalAction.Realize.Late
end
