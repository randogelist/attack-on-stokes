import RiemannWetzel.Spine.Products

/-!
# BX06. Centered maximum modulus and transfer of order

Each numerator has the form (s − 1/2)² + bᵢ with bᵢ positive. On a given
circle the positive real endpoint maximizes every factor simultaneously.
After passing to the product, real-axis normalization suffices to transfer
the growth bound to the entire circle.
-/

noncomputable section
namespace RiemannWetzel.Spectrum

open Filter Set
open scoped Topology BigOperators
set_option autoImplicit false

private theorem factor_radial_le {D : Spectrum} {b : Config}
    (hb : D.Box b) {r : ℝ} {s : ℂ} (hs : ‖s - half‖ = r) (i : ℕ) :
    ‖D.factor b s i‖ ≤ ‖D.factor b (half + (r : ℂ)) i‖ := by
  have hp : 0 ≤ b i := (D.a_pos i).le.trans (hb i).1
  have hsum : 0 ≤ r^2 + b i := add_nonneg (sq_nonneg _) hp
  rw [factor, factor, norm_div, norm_div,
    show half + (r : ℂ) - half = (r : ℂ) by ring]
  apply div_le_div_of_nonneg_right _ (norm_nonneg _)
  refine (norm_add_le _ _).trans ?_
  rw [norm_pow, hs, Complex.norm_of_nonneg hp, ← Complex.ofReal_pow,
    ← Complex.ofReal_add, Complex.norm_of_nonneg hsum]

/-- The factorwise bound survives passage to the two infinite products.
It includes zero factors and the radius zero. -/
theorem curve_radial_le {D : Spectrum} {b : Config} (hb : D.Box b)
    {r : ℝ} {s : ℂ} (hs : ‖s - half‖ = r) :
    ‖D.curve b s‖ ≤ ‖D.curve b (half + (r : ℂ))‖ := by
  rw [curve, curve, norm_mul, norm_mul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  refine le_of_tendsto_of_tendsto'
    (D.factor_product hb s).tendsto_prod_tprod_nat.norm
    (D.factor_product hb (half + (r : ℂ))).tendsto_prod_tprod_nat.norm ?_
  intro n
  rw [norm_prod, norm_prod]
  exact Finset.prod_le_prod (fun _ _ => norm_nonneg _)
    (fun i _ => factor_radial_le hb hs i)

/-- Equation (18), in the literal maximum-modulus convention of RW00. -/
theorem curve_circle {D : Spectrum} {b : Config} (hb : D.Box b)
    {r : ℝ} (hr : 0 ≤ r) :
    maxCircle (D.curve b) r = ‖D.curve b (half + (r : ℂ))‖ := by
  let S := (fun z : ℂ => ‖D.curve b z‖) '' Metric.sphere half r
  have hm : ‖D.curve b (half + (r : ℂ))‖ ∈ S := by
    refine ⟨half + (r : ℂ), ?_, rfl⟩
    rw [Metric.mem_sphere, dist_eq_norm,
      show half + (r : ℂ) - half = (r : ℂ) by ring, Complex.norm_of_nonneg hr]
  have hu : ∀ y ∈ S, y ≤ ‖D.curve b (half + (r : ℂ))‖ := by
    rintro _ ⟨s, hs, rfl⟩
    exact curve_radial_le hb (by simpa only [Metric.mem_sphere, dist_eq_norm] using hs)
  change sSup S = _
  exact le_antisymm (csSup_le ⟨_, hm⟩ hu) (le_csSup ⟨_, hu⟩ hm)

/-- A bound of size O(r) about the main term r log(r)/2 gives a true
limit for the quotient defining order. In particular it is bounded above
on a final interval, as required by the definition in Common. -/
theorem orderOne_of_circle_growth {f : Fn}
    (hg : ∃ C : ℝ, 0 < C ∧ ∀ᶠ r : ℝ in atTop,
      |Real.log (maxCircle f r) - r / 2 * Real.log r| ≤ C * r) : OrderOne f := by
  obtain ⟨C, _, hc⟩ := hg
  let q := fun r : ℝ => Real.log (Real.log (maxCircle f r)) / Real.log r
  have hb : ∀ᶠ r : ℝ in atTop, 1 ≤ q r ∧
      q r ≤ 1 + Real.log (Real.log r) / Real.log r := by
    filter_upwards [hc, eventually_gt_atTop (1 : ℝ),
      Real.tendsto_log_atTop.eventually (eventually_ge_atTop (2 * (C + 1)))]
      with r h hr hlog
    obtain ⟨ha, hb⟩ := abs_le.mp h
    have hr₀ : 0 < r := zero_lt_one.trans hr
    have hlog₀ : 0 < Real.log r := Real.log_pos hr
    have hm := mul_le_mul_of_nonneg_left hlog hr₀.le
    have hl : r ≤ Real.log (maxCircle f r) := by linarith
    have hu : Real.log (maxCircle f r) ≤ r * Real.log r := by linarith
    constructor
    · change 1 ≤ Real.log (Real.log (maxCircle f r)) / Real.log r
      rw [le_div_iff₀ hlog₀, one_mul]
      exact Real.log_le_log hr₀ hl
    · have he := Real.log_le_log (hr₀.trans_le hl) hu
      rw [Real.log_mul hr₀.ne' hlog₀.ne'] at he
      refine (div_le_div_of_nonneg_right he hlog₀.le).trans ?_
      rw [add_div, div_self hlog₀.ne']
  have hsmall : Tendsto (fun r : ℝ => Real.log (Real.log r) / Real.log r) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp Real.tendsto_log_atTop
  have hu : Tendsto (fun r : ℝ => 1 + Real.log (Real.log r) / Real.log r)
      atTop (𝓝 1) := by
    simpa only [add_zero] using hsmall.const_add (1 : ℝ)
  have hq : Tendsto q atTop (𝓝 1) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
      (hb.mono fun _ h => h.1) (hb.mono fun _ h => h.2)
  exact ⟨(hq.eventually (gt_mem_nhds (by norm_num : (1 : ℝ) < 2))).mono
    (fun _ h => h.le), hq.limsup_eq⟩

theorem xi_orderOne (hg : XiRayGrowth) : OrderOne xi :=
  orderOne_of_circle_growth (xi_circle_growth hg)

/-- The difference between the logarithmic circle maximum and the
logarithmic real xi value tends to zero. -/
theorem curve_log_comparison {D : Spectrum} {b : Config} (hb : D.Box b)
    (hn : Normalized (D.curve b)) :
    Tendsto (fun r : ℝ => Real.log (maxCircle (D.curve b) r) -
      Real.log (xi ((1/2 + r : ℝ) : ℂ)).re) atTop (𝓝 0) := by
  let q : ℝ → ℝ := fun r =>
    ‖D.curve b ((1/2 + r : ℝ) : ℂ) / xi ((1/2 + r : ℝ) : ℂ)‖
  have hshift : Tendsto (fun r : ℝ => 1/2 + r) atTop atTop := by
    refine tendsto_atTop.2 fun A => ?_
    filter_upwards [eventually_ge_atTop A] with r hr
    linarith
  have hq : Tendsto q atTop (𝓝 1) := by
    unfold Normalized at hn
    simpa only [Function.comp_def, q, norm_one] using (hn.comp hshift).norm
  have ht : Tendsto (fun r => Real.log (q r)) atTop (𝓝 0) := by
    simpa only [Real.log_one] using hq.log one_ne_zero
  apply ht.congr'
  filter_upwards [eventually_ge_atTop (0 : ℝ),
    hq.eventually (lt_mem_nhds (by norm_num : (0 : ℝ) < 1))] with r hr hqr
  let x : ℝ := 1/2 + r
  have hx : (x : ℂ) = half + (r : ℂ) := by simp [x, half]
  have hξ : ‖xi (x : ℂ)‖ = (xi (x : ℂ)).re :=
    (congrArg norm (xi_real x)).trans (Complex.norm_of_nonneg (xi_real_pos x).le)
  have he : maxCircle (D.curve b) r = q r * (xi (x : ℂ)).re := by
    rw [curve_circle hb hr, ← hx]
    change ‖D.curve b (x : ℂ)‖ =
      ‖D.curve b (x : ℂ) / xi (x : ℂ)‖ * (xi (x : ℂ)).re
    rw [norm_div, hξ, div_mul_cancel₀ _ (xi_real_pos x).ne']
  change Real.log (q r) = Real.log (maxCircle (D.curve b) r) - Real.log (xi (x : ℂ)).re
  rw [he, Real.log_mul hqr.ne' (xi_real_pos x).ne', add_sub_cancel_right]

/-- Equation (7) of the real reference plus R05 implies the same
linear error bound on the maximum modulus of each product. -/
theorem curve_circle_growth {D : Spectrum} {b : Config} (hb : D.Box b)
    (hg : XiRayGrowth) (hn : Normalized (D.curve b)) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ r : ℝ in atTop,
      |Real.log (maxCircle (D.curve b) r) - r / 2 * Real.log r| ≤ C * r := by
  obtain ⟨C, hC, hc⟩ := hg
  have ht := curve_log_comparison hb hn
  refine ⟨C + 1, by positivity, ?_⟩
  filter_upwards [hc, eventually_ge_atTop (1 : ℝ),
    ht.eventually (lt_mem_nhds (by norm_num : (-1 : ℝ) < 0)),
    ht.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))] with r h hr hl hu
  obtain ⟨h₁, h₂⟩ := abs_le.mp h
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem curve_orderOne {D : Spectrum} {b : Config} (hb : D.Box b)
    (hg : XiRayGrowth) (hn : Normalized (D.curve b)) : OrderOne (D.curve b) :=
  orderOne_of_circle_growth (curve_circle_growth hb hg hn)

end RiemannWetzel.Spectrum
end
