import MMSMPhysical.TotalAction.Compact.Spine.Window

/-! Optional strengthening (112). A second use of the power multiplier
controls the unbounded operator on increments by Cauchy–Schwarz. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace BigOperators ENNReal
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 4000

namespace MMSMPhysical.TotalAction.Realize.R05.Compact

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable {ν T : ℝ} {e R : ℝ → ℝ} {d : ℕ} {D : Model H} {u : ℝ → H}

theorem Calculus.polar (c : Calculus H) (p : ℕ) (f g : H) :
    c.moment p f - c.moment p g =
      ⟪c.act (Weight.power p) f + c.act (Weight.power p) g, f - g⟫ := by
  let m := Weight.power p
  have he (v : H) : c.moment p v = ⟪c.act m v,v⟫ :=
    (c.read m v).symm.trans (c.symmetric m v v).symm
  have hc : ⟪c.act m f,g⟫ = ⟪c.act m g,f⟫ :=
    (c.symmetric m f g).trans (real_inner_comm _ _)
  rw [he f,he g,inner_add_left,inner_sub_right,inner_sub_right,hc]
  ring

theorem Calculus.power_increment (c : Calculus H) (p : ℕ) (f g : H) :
    ‖c.act (Weight.power p) f - c.act (Weight.power p) g‖ ^ 2 ≤
      ‖f-g‖ * (‖c.act (Weight.power (p+p)) f‖ + ‖c.act (Weight.power (p+p)) g‖) := by
  rw [← map_sub, ← real_inner_self_eq_norm_sq, c.symmetric, c.product, Weight.pow_mul,
    map_sub]
  exact ((le_abs_self _).trans (abs_real_inner_le_norm _ _)).trans
    (mul_le_mul_of_nonneg_left (norm_sub_le _ _) (norm_nonneg _))

namespace Readings

theorem power_bound (w : Readings D d ν T u e R) (p : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ t ∈ Icc (0 : ℝ) T, ‖D.spec.act (Weight.power p) (u t)‖ ≤ B := by
  obtain ⟨K,_,hk⟩ := w.bounds (p+p)
  refine ⟨Real.sqrt K, Real.sqrt_nonneg _, fun t ht => ?_⟩
  have he := Real.sqrt_le_sqrt (hk t ht)
  rwa [← D.spec.power_norm p,Real.sqrt_sq (norm_nonneg _)] at he

theorem charge_bound (w : Readings D d ν T u e R) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s ∈ Icc (0 : ℝ) T, ∀ t ∈ Icc (0 : ℝ) T,
      |R s - R t| ≤ C * |s-t| := by
  obtain ⟨B,hB,hb⟩ := w.power_bound (d-1)
  obtain ⟨L,hL,hl⟩ := D.force_bound ν w.bounds
  refine ⟨(B+B)*L,by positivity,fun s hs t ht => ?_⟩
  rw [w.charge s hs,w.charge t ht,D.spec.polar,mul_assoc]
  exact (abs_real_inner_le_norm _ _).trans
    (mul_le_mul ((norm_add_le _ _).trans (add_le_add (hb s hs) (hb t ht)))
      (w.weak.increment (fun r hr => hl r (Ioo_subset_Icc_self hr)) ht hs)
      (norm_nonneg _) (by positivity))

private theorem remainder_zero (w : Readings D d ν T u e R)
    (p : ℕ) {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) T) :
    Tendsto (fun h : ℝ => ⟪D.spec.act (Weight.power p) (u (r+h)) -
      D.spec.act (Weight.power p) (u r), velocitySlope u r h⟫) (𝓝[≠] 0) (𝓝 0) := by
  obtain ⟨B,hB,hb⟩ := w.power_bound (p+p)
  obtain ⟨L,hL,hl⟩ := D.force_bound ν w.bounds
  have hi : Tendsto (fun h : ℝ => h) (𝓝[≠] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have ha : Tendsto (fun h : ℝ => r+h) (𝓝[≠] 0) (𝓝 (r+0)) := tendsto_const_nhds.add hi
  rw [add_zero] at ha
  have hin : ∀ᶠ h : ℝ in 𝓝[≠] 0, r+h ∈ Ioo (0 : ℝ) T :=
    ha.eventually (show ∀ᶠ t : ℝ in 𝓝 r, t ∈ Ioo (0 : ℝ) T from Ioo_mem_nhds hr.1 hr.2)
  have he : Tendsto (fun h : ℝ => Real.sqrt (L * |h| * (B+B)) * L)
      (𝓝[≠] 0) (𝓝 0) := by
    have hz : Tendsto (fun h : ℝ => L * |h| * (B+B)) (𝓝[≠] 0) (𝓝 (L * |(0:ℝ)| * (B+B))) :=
      (tendsto_const_nhds.mul hi.abs).mul tendsto_const_nhds
    have hc : Tendsto (fun _ : ℝ => L) (𝓝[≠] (0 : ℝ)) (𝓝 L) := tendsto_const_nhds
    simpa only [abs_zero,mul_zero,zero_mul,Real.sqrt_zero] using (hz.sqrt.mul hc)
  refine Metric.tendsto_nhds.mpr ?_
  intro ε hε
  filter_upwards [hin,self_mem_nhdsWithin,Metric.tendsto_nhds.mp he ε hε] with h ht hn hh
  have hn' : h ≠ 0 := hn
  have h₁ := Ioo_subset_Icc_self hr
  have h₂ := Ioo_subset_Icc_self ht
  have hu := w.weak.increment (C := L) (fun t h => hl t (Ioo_subset_Icc_self h)) h₁ h₂
  rw [add_sub_cancel_left] at hu
  have hs : ‖velocitySlope u r h‖ ≤ L := by
    rw [velocitySlope,norm_smul,Real.norm_eq_abs,abs_inv]
    refine (mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ |h|⁻¹)).trans_eq ?_
    rw [mul_left_comm,inv_mul_cancel₀ (abs_pos.mpr hn').ne',mul_one]
  have hm := Real.sqrt_le_sqrt ((D.spec.power_increment p (u (r+h)) (u r)).trans
    (mul_le_mul hu (add_le_add (hb _ h₂) (hb _ h₁)) (by positivity) (by positivity)))
  rw [Real.sqrt_sq (norm_nonneg _)] at hm
  rw [Real.dist_eq,sub_zero] at hh ⊢
  exact ((abs_real_inner_le_norm _ _).trans
    (mul_le_mul hm hs (norm_nonneg _) (Real.sqrt_nonneg _))).trans_lt
      ((le_abs_self _).trans_lt hh)

theorem charge_deriv (w : Readings D d ν T u e R) {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) T) :
    HasDerivAt R (2 * ⟪D.spec.act (Weight.power (d-1)) (u r), D.force ν (u r)⟫) r := by
  let A := D.spec.act (Weight.power (d-1))
  have h : Tendsto (fun h : ℝ => 2 * ⟪A (u r),velocitySlope u r h⟫ +
      ⟪A (u (r+h)) - A (u r),velocitySlope u r h⟫) (𝓝[≠] 0)
      (𝓝 (2 * ⟪A (u r),D.force ν (u r)⟫ + 0)) :=
    (tendsto_const_nhds.mul (w.weak.pair_limit (A (u r)) hr)).add
      (w.remainder_zero (d-1) hr)
  rw [add_zero] at h
  have ha : Tendsto (fun h : ℝ => r+h) (𝓝[≠] 0) (𝓝 (r+0)) :=
    tendsto_const_nhds.add (tendsto_id.mono_left nhdsWithin_le_nhds)
  rw [add_zero] at ha
  have hin : ∀ᶠ h : ℝ in 𝓝[≠] 0, r+h ∈ Ioo (0 : ℝ) T :=
    ha.eventually (show ∀ᶠ t : ℝ in 𝓝 r, t ∈ Ioo (0 : ℝ) T from Ioo_mem_nhds hr.1 hr.2)
  apply hasDerivAt_iff_tendsto_slope_zero.mpr
  apply h.congr'
  filter_upwards [hin] with δ hδ
  rw [w.charge (r+δ) (Ioo_subset_Icc_self hδ),w.charge r (Ioo_subset_Icc_self hr),
    D.spec.polar,smul_eq_mul,inner_add_left,inner_sub_left,velocitySlope,
    real_inner_smul_right,real_inner_smul_right]
  unfold A
  ring

end Readings
end MMSMPhysical.TotalAction.Realize.R05.Compact
end
