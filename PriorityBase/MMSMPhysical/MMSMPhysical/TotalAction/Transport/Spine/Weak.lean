import MMSMPhysical.TotalAction.Realize.Spine.Mask
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.InnerProductSpace.Continuous

/-!
BX37, (80)–(82). H is the real solenoidal space. F represents the
right hand side against these tests, so an ambient pressure gradient
has no contribution. Only scalar derivatives on a dense set enter.
-/
noncomputable section
open Set Filter Topology
open scoped RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 4000

namespace MMSMPhysical.TotalAction.Realize.R05

/-- Weak equation on a compact strip. The bound is required only in
the interior. A finite bound can always be increased to be positive. -/
structure WeakFlow (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (u F : ℝ → H) (T : ℝ) : Prop where
  bound : ∃ C : ℝ, 0 < C ∧ ∀ t ∈ Ioo (0 : ℝ) T, ‖F t‖ ≤ C
  tests : Dense {φ : H | ContinuousOn (fun t => ⟪φ, u t⟫) (Icc 0 T) ∧
    ∀ t ∈ Ioo (0 : ℝ) T, HasDerivAt (fun x => ⟪φ, u x⟫) ⟪φ, F t⟫ t}

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable {u F : ℝ → H} {C T r s : ℝ}

/-- Assemble the weak equation from a specified dense test space. -/
theorem WeakFlow.of_tests (S : Set H) (hS : Dense S)
    (hC : ∀ t ∈ Ioo (0 : ℝ) T, ‖F t‖ ≤ C)
    (hc : ∀ φ ∈ S, ContinuousOn (fun t => ⟪φ, u t⟫) (Icc 0 T))
    (hd : ∀ φ ∈ S, ∀ t ∈ Ioo (0 : ℝ) T,
      HasDerivAt (fun x => ⟪φ, u x⟫) ⟪φ, F t⟫ t) :
    WeakFlow H u F T := by
  refine ⟨⟨max C 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _),
    fun t ht => (hC t ht).trans (le_max_left _ _)⟩, ?_⟩
  exact hS.mono (fun φ hφ => ⟨hc φ hφ, hd φ hφ⟩)

/-- The scalar mean value estimate extends to the velocity increment
itself by closedness of the pairing inequality in its test argument. -/
private theorem WeakFlow.ordered (p : WeakFlow H u F T)
    (hF : ∀ t ∈ Ioo (0 : ℝ) T, ‖F t‖ ≤ C)
    (hr : r ∈ Icc (0 : ℝ) T) (hs : s ∈ Icc (0 : ℝ) T) (hrs : r < s) :
    ‖u s - u r‖ ≤ C * (s - r) := by
  let A := {v : H | |⟪v, u s - u r⟫| ≤ ‖v‖ * (C * (s - r))}
  have hclosed : IsClosed A :=
    isClosed_le (f := fun v : H => |⟪v, u s - u r⟫|)
      (g := fun v : H => ‖v‖ * (C * (s - r)))
      (continuous_id.inner (𝕜 := ℝ) continuous_const).abs
      (continuous_id.norm.mul continuous_const)
  have he : u s - u r ∈ A := by
    refine closure_minimal ?_ hclosed (p.tests (u s - u r))
    intro φ hφ
    have hsub : Ioo r s ⊆ Ioo (0 : ℝ) T := Ioo_subset_Ioo hr.1 hs.2
    obtain ⟨t, ht, he⟩ := exists_hasDerivAt_eq_slope
      (fun x => ⟪φ, u x⟫) (fun x => ⟪φ, F x⟫) hrs
      (hφ.1.mono (Icc_subset_Icc hr.1 hs.2))
      (fun x hx => hφ.2 x (hsub hx))
    have heq : ⟪φ, u s - u r⟫ = ⟪φ, F t⟫ * (s - r) := by
      rw [inner_sub_right]
      exact ((eq_div_iff (sub_ne_zero.mpr hrs.ne')).mp he).symm
    change |⟪φ, u s - u r⟫| ≤ ‖φ‖ * (C * (s - r))
    rw [heq, abs_mul, abs_of_pos (sub_pos.mpr hrs), ← mul_assoc]
    exact mul_le_mul_of_nonneg_right ((abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_left (hF t (hsub ht)) (norm_nonneg φ))) (sub_nonneg.mpr hrs.le)
  change |⟪u s - u r, u s - u r⟫| ≤ ‖u s - u r‖ * (C * (s - r)) at he
  rw [real_inner_self_eq_norm_sq, abs_of_nonneg (sq_nonneg _)] at he
  have hC : 0 ≤ C := by
    obtain ⟨t, ht⟩ := exists_between hrs
    exact (norm_nonneg _).trans (hF t ⟨hr.1.trans_lt ht.1, ht.2.trans_le hs.2⟩)
  rcases (norm_nonneg (u s - u r)).eq_or_lt with hz | hp
  · rw [← hz]
    exact mul_nonneg hC (sub_nonneg.mpr hrs.le)
  · rw [sq] at he
    exact le_of_mul_le_mul_left he hp

theorem WeakFlow.increment (p : WeakFlow H u F T)
    (hF : ∀ t ∈ Ioo (0 : ℝ) T, ‖F t‖ ≤ C)
    (hr : r ∈ Icc (0 : ℝ) T) (hs : s ∈ Icc (0 : ℝ) T) :
    ‖u s - u r‖ ≤ C * |s - r| := by
  rcases lt_trichotomy r s with h | h | h
  · rw [abs_of_pos (sub_pos.mpr h)]
    exact p.ordered hF hr hs h
  · subst s
    simp
  · rw [norm_sub_rev, abs_sub_comm, abs_of_pos (sub_pos.mpr h)]
    exact p.ordered hF hs hr h

theorem WeakFlow.continuous (p : WeakFlow H u F T) :
    ContinuousOn u (Icc 0 T) := by
  obtain ⟨C, hC, hF⟩ := p.bound
  intro r hr
  refine Metric.continuousWithinAt_iff.mpr ?_
  intro ε hε
  refine ⟨ε / C, div_pos hε hC, ?_⟩
  intro s hs hδ
  rw [Real.dist_eq] at hδ
  rw [dist_eq_norm]
  exact (p.increment hF hr hs).trans_lt (by
    rw [mul_comm]
    exact (lt_div_iff₀ hC).mp hδ)

theorem WeakFlow.kinetic (p : WeakFlow H u F T) :
    ContinuousOn (fun t => ‖u t‖ ^ 2) (Icc 0 T) :=
  p.continuous.norm.pow 2

/-- The velocity difference quotient need not have a strong limit. -/
def velocitySlope (u : ℝ → H) (r h : ℝ) : H :=
  h⁻¹ • (u (r + h) - u r)

private theorem WeakFlow.slope_bound (p : WeakFlow H u F T)
    (hF : ∀ t ∈ Ioo (0 : ℝ) T, ‖F t‖ ≤ C) (hr : r ∈ Ioo (0 : ℝ) T) :
    ∀ᶠ h : ℝ in 𝓝[≠] 0, ‖velocitySlope u r h‖ ≤ C := by
  have hi : Tendsto (fun h : ℝ => h) (𝓝[≠] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have ha : Tendsto (fun h : ℝ => r + h) (𝓝[≠] 0) (𝓝 (r + 0)) :=
    tendsto_const_nhds.add hi
  rw [add_zero] at ha
  have hin : ∀ᶠ h : ℝ in 𝓝[≠] 0, r + h ∈ Ioo (0 : ℝ) T :=
    ha.eventually (show ∀ᶠ t : ℝ in 𝓝 r, t ∈ Ioo (0 : ℝ) T from Ioo_mem_nhds hr.1 hr.2)
  filter_upwards [hin, self_mem_nhdsWithin] with h ht hh
  have hn : h ≠ 0 := hh
  have hu := p.increment hF (Ioo_subset_Icc_self hr) (Ioo_subset_Icc_self ht)
  rw [add_sub_cancel_left] at hu
  rw [velocitySlope, norm_smul, Real.norm_eq_abs, abs_inv]
  refine (mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ |h|⁻¹)).trans_eq ?_
  rw [mul_left_comm, inv_mul_cancel₀ (abs_pos.mpr hn).ne', mul_one]

/-- Density extends the scalar derivative to every fixed vector. The
two approximation errors use the same uniform constant. -/
theorem WeakFlow.pair_limit (p : WeakFlow H u F T) (v : H)
    (hr : r ∈ Ioo (0 : ℝ) T) :
    Tendsto (fun h : ℝ => ⟪v, velocitySlope u r h⟫) (𝓝[≠] 0) (𝓝 ⟪v, F r⟫) := by
  obtain ⟨C, hC, hF⟩ := p.bound
  refine Metric.tendsto_nhds.mpr ?_
  intro ε hε
  obtain ⟨φ, hφ, hδ⟩ := Metric.mem_closure_iff.mp (p.tests v)
    (ε / 4 / C) (by positivity)
  rw [dist_eq_norm] at hδ
  have small (w : H) (hw : ‖w‖ ≤ C) : |⟪v - φ, w⟫| < ε / 4 :=
    (abs_real_inner_le_norm _ _).trans_lt
      ((mul_le_mul_of_nonneg_left hw (norm_nonneg _)).trans_lt ((lt_div_iff₀ hC).mp hδ))
  have test : Tendsto (fun h : ℝ => ⟪φ, velocitySlope u r h⟫)
      (𝓝[≠] 0) (𝓝 ⟪φ, F r⟫) := by
    simpa only [velocitySlope, real_inner_smul_right, inner_sub_right, smul_eq_mul] using
      (hφ.2 r hr).tendsto_slope_zero
  filter_upwards [p.slope_bound hF hr,
    Metric.tendsto_nhds.mp test (ε / 2) (by positivity)] with h hb he
  have h₁ := small _ hb
  have h₂ := small _ (hF r hr)
  rw [inner_sub_left] at h₁ h₂
  rw [Real.dist_eq] at he ⊢
  obtain ⟨ha, hb'⟩ := abs_lt.mp h₁
  obtain ⟨hc, hd⟩ := abs_lt.mp h₂
  obtain ⟨he', hf⟩ := abs_lt.mp he
  exact abs_lt.mpr ⟨by linarith only [ha, hd, he'], by linarith only [hb', hc, hf]⟩

private theorem WeakFlow.remainder (p : WeakFlow H u F T) (P : H →L[ℝ] H)
    (orth : ∀ x y, ⟪P x, P y⟫ = ⟪P x, y⟫) (hr : r ∈ Ioo (0 : ℝ) T) :
    Tendsto (fun h : ℝ => h * ‖P (velocitySlope u r h)‖ ^ 2) (𝓝[≠] 0) (𝓝 0) := by
  obtain ⟨C, hC, hF⟩ := p.bound
  have hi : Tendsto (fun h : ℝ => h) (𝓝[≠] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  refine Metric.tendsto_nhds.mpr ?_
  intro ε hε
  have hC2 : 0 < C ^ 2 := by positivity
  filter_upwards [p.slope_bound hF hr,
    Metric.tendsto_nhds.mp hi (ε / C ^ 2) (div_pos hε hC2)] with h hb he
  rw [Real.dist_eq, sub_zero] at he
  have hsq : |‖P (velocitySlope u r h)‖ ^ 2| = ‖P (velocitySlope u r h)‖ ^ 2 :=
    abs_of_nonneg (sq_nonneg _)
  rw [Real.dist_eq, sub_zero, abs_mul, hsq]
  have hs := (mask_contract P orth _).trans (pow_le_pow_left₀ (norm_nonneg _) hb 2)
  exact (mul_le_mul_of_nonneg_left hs (abs_nonneg h)).trans_lt ((lt_div_iff₀ hC2).mp he)

/-- Equation (81). The mask is frozen for the whole difference quotient. -/
theorem WeakFlow.masked (p : WeakFlow H u F T) (P : H →L[ℝ] H)
    (orth : ∀ x y, ⟪P x, P y⟫ = ⟪P x, y⟫) {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) T) :
    HasDerivAt (fun t => ‖P (u t)‖ ^ 2) (2 * ⟪P (u r), F r⟫) r := by
  have ht : Tendsto (fun h : ℝ => 2 * ⟪P (u r), velocitySlope u r h⟫ +
      h * ‖P (velocitySlope u r h)‖ ^ 2) (𝓝[≠] 0) (𝓝 (2 * ⟪P (u r), F r⟫ + 0)) :=
    (tendsto_const_nhds.mul (p.pair_limit (P (u r)) hr)).add (p.remainder P orth hr)
  rw [add_zero] at ht
  apply hasDerivAt_iff_tendsto_slope_zero.mpr
  apply ht.congr'
  filter_upwards [self_mem_nhdsWithin] with h hh
  have hn : h ≠ 0 := hh
  have hu : u (r + h) = u r + h • velocitySlope u r h := by
    rw [velocitySlope, smul_smul, mul_inv_cancel₀ hn, one_smul, add_comm (u r), sub_add_cancel]
  rw [smul_eq_mul, hu, map_add, map_smul, norm_add_sq_real, real_inner_smul_right,
    orth, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  field_simp <;> ring

/-- Identity-mask case of (81), prior to spatial integration by parts. -/
theorem WeakFlow.energy (p : WeakFlow H u F T) (hr : r ∈ Ioo (0 : ℝ) T) :
    HasDerivAt (fun t => ‖u t‖ ^ 2) (2 * ⟪u r, F r⟫) r :=
  p.masked (ContinuousLinearMap.id ℝ H) (fun _ _ => rfl) hr

end MMSMPhysical.TotalAction.Realize.R05
end
