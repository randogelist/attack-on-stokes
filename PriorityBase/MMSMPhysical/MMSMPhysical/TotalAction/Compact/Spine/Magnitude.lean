import MMSMPhysical.TotalAction.Compact.Spine.Carrier
import MMSMPhysical.TotalAction.Compact.Spine.Pieces
import Mathlib.MeasureTheory.Function.LpSpace.Indicator

/-! BX47. Build scalar amplitudes using the inherited measure.
Only compact inputs need an L¹ estimate. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace BigOperators ENNReal
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 4000

namespace MMSMPhysical.TotalAction.Realize.R05.Compact
namespace Frequencies

set_option backward.isDefEq.respectTransparency false
variable {X : Type} [MeasurableSpace X]

theorem real_pair {σ : Measure X} {f g : X → ℝ} (u v : Lp ℝ 2 σ)
    (hu : ⇑u =ᵐ[σ] f) (hv : ⇑v =ᵐ[σ] g) :
    Integrable (fun x => f x * g x) σ ∧ (∫ x, f x * g x ∂σ) = ⟪u,v⟫ := by
  have he : (fun x => ⟪u x,v x⟫) =ᵐ[σ] fun x => f x * g x := by
    filter_upwards [hu,hv] with x hx hy
    simp only [hx,hy,Real.inner_apply]
  exact ⟨(L2.integrable_inner (𝕜 := ℝ) u v).congr he,
    (integral_congr_ae he.symm).trans (L2.inner_def (𝕜 := ℝ) u v).symm⟩

variable [Zero X] [Neg X] {d : ℕ} (a : Frequencies X d)

def sizeAt (j : ℕ) (f : ↥(a.core)) (x : X) : ℝ :=
  |a.ω x| ^ j * ‖f.val x‖

theorem size_nn (j : ℕ) (f : ↥(a.core)) (x : X) : 0 ≤ a.sizeAt j f x :=
  mul_nonneg (pow_nonneg (abs_nonneg _) _) (norm_nonneg _)

def mag (j : ℕ) (f : ↥(a.core)) : Lp ℝ 2 a.σ :=
  (Lp.memLp (a.calculus.act (Weight.power j) f).val).norm.toLp _

theorem mag_ae (j : ℕ) (f : ↥(a.core)) : ⇑(a.mag j f) =ᵐ[a.σ] a.sizeAt j f := by
  have hu := (Lp.memLp (a.calculus.act (Weight.power j) f).val).norm
  refine hu.coeFn_toLp.trans ?_
  filter_upwards [a.range.coeff_lift (Weight.power j) f] with x hx
  change (a.calculus.act (Weight.power j) f).val x = |a.ω x| ^ j • f.val x at hx
  change ‖(a.calculus.act (Weight.power j) f).val x‖ = |a.ω x| ^ j * ‖f.val x‖
  rw [hx,norm_smul,Real.norm_eq_abs,abs_of_nonneg (pow_nonneg (abs_nonneg _) _)]

theorem mag_sq (j : ℕ) (f : ↥(a.core)) :
    ‖a.mag j f‖ ^ 2 = a.calculus.moment (j+j) f := by
  rw [← real_inner_self_eq_norm_sq,← (real_pair _ _ (a.mag_ae j f) (a.mag_ae j f)).2,
    a.moment]
  apply integral_congr_ae
  exact Eventually.of_forall fun x => by
    simp only [sizeAt,pow_add,sq]
    ring

theorem mag_zero (f : ↥(a.core)) : ‖a.mag 0 f‖ = ‖f‖ := by
  have h : ‖a.mag 0 f‖ ^ 2 = ‖f‖ ^ 2 := (a.mag_sq 0 f).trans (a.calculus.moment_zero f)
  simpa only [Real.sqrt_sq (norm_nonneg _)] using congrArg Real.sqrt h

theorem mag_one (f : ↥(a.core)) : ‖a.mag 1 f‖ = a.calculus.grad f := by
  change _ = Real.sqrt (a.calculus.moment (1+1) f)
  rw [← a.mag_sq,Real.sqrt_sq (norm_nonneg _)]

def shell (s : ℝ) : Set X := {x | 0 < |a.ω x| ∧ |a.ω x| ≤ s}

theorem shell_meas (s : ℝ) : MeasurableSet (a.shell s) := by
  have hω : Measurable (fun x => |a.ω x|) := by
    simpa only [Real.norm_eq_abs] using a.measurable.norm
  exact (measurableSet_lt measurable_const hω).inter
    (measurableSet_le hω measurable_const)

structure Geometry : Prop where
  cube : ∀ s : ℝ, 0 < s → a.σ (a.shell s) < ⊤ ∧
    FrequencyCube d s (a.σ (a.shell s)).toReal
  zero : ∀ f : ↥(a.core), ∀ᵐ x ∂a.σ, |a.ω x| = 0 → f.val x = 0

def amplitude (j : ℕ) (f : ↥(a.core)) : ℝ := ∫ x, a.sizeAt j f x ∂a.σ

theorem amplitude_nn (j : ℕ) (f : ↥(a.core)) : 0 ≤ a.amplitude j f :=
  integral_nonneg (a.size_nn j f)

theorem low_ae {s : ℝ} {f : ↥(a.core)} (hf : a.calculus.high s f = 0) :
    ∀ᵐ x ∂a.σ, s < |a.ω x| → f.val x = 0 := by
  have he : ∀ᵐ x ∂a.σ, (a.calculus.high s f).val x =
      (if s < |a.ω x| then (1 : ℝ) else 0) • f.val x := a.range.high_coeff s f
  rw [hf] at he
  filter_upwards [he,Lp.coeFn_zero (Components d) 2 a.σ] with x hx hz
  intro h
  change (0 : Lp (Components d) 2 a.σ) x = _ at hx
  rw [if_pos h,one_smul] at hx
  exact hx.symm.trans hz

variable {a} {s : ℝ} {f : ↥(a.core)}

/-- BX43. The radial energy has no zero atom, even if the underlying
measure counts the zero frequency. -/
theorem Geometry.energy_pos (p : a.Geometry) (u : ↥(a.core)) :
    ∀ᵐ r ∂(a.calculus.μ u), 0 < |r| := by
  change ∀ᵐ r ∂Measure.map a.ω (a.σ.withDensity (a.range.density u)), 0 < |r|
  have hr : Measurable (fun r : ℝ => |r|) := by
    simpa only [Real.norm_eq_abs] using (continuous_norm : Continuous (fun r : ℝ => ‖r‖)).measurable
  have hm : MeasurableSet {r : ℝ | 0 < |r|} :=
    measurableSet_lt measurable_const hr
  refine (ae_map_iff (p := fun r => 0 < |r|)
    (μ := a.σ.withDensity (a.range.density u)) a.measurable.aemeasurable hm).mpr ?_
  refine (ae_withDensity_iff' (a.range.density_measurable u)).mpr ?_
  filter_upwards [p.zero u] with x hx
  intro hn
  rcases (abs_nonneg (a.ω x)).eq_or_lt with he | hp
  · exfalso
    apply hn
    change ENNReal.ofReal (‖u.val x‖ ^ 2) = 0
    simp [hx he.symm]
  · exact hp

def Geometry.one (p : a.Geometry) (hs : 0 < s) : Lp ℝ 2 a.σ :=
  indicatorConstLp 2 (a.shell_meas s) (p.cube s hs).1.ne (1 : ℝ)

theorem Geometry.volume (p : a.Geometry) (hs : 0 < s) :
    ‖p.one hs‖ ^ 2 = (a.σ (a.shell s)).toReal := by
  rw [← real_inner_self_eq_norm_sq,Geometry.one]
  simpa only [inter_self,measureReal_def] using
    (L2.real_inner_indicatorConstLp_one_indicatorConstLp_one (μ := a.σ)
      (a.shell_meas s) (a.shell_meas s) (p.cube s hs).1.ne (p.cube s hs).1.ne)

theorem Geometry.read (p : a.Geometry) (hs : 0 < s)
    (hf : a.calculus.high s f = 0) (j : ℕ) :
    Integrable (a.sizeAt j f) a.σ ∧ a.amplitude j f = ⟪p.one hs,a.mag j f⟫ := by
  have hi : ⇑(p.one hs) =ᵐ[a.σ] (a.shell s).indicator (fun _ => (1 : ℝ)) :=
    indicatorConstLp_coeFn (μ := a.σ) (p := 2) (hs := a.shell_meas s)
      (hμs := (p.cube s hs).1.ne) (c := (1 : ℝ))
  obtain ⟨hint,hval⟩ := real_pair _ _ hi (a.mag_ae j f)
  have he : (fun x => (a.shell s).indicator (fun _ => (1 : ℝ)) x * a.sizeAt j f x)
      =ᵐ[a.σ] a.sizeAt j f := by
    filter_upwards [p.zero f,a.low_ae hf] with x hz hlo
    by_cases h : x ∈ a.shell s
    · simp only [indicator_of_mem h,one_mul]
    · have hzero : f.val x = 0 := by
        rcases (abs_nonneg (a.ω x)).eq_or_lt with heq | hp
        · exact hz heq.symm
        · exact hlo (lt_of_not_ge fun hle => h ⟨hp,hle⟩)
      simp only [sizeAt,hzero,norm_zero,mul_zero]
  exact ⟨hint.congr he,(integral_congr_ae he.symm).trans hval⟩

def Geometry.packet (p : a.Geometry) (hs : 0 < s) (hf : a.calculus.high s f = 0) :
    Packet d s (‖f‖ ^ 2) (a.amplitude 0 f) (a.amplitude 1 f) := by
  obtain ⟨h0,e0⟩ := p.read hs hf 0
  have h1 := (p.read hs hf 1).1
  refine Packet.ofL2 (p.one hs) (a.mag 0 f) ?_ ?_ e0.le ?_
  · rw [p.volume hs]
    exact (p.cube s hs).2
  · exact le_of_eq (congrArg (fun r : ℝ => r ^ 2) (a.mag_zero f))
  · rw [← e0]
    unfold amplitude
    rw [← integral_const_mul]
    apply integral_mono_ae h1 (h0.const_mul s)
    filter_upwards [a.low_ae hf] with x hx
    by_cases h : s < |a.ω x|
    · simp [sizeAt,hx h]
    · simp only [sizeAt,pow_one,pow_zero,one_mul]
      exact mul_le_mul_of_nonneg_right (le_of_not_gt h) (norm_nonneg _)

end Frequencies
end MMSMPhysical.TotalAction.Realize.R05.Compact
end
