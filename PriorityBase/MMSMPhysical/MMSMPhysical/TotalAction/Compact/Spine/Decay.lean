import MMSMPhysical.TotalAction.Compact.Spine.Magnitude
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator

/-! BX47. A polynomial growth bound on frequency balls gives an L¹
estimate on the whole core. The inverse weight is set to zero on the
zero mode, where the ambient measure need not vanish. -/
noncomputable section
open Set Filter MeasureTheory
open scoped RealInnerProductSpace BigOperators ENNReal
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
set_option maxRecDepth 4000

namespace MMSMPhysical.TotalAction.Realize.R05.Compact
namespace Frequencies

variable {X : Type} [MeasurableSpace X] [Zero X] [Neg X] {d : ℕ}
variable {a : Frequencies X d}

private def decayWeight (a : Frequencies X d) : X → ℝ :=
  {x | 0 < |a.ω x|}.indicator (fun x => (1 + |a.ω x| ^ (d+1))⁻¹)

private theorem cancel_dyadic (K : ℝ) (d n : ℕ) :
    (((2 : ℝ) ^ n) ^ (d+1))⁻¹ * (K * ((2 : ℝ) ^ (n+1)) ^ d) =
      K * 2 ^ d * ((2 : ℝ)⁻¹) ^ n := by
  rw [pow_succ (2 : ℝ) n, mul_pow, pow_succ ((2 : ℝ) ^ n) d, inv_pow]
  have hp : (2 : ℝ) ^ n ≠ 0 := by positivity
  have hq : ((2 : ℝ) ^ n) ^ d ≠ 0 := pow_ne_zero _ hp
  field_simp <;> ring

/-- On dyadic shell n the square of the inverse weight is bounded
by 2^(-n(d+1)). The volume bound leaves a summable factor 2^(-n).
The first shell also covers every strictly positive radius below one. -/
private theorem Geometry.decay_mem (p : a.Geometry) :
    MemLp (decayWeight a) 2 a.σ := by
  let S := {x | 0 < |a.ω x|}
  let h : X → ℝ := fun x => 1 + |a.ω x| ^ (d+1)
  let w : X → ℝ := fun x => (h x)⁻¹
  let B : ℕ → ℝ := fun n => ((2 : ℝ) ^ n) ^ (d+1)
  let D : ℕ → Set X := fun n =>
    a.shell ((2 : ℝ) ^ (n+1)) ∩ {x | B n ≤ h x}
  have hω : Measurable (fun x => |a.ω x|) := by
    simpa only [Real.norm_eq_abs] using a.measurable.norm
  have hS : MeasurableSet S := measurableSet_lt measurable_const hω
  have hm : Measurable h := measurable_const.add (hω.pow_const (d+1))
  have hw : Measurable w := hm.inv
  have hD (n : ℕ) : MeasurableSet (D n) :=
    (a.shell_meas _).inter (measurableSet_le measurable_const hm)
  have hsub (n : ℕ) : D n ⊆ a.shell ((2 : ℝ) ^ (n+1)) := fun _ hx => hx.1
  have hc (n : ℕ) := p.cube ((2 : ℝ) ^ (n+1)) (by positivity)
  have hfin (n : ℕ) : a.σ (D n) < ⊤ :=
    (measure_mono (hsub n)).trans_lt (hc n).1
  have hcover : S = ⋃ n, D n := by
    ext x
    rw [mem_iUnion]
    constructor
    · intro hx
      rcases le_or_gt 1 |a.ω x| with hr | hr
      · obtain ⟨n,hl,hu⟩ := exists_nat_pow_near hr (by norm_num : (1 : ℝ) < 2)
        refine ⟨n,⟨hx,hu.le⟩,?_⟩
        exact (pow_le_pow_left₀ (by positivity) hl (d+1)).trans
          (le_add_of_nonneg_left zero_le_one)
      · have hu : |a.ω x| ≤ (2 : ℝ) ^ (0+1 : ℕ) := hr.le.trans (by norm_num)
        refine ⟨0,⟨hx,hu⟩,?_⟩
        change B 0 ≤ h x
        simp only [B,h,pow_zero,one_pow]
        exact le_add_of_nonneg_right (pow_nonneg (abs_nonneg _) _)
    · rintro ⟨n,hn⟩
      exact hn.1.1
  have hB (n : ℕ) : 0 < B n := by unfold B; positivity
  have hbound (n : ℕ) (x : X) (hx : x ∈ D n) : ‖w x ^ 2‖ ≤ (B n)⁻¹ := by
    have hpos : 0 < h x := (hB n).trans_le hx.2
    have hsmall : w x ≤ 1 :=
      (inv_anti₀ zero_lt_one (show 1 ≤ h x from
        le_add_of_nonneg_right (pow_nonneg (abs_nonneg _) _))).trans_eq inv_one
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),sq]
    exact ((mul_le_mul_of_nonneg_left hsmall (inv_pos.mpr hpos).le).trans_eq
      (mul_one _)).trans (inv_anti₀ (hB n) hx.2)
  change MemLp (S.indicator w) 2 a.σ
  rw [memLp_indicator_iff_restrict hS]
  apply (memLp_two_iff_integrable_sq hw.aestronglyMeasurable).mpr
  change IntegrableOn (fun x => w x ^ 2) S a.σ
  rw [hcover]
  refine integrableOn_iUnion_of_summable_integral_norm ?_ ?_
  · intro n
    refine Measure.integrableOn_of_bounded (M := (B n)⁻¹) (hfin n).ne
      (hw.pow_const (2 : ℕ)).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem (hD n)] with x hx
    exact hbound n x hx
  · let K := (3 / (2 * Real.pi)) ^ d
    have hg : Summable (fun n : ℕ => K * 2 ^ d * ((2 : ℝ)⁻¹) ^ n) :=
      (summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 2⁻¹) (by norm_num)).mul_left _
    refine Summable.of_norm_bounded hg ?_
    intro n
    have hv : a.σ.real (D n) ≤ K * ((2 : ℝ) ^ (n+1)) ^ d :=
      (measureReal_mono (hsub n) (hc n).1.ne).trans
        ((hc n).2.bound (by positivity))
    calc
      _ ≤ (B n)⁻¹ * a.σ.real (D n) := by
        refine norm_setIntegral_le_of_norm_le_const (f := fun x => ‖w x ^ 2‖) (hfin n) ?_
        intro x hx
        rw [norm_norm]
        exact hbound n x hx
      _ ≤ (B n)⁻¹ * (K * ((2 : ℝ) ^ (n+1)) ^ d) :=
        mul_le_mul_of_nonneg_left hv (inv_pos.mpr (hB n)).le
      _ = K * 2 ^ d * ((2 : ℝ)⁻¹) ^ n := cancel_dyadic K d n

private theorem Geometry.decay_cancel (p : a.Geometry) (f : ↥(a.core)) :
    (fun x => decayWeight a x * (a.sizeAt 0 f x + a.sizeAt (d+1) f x))
      =ᵐ[a.σ] a.sizeAt 0 f := by
  filter_upwards [p.zero f] with x hz
  rcases (abs_nonneg (a.ω x)).eq_or_lt with he | hp
  · simp only [sizeAt,hz he.symm,norm_zero,mul_zero,add_zero]
  · have hx : x ∈ {y | 0 < |a.ω y|} := hp
    have ht : 0 < 1 + |a.ω x| ^ (d+1) := by positivity
    simp only [decayWeight,indicator_of_mem hx,sizeAt,pow_zero,one_mul]
    rw [show ‖f.val x‖ + |a.ω x| ^ (d+1) * ‖f.val x‖ =
      (1 + |a.ω x| ^ (d+1)) * ‖f.val x‖ by rw [add_mul,one_mul],
      ← mul_assoc,inv_mul_cancel₀ ht.ne',one_mul]

private theorem norm_add_le_two_sqrt {E : Type*} [NormedAddCommGroup E] (x y : E) :
    ‖x + y‖ ≤ 2 * Real.sqrt (‖x‖ ^ 2 + ‖y‖ ^ 2) := by
  rw [two_mul]
  refine (norm_add_le x y).trans (add_le_add ?_ ?_)
  · exact (Real.sqrt_sq (norm_nonneg x)).symm.le.trans
      (Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _)))
  · exact (Real.sqrt_sq (norm_nonneg y)).symm.le.trans
      (Real.sqrt_le_sqrt (le_add_of_nonneg_left (sq_nonneg _)))

/-- The order and constant are independent of the Fourier input.
The proof works in every dimension and uses no compact support assumption. -/
theorem Geometry.sobolev (p : a.Geometry) :
    ∃ (n : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ f : ↥(a.core),
      Integrable (a.sizeAt 0 f) a.σ ∧ a.amplitude 0 f ≤
        C * Real.sqrt (a.calculus.moment 0 f + a.calculus.moment n f) := by
  let u := p.decay_mem.toLp (decayWeight a)
  have hu : ⇑u =ᵐ[a.σ] decayWeight a := p.decay_mem.coeFn_toLp
  refine ⟨(d+1)+(d+1),‖u‖ * 2,by positivity,?_⟩
  intro f
  let v := a.mag 0 f + a.mag (d+1) f
  have hv : ⇑v =ᵐ[a.σ] fun x => a.sizeAt 0 f x + a.sizeAt (d+1) f x := by
    filter_upwards [Lp.coeFn_add (a.mag 0 f) (a.mag (d+1) f),a.mag_ae 0 f,
      a.mag_ae (d+1) f] with x hx h₁ h₂
    simpa only [Pi.add_apply,h₁,h₂] using hx
  obtain ⟨hi,he⟩ := real_pair u v hu hv
  refine ⟨hi.congr (p.decay_cancel f),?_⟩
  have ha : a.amplitude 0 f = ⟪u,v⟫ :=
    (integral_congr_ae (p.decay_cancel f).symm).trans he
  have h0 : a.calculus.moment 0 f = ‖a.mag 0 f‖ ^ 2 := (a.mag_sq 0 f).symm
  rw [ha,h0,← a.mag_sq (d+1) f,mul_assoc]
  exact (le_abs_self _).trans ((abs_real_inner_le_norm u v).trans
    (mul_le_mul_of_nonneg_left (norm_add_le_two_sqrt (a.mag 0 f) (a.mag (d+1) f))
      (norm_nonneg u)))

end Frequencies
end MMSMPhysical.TotalAction.Realize.R05.Compact
end
