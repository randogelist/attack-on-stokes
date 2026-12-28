import MMSMPhysical.TotalAction.Compact.Spine.Magnitude
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.Complex.Norm

/-! BX47. Both product inequalities and the low-low support conclusion
follow from one Fourier pairing. Test at the output to estimate the
norm, and at its high projection to exclude escaping frequencies. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace BigOperators ENNReal
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 4000

namespace MMSMPhysical.TotalAction.Realize.R05.Compact
namespace Frequencies
set_option backward.isDefEq.respectTransparency false

variable {X : Type} [MeasurableSpace X] [AddCommGroup X] {d : ℕ} (a : Frequencies X d)

def wave (x : X) : Components d :=
  WithLp.toLp 2 (fun j => (a.κ x j : ℂ))

structure Grid : Prop extends a.Geometry where
  translate : ∀ x : X, MeasurePreserving (fun y => x+y) a.σ a.σ
  triangle : ∀ x y, |a.ω (x+y)| ≤ |a.ω x| + |a.ω y|
  radius : ∀ x : X, ‖a.wave x‖ = |a.ω x|

/-- Pair the projected transport of f and g with a solenoidal h.
The derivative falls on the second factor. -/
def triad (f g h : ↥(a.core)) (z : X × X) : ℝ :=
  (Complex.I * inner ℂ (a.wave z.2) (f.val z.1) *
    inner ℂ (h.val (z.1+z.2)) (g.val z.2)).re

def TransportLaw (B : ↥(a.core) →ₗ[ℝ] ↥(a.core) →ₗ[ℝ] ↥(a.core)) : Prop :=
  ∀ f g h : ↥(a.core), ⟪h,B f g⟫ = ∫ z, a.triad f g h z ∂a.σ.prod a.σ

variable {a}

theorem Grid.majorant (p : a.Grid) (f g h : ↥(a.core)) (x y : X) :
    ‖a.triad f g h (x,y)‖ ≤ a.sizeAt 0 f x * (a.sizeAt 1 g y * a.sizeAt 0 h (x+y)) := by
  unfold triad
  rw [Real.norm_eq_abs]
  refine (Complex.abs_re_le_norm _).trans ?_
  simp only [norm_mul,Complex.norm_I,one_mul,sizeAt,pow_zero,pow_one]
  refine (mul_le_mul (norm_inner_le_norm (𝕜 := ℂ) (a.wave y) (f.val x))
    (norm_inner_le_norm (𝕜 := ℂ) (h.val (x+y)) (g.val y))
    (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).trans_eq ?_
  rw [p.radius]
  ring

theorem Grid.shift (p : a.Grid) (j : ℕ) (g h : ↥(a.core)) (x : X) :
    Integrable (fun y => a.sizeAt j g y * a.sizeAt 0 h (x+y)) a.σ ∧
    (∫ y, a.sizeAt j g y * a.sizeAt 0 h (x+y) ∂a.σ) ≤ ‖a.mag j g‖ * ‖h‖ := by
  let v := Lp.compMeasurePreserving (fun y => x+y) (p.translate x) (a.mag 0 h)
  have hv : ⇑v =ᵐ[a.σ] (fun y => a.sizeAt 0 h (x+y)) :=
    (Lp.coeFn_compMeasurePreserving (a.mag 0 h) (p.translate x)).trans
      ((p.translate x).quasiMeasurePreserving.ae_eq (a.mag_ae 0 h))
  obtain ⟨hi,he⟩ := real_pair _ v (a.mag_ae j g) hv
  have hn : ‖v‖ = ‖h‖ :=
    (Lp.norm_compMeasurePreserving (a.mag 0 h) (p.translate x)).trans (a.mag_zero h)
  refine ⟨hi,?_⟩
  rw [he,← hn]
  exact (le_abs_self _).trans (abs_real_inner_le_norm _ _)

/-- The same estimate in either order. The outer factor is integrable
on its bounded support. No L¹ hypothesis is used on the inner factor. -/
theorem Grid.iterated (p : a.Grid) {f : ↥(a.core)}
    (i j : ℕ) (hf : Integrable (a.sizeAt i f) a.σ) (g h : ↥(a.core)) (w : X → X → ℝ)
    (hw : ∀ x y, ‖w x y‖ ≤ a.sizeAt i f x * (a.sizeAt j g y * a.sizeAt 0 h (x+y))) :
    ‖∫ x, ∫ y, w x y ∂a.σ ∂a.σ‖ ≤ a.amplitude i f * (‖a.mag j g‖ * ‖h‖) := by
  rw [amplitude,← integral_mul_const]
  apply norm_integral_le_of_norm_le (hf.mul_const _)
  refine Eventually.of_forall fun x => ?_
  obtain ⟨hi,hle⟩ := p.shift j g h x
  have he := norm_integral_le_of_norm_le (f := w x) (hi.const_mul (a.sizeAt i f x))
    (Eventually.of_forall (hw x))
  rw [integral_const_mul] at he
  exact he.trans (mul_le_mul_of_nonneg_left hle (a.size_nn i f x))

private theorem output_bound {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (v : V) {b : ℝ} (hb : 0 ≤ b) (h : ‖⟪v,v⟫‖ ≤ b * ‖v‖) : ‖v‖ ≤ b := by
  rw [real_inner_self_eq_norm_sq,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),sq] at h
  rcases (norm_nonneg v).eq_or_lt with he | hp
  · exact he.symm.le.trans hb
  · exact le_of_mul_le_mul_right h hp

variable [SFinite a.σ] {B : ↥(a.core) →ₗ[ℝ] ↥(a.core) →ₗ[ℝ] ↥(a.core)}

theorem Grid.first_of_integrable (p : a.Grid) (law : a.TransportLaw B)
    {f : ↥(a.core)} (hf : Integrable (a.sizeAt 0 f) a.σ)
    (g : ↥(a.core)) : ‖B f g‖ ≤ a.amplitude 0 f * a.calculus.grad g := by
  have hn := mul_nonneg (a.amplitude_nn 0 f)
    (show 0 ≤ a.calculus.grad g from Real.sqrt_nonneg _)
  apply output_bound _ hn
  rw [law f g (B f g)]
  by_cases hi : Integrable (a.triad f g (B f g)) (a.σ.prod a.σ)
  · rw [integral_prod _ hi,mul_assoc,← a.mag_one g]
    exact p.iterated 0 1 hf g (B f g) (fun x y => a.triad f g (B f g) (x,y))
      (p.majorant f g (B f g))
  · rw [integral_undef hi,norm_zero]
    exact mul_nonneg hn (norm_nonneg _)

theorem Grid.second (p : a.Grid) (law : a.TransportLaw B)
    {s : ℝ} (hs : 0 < s) (f : ↥(a.core)) {g : ↥(a.core)}
    (hg : a.calculus.high s g = 0) : ‖B f g‖ ≤ ‖f‖ * a.amplitude 1 g := by
  have hn := mul_nonneg (norm_nonneg f) (a.amplitude_nn 1 g)
  apply output_bound _ hn
  rw [law f g (B f g)]
  by_cases hi : Integrable (a.triad f g (B f g)) (a.σ.prod a.σ)
  · rw [integral_prod_symm _ hi,mul_comm ‖f‖,mul_assoc]
    have he := p.iterated 1 0 (p.toGeometry.read hs hg 1).1 f (B f g) (fun y x => a.triad f g (B f g) (x,y))
      (fun y x => by
        rw [add_comm y x,mul_left_comm]
        exact p.majorant f g (B f g) x y)
    rwa [a.mag_zero f] at he
  · rw [integral_undef hi,norm_zero]
    exact mul_nonneg hn (norm_nonneg _)

theorem Grid.support (p : a.Grid) (law : a.TransportLaw B)
    (k : ℝ) (i : ℕ) (f : ↥(a.core)) (hf : a.calculus.Q k i f = 0) :
    a.calculus.Q k (i+1) (B f f) = 0 := by
  let v := B f f
  let h := a.calculus.Q k (i+1) v
  have hlo := a.low_ae (s := frequency k i) (f := f) hf
  have hhi : ∀ᵐ z ∂a.σ, h.val z =
      (if frequency k (i+1) < |a.ω z| then (1 : ℝ) else 0) • v.val z :=
    a.range.high_coeff (frequency k (i+1)) v
  have hd : frequency k (i+1) = frequency k i + frequency k i := by
    unfold frequency
    rw [pow_succ]
    ring
  have hz : ⟪h,v⟫ = 0 := by
    change ⟪h,B f f⟫ = 0
    rw [law f f h]
    by_cases hi : Integrable (a.triad f f h) (a.σ.prod a.σ)
    · rw [integral_prod _ hi]
      refine (integral_congr_ae (g := fun _ => (0 : ℝ)) ?_).trans (integral_zero _ _)
      filter_upwards [hlo] with x hx
      refine (integral_congr_ae (g := fun _ => (0 : ℝ)) ?_).trans (integral_zero _ _)
      filter_upwards [hlo,(p.translate x).quasiMeasurePreserving.ae hhi] with y hy hxy
      apply norm_eq_zero.mp
      refine le_antisymm ?_ (norm_nonneg _)
      refine (p.majorant f f h x y).trans ?_
      by_cases h₁ : frequency k i < |a.ω x|
      · simp [sizeAt,hx h₁]
      by_cases h₂ : frequency k i < |a.ω y|
      · simp [sizeAt,hy h₂]
      have hsum : |a.ω (x+y)| ≤ frequency k (i+1) := by
        rw [hd]
        exact (p.triangle x y).trans (add_le_add (le_of_not_gt h₁) (le_of_not_gt h₂))
      have he : h.val (x+y) = 0 := by
        change h.val (x+y) =
          (if frequency k (i+1) < |a.ω (x+y)| then (1 : ℝ) else 0) • v.val (x+y) at hxy
        rw [hxy, if_neg (not_lt.mpr hsum), zero_smul]
      simp [sizeAt,he]
    · exact integral_undef hi
  have he : ‖h‖ ^ 2 = 0 :=
    (real_inner_self_eq_norm_sq h).symm.trans ((a.calculus.orth k (i+1) v v).trans hz)
  have heq := congrArg Real.sqrt he
  rwa [Real.sqrt_sq (norm_nonneg _),Real.sqrt_zero,norm_eq_zero] at heq

def Grid.bounds (p : a.Grid) (law : a.TransportLaw B) {k : ℝ} (hk : 0 < k) :
    SpatialBounds d k (a.calculus.Q k) B a.calculus.grad where
  amp := a.amplitude 0
  slope := a.amplitude 1
  packet := fun i f hf => p.toGeometry.packet (f := f) (frequency_pos hk i) hf
  first := fun i f g hf =>
    p.first_of_integrable law (p.toGeometry.read (frequency_pos hk i) (f := f) hf 0).1 g
  second := fun i f g hg => p.second law (frequency_pos hk i) f (g := g) hg
  support := p.support law k

end Frequencies
end MMSMPhysical.TotalAction.Realize.R05.Compact
end
