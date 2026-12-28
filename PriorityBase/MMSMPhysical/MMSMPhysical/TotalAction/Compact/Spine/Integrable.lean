import MMSMPhysical.TotalAction.Compact.Spine.Estimate
import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Inner
import Mathlib.MeasureTheory.Group.Arithmetic
import Mathlib.MeasureTheory.Integral.Prod

/-! BX44. Absolute integrability of the Fourier trilinear form.
The L² pairing controls each translated slice. The full-core L¹
bound controls the remaining integral in the first variable. -/
noncomputable section
open Filter MeasureTheory
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
set_option maxRecDepth 4000

namespace MMSMPhysical.TotalAction.Realize.R05.Compact
namespace Frequencies

variable {X : Type} [MeasurableSpace X] [AddCommGroup X] [MeasurableAdd₂ X]
  {d : ℕ} {a : Frequencies X d}

private theorem triad_measurable (ha : Measurable a.wave) (f g h : ↥(a.core)) :
    StronglyMeasurable (a.triad f g h) := by
  have hw : StronglyMeasurable (fun z : X × X => a.wave z.2) :=
    ha.stronglyMeasurable.comp_measurable measurable_snd
  have hf : StronglyMeasurable (fun z : X × X => f.val z.1) :=
    (Lp.stronglyMeasurable f.val).comp_measurable measurable_fst
  have hg : StronglyMeasurable (fun z : X × X => g.val z.2) :=
    (Lp.stronglyMeasurable g.val).comp_measurable measurable_snd
  have hh : StronglyMeasurable (fun z : X × X => h.val (z.1 + z.2)) :=
    (Lp.stronglyMeasurable h.val).comp_measurable measurable_add
  have hi : StronglyMeasurable (fun _ : X × X => Complex.I) := stronglyMeasurable_const
  exact Complex.continuous_re.comp_stronglyMeasurable
    ((hi.mul (hw.inner (𝕜 := ℂ) hf)).mul (hh.inner (𝕜 := ℂ) hg))

theorem Grid.triad_integrable [SFinite a.σ] (p : a.Grid) (ha : Measurable a.wave)
    (f g h : ↥(a.core)) : Integrable (a.triad f g h) (a.σ.prod a.σ) := by
  have ht : AEStronglyMeasurable (a.triad f g h) (a.σ.prod a.σ) :=
    (triad_measurable ha f g h).aestronglyMeasurable
  refine (integrable_prod_iff ht).mpr ⟨?_,?_⟩
  · filter_upwards [ht.prodMk_left] with x hx
    exact ((p.shift 1 g h x).1.const_mul (a.sizeAt 0 f x)).mono' hx
      (Eventually.of_forall (p.majorant f g h x))
  · obtain ⟨_,_,_,hs⟩ := p.toGeometry.sobolev
    refine ((hs f).1.mul_const (‖a.mag 1 g‖ * ‖h‖)).mono' ht.norm.integral_prod_right' ?_
    refine Eventually.of_forall fun x => ?_
    obtain ⟨hi,hb⟩ := p.shift 1 g h x
    have hu := norm_integral_le_of_norm_le (f := fun y => ‖a.triad f g h (x,y)‖)
      (hi.const_mul (a.sizeAt 0 f x)) (Eventually.of_forall fun y => by
        rw [norm_norm]
        exact p.majorant f g h x y)
    rw [integral_const_mul] at hu
    exact hu.trans (mul_le_mul_of_nonneg_left hb (a.size_nn 0 f x))

end Frequencies
end MMSMPhysical.TotalAction.Realize.R05.Compact
end
