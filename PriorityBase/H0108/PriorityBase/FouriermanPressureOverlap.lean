import Mathlib

open scoped Topology
open MeasureTheory MeasureTheory.Measure

namespace Mejor.Fourierman

/-- Two differentiable pressure slices with equal spatial derivatives agree
after subtracting their respective values at the same spatial basepoint. -/
theorem pointNormalizedPressure_eq {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {p q : E → ℝ} (hp : Differentiable ℝ p) (hq : Differentiable ℝ q)
    (hderiv : ∀ x, fderiv ℝ p x = fderiv ℝ q x) (x₀ : E) :
    (fun x => p x - p x₀) = fun x => q x - q x₀ := by
  have hzero (x : E) : fderiv ℝ (p - q) x = 0 := by
    rw [fderiv_sub (hp x) (hq x), hderiv x, sub_self]
  funext x
  have h := is_const_of_fderiv_eq_zero (hp.sub hq) hzero x x₀
  change p x - q x = p x₀ - q x₀ at h
  linarith

/-- On an open overlap, the time derivatives and the spatial velocity
terms agree. The two momentum equations then determine the same pressure
in the common point gauge. -/
theorem pointNormalizedPressure_eq_on_velocity_overlap {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {I : Set ℝ} (hI : IsOpen I) {u v : ℝ → E → E} {p q : ℝ → E → ℝ}
    (conv lap : (E → E) → E → E) (ν : ℝ)
    (hvel : ∀ t ∈ I, u t = v t)
    (hp : ∀ t ∈ I, Differentiable ℝ (p t))
    (hq : ∀ t ∈ I, Differentiable ℝ (q t))
    (hu : ∀ t ∈ I, ∀ x,
      deriv (fun s => u s x) t + conv (u t) x + gradient (p t) x =
        ν • lap (u t) x)
    (hv : ∀ t ∈ I, ∀ x,
      deriv (fun s => v s x) t + conv (v t) x + gradient (q t) x =
        ν • lap (v t) x)
    (x₀ : E) :
    ∀ t ∈ I, (fun x => p t x - p t x₀) = fun x => q t x - q t x₀ := by
  intro t ht
  apply pointNormalizedPressure_eq (hp t ht) (hq t ht) _ x₀
  intro x
  have heq : (fun s => u s x) =ᶠ[𝓝 t] (fun s => v s x) := by
    filter_upwards [hI.mem_nhds ht] with s hs
    exact congrFun (hvel s hs) x
  have hleft := hu t ht x
  rw [heq.deriv_eq, hvel t ht] at hleft
  have hgrad : gradient (p t) x = gradient (q t) x :=
    add_left_cancel (hleft.trans (hv t ht x).symm)
  simpa only [toDual_gradient] using congrArg (InnerProductSpace.toDual ℝ E) hgrad

/-- Two continuous classical representatives of the same weak path coincide on
an open overlap. The weak agreement can hold only almost everywhere in time
and space. -/
theorem velocity_eq_on_open_overlap_of_same_weak_path
    {E : Type*} [TopologicalSpace E] [MeasurableSpace E]
    {F : Type*} [TopologicalSpace F] [T2Space F]
    (μ : MeasureTheory.Measure E) [μ.IsOpenPosMeasure]
    {I : Set ℝ} (hI : IsOpen I) {u v w : ℝ → E → F}
    (huSpace : ∀ t ∈ I, Continuous (u t))
    (hvSpace : ∀ t ∈ I, Continuous (v t))
    (huTime : ∀ x, ContinuousOn (fun t => u t x) I)
    (hvTime : ∀ x, ContinuousOn (fun t => v t x) I)
    (huWeak : ∀ᵐ t ∂MeasureTheory.volume.restrict I, u t =ᵐ[μ] w t)
    (hvWeak : ∀ᵐ t ∂MeasureTheory.volume.restrict I, v t =ᵐ[μ] w t) :
    ∀ t ∈ I, u t = v t := by
  intro t ht
  funext x
  have hpoint : (fun r => u r x) =ᵐ[MeasureTheory.volume.restrict I]
      (fun r => v r x) := by
    filter_upwards [huWeak, hvWeak, MeasureTheory.ae_restrict_mem hI.measurableSet]
      with r hur hvr hr
    exact congrFun (eq_of_ae_eq (hur.trans hvr.symm) (huSpace r hr) (hvSpace r hr)) x
  exact eqOn_open_of_ae_eq hpoint hI (huTime x) (hvTime x) ht

end Mejor.Fourierman

#print axioms Mejor.Fourierman.pointNormalizedPressure_eq
#print axioms Mejor.Fourierman.pointNormalizedPressure_eq_on_velocity_overlap
#print axioms Mejor.Fourierman.velocity_eq_on_open_overlap_of_same_weak_path
