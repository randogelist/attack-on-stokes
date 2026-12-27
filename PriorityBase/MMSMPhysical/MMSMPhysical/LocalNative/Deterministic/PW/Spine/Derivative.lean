import MMSMPhysical.LocalNative.Deterministic.PW.Spine.Orbit
import MMSMPhysical.LocalNative.Deterministic.PW.Spine.TimeRate

/-! P12 and P19. Differentiate a bounded evaluation of any lifted
path, using injectivity after lowering to identify its derivative.
The right trace is retained when the initial time is zero. -/
noncomputable section
open BTierLeanTreeMirror MeasureTheory Filter Set
open scoped ENNReal Interval ContDiff Topology
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000
set_option maxRecDepth 3500

namespace MMSMPhysical.LocalNative.Deterministic.PW
open CXCore
variable {d : ℕ} {Ω : Type} [MeasurableSpace Ω] [AddCommGroup Ω] {M : Chart d Ω}

private theorem lowerN_injective (M : Chart d Ω) (m : ℕ) :
    Function.Injective (Orbit.lowerN M m) := by
  induction m with
  | zero => exact fun _ _ h => h
  | succ n ih =>
    intro x y he
    change M.lower (Orbit.lowerN M n x) = M.lower (Orbit.lowerN M n y) at he
    exact ih (M.lower_inj he)

private theorem lowerN_higher {a : M.X} (ha : a ∈ M.smoothCore) (m : ℕ) :
    Orbit.lowerN M m (M.higher m a) = a := by
  exact (Orbit.cancel ha 0 m).trans (Chart.higher_zero M a)

theorem eval_derivative {s T t : ℝ} {ν : MMSM.RealViscosity} {P : ProductFacts M}
    {z : ℝ → M.X} (hz : SmoothSlab M s T z) (ht : t ∈ tailSet s T)
    (hs : StrongAt P ν z t) {w : M.X} (hw : w ∈ M.smoothCore)
    (he : twice M w = timeRHS P ν (z t)) {Y : Type} [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] (m : ℕ) (L : M.X →L[ℝ] Y) (f : M.X → Y)
    (hf : ∀ a ∈ M.smoothCore, L (M.higher m a) = f a) :
    derivWithin (fun r => f (z r)) (Ici 0) t = f w := by
  have hm : Icc s T ∈ 𝓝[Ici (0 : ℝ)] t := by
    rcases ht.2.1 with h0 | hl
    · rw [h0]
      filter_upwards [self_mem_nhdsWithin,
        mem_nhdsWithin_of_mem_nhds (gt_mem_nhds ht.2.2)] with r hr hlt
      exact ⟨hr,le_of_lt hlt⟩
    · exact mem_nhdsWithin_of_mem_nhds (Icc_mem_nhds hl ht.2.2)
  have hu : UniqueDiffWithinAt ℝ (Ici (0 : ℝ)) t := uniqueDiffOn_Ici _ _ ht.1
  let u := fun r => M.higher m (z r)
  let v := derivWithin u (Ici 0) t
  have hd : HasDerivWithinAt u v (Ici 0) t :=
    (((hz.2 m).differentiableOn (by simp) t (tail_mem ht)).mono_of_mem_nhdsWithin hm).hasDerivWithinAt
  let D := (twice M).comp (Orbit.lowerN M m)
  have hD : HasDerivWithinAt (fun r => twice M (z r)) (D v) (Ici 0) t := by
    refine (D.hasFDerivAt.comp_hasDerivWithinAt t hd).congr_of_eventuallyEq_of_mem ?_ ht.1
    filter_upwards [hm] with r hr
    exact congrArg (twice M) (lowerN_higher (hz.1 r hr) m).symm
  have hv : v = M.higher m w := by
    apply lowerN_injective M m
    rw [lowerN_higher hw]
    apply twice_injective M
    have dh : HasDerivWithinAt (fun r => twice M (z r)) (timeRHS P ν (z t)) (Ici 0) t := hs
    exact (hD.derivWithin hu).symm.trans ((dh.derivWithin hu).trans he.symm)
  have hl : HasDerivWithinAt (fun r => f (z r)) (L v) (Ici 0) t := by
    refine (L.hasFDerivAt.comp_hasDerivWithinAt t hd).congr_of_eventuallyEq_of_mem ?_ ht.1
    filter_upwards [hm] with r hr
    exact (hf _ (hz.1 r hr)).symm
  rw [hl.derivWithin hu,hv,hf w hw]

end MMSMPhysical.LocalNative.Deterministic.PW
end
