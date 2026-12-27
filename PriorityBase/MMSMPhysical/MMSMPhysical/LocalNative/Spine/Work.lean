import MMSMPhysical.LocalNative.Spine.Modes
import MMSMPhysical.LocalNative.Spine.Graph

/-!
Scalar Fourier work and the time calculus for its Hilbert-space integral.
The lift from scalar components to the actual product-measure solution
is isolated in LinearEstimates.energy.
-/

noncomputable section
open BTierLeanTreeMirror MeasureTheory Filter Set
open scoped ENNReal Interval InnerProductSpace Topology
set_option autoImplicit false
set_option maxHeartbeats 850000

namespace MMSMPhysical.LocalNative

/-- G02 with physical rate νρ² and a force one Bessel order below
the continuous trace. The upper coordinate is b times the trace. -/
theorem ScalarMode.trace_energy {T : ℝ} (ν ρ a : ℝ) (f : ℝ → ℝ)
    (hf : IntervalIntegrable f volume 0 T) :
    let b := Real.sqrt (1 + ρ^2)
    let v := ScalarMode.forcedHeatMode (ν * ρ^2) a (fun s => b * f s)
    v T ^ 2 = a ^ 2 + ∫ s in (0 : ℝ)..T,
      2 * ((b * v s) * f s) - 2*ν * ((b * v s)^2 - v s^2) := by
  let b := Real.sqrt (1 + ρ^2)
  let v := ScalarMode.forcedHeatMode (ν * ρ^2) a (fun s => b * f s)
  have he := ScalarMode.forcedHeatMode_energy (ν * ρ^2) a _ (hf.const_mul b)
  have hc : ContinuousOn v (uIcc 0 T) :=
    (ScalarMode.forcedHeatMode_evolution (ν * ρ^2) a _ (hf.const_mul b)).1.continuousOn
  have hw : IntervalIntegrable (fun t => 2 * ((b * f t) * v t)) volume 0 T :=
    ((hf.const_mul b).mul_continuousOn hc).const_mul 2
  have hD : IntervalIntegrable (fun t => 2 * (ν * ρ^2) * v t^2) volume 0 T :=
    ((hc.pow 2).intervalIntegrable).const_mul (2 * (ν * ρ^2))
  have hb : b ^ 2 = 1 + ρ^2 := Real.sq_sqrt (by positivity)
  have hi : (∫ s in (0 : ℝ)..T, 2 * ((b * v s) * f s) - 2*ν * ((b * v s)^2 - v s^2)) =
      ∫ s in (0 : ℝ)..T, 2 * ((b * f s) * v s) - 2 * (ν * ρ^2) * v s^2 := by
    apply intervalIntegral.integral_congr
    intro t _
    change 2 * (b * v t * f t) - 2 * ν * ((b * v t) ^ 2 - v t ^ 2) =
      2 * (b * f t * v t) - 2 * (ν * ρ ^ 2) * v t ^ 2
    rw [mul_pow b, hb]
    ring
  change v T ^ 2 + 2 * (ν * ρ^2) * (∫ t in (0 : ℝ)..T, v t ^ 2) =
    a ^ 2 + 2 * ∫ t in (0 : ℝ)..T, (b * f t) * v t at he
  change v T ^ 2 = a ^ 2 + ∫ s in (0 : ℝ)..T,
    2 * ((b * v s) * f s) - 2*ν * ((b * v s)^2 - v s^2)
  rw [hi, intervalIntegral.integral_sub hw hD, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul]
  linarith only [he]

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

def work (ν : MMSM.RealViscosity) (J : V →L[ℝ] V) (z g : ℝ → V) (t : ℝ) : ℝ :=
  2 * ⟪z t, g t⟫_ℝ - 2 * ν.val * (‖z t‖ ^ 2 - ‖J (z t)‖ ^ 2)

omit [CompleteSpace V] in
theorem work_integrable (ν : MMSM.RealViscosity) (J : V →L[ℝ] V)
    {h : ℝ} (z : Forcing V h) (x : GraphState V h) :
    IntervalIntegrable (work ν J z (GraphState.raw ν x)) volume 0 (slabLength h) := by
  apply (intervalIntegrable_iff_integrableOn_Icc_of_le (length_pos h).le).mpr
  have hz := Lp.memLp z
  have hg : MemLp (GraphState.raw ν x) 2 (slabMeasure h) :=
    (Lp.memLp x.snd).const_smul (Real.sqrt ν.val)
  have hw : Integrable (fun t => ⟪z t,GraphState.raw ν x t⟫_ℝ) (slabMeasure h) :=
    (hz.norm.integrable_mul hg.norm).mono' (hz.1.inner (𝕜 := ℝ) hg.1)
      (.of_forall fun _ => norm_inner_le_norm _ _)
  have hz₂ := hz.integrable_norm_pow (p := 2) (by decide)
  have hJ := (J.comp_memLp' hz).integrable_norm_pow (p := 2) (by decide)
  exact (hw.const_mul 2).sub ((hz₂.sub hJ).const_mul (2 * ν.val))

private theorem ac_replace {f g : ℝ → ℝ} {a b : ℝ}
    (hf : AbsolutelyContinuousOnInterval f a b) (he : EqOn f g (uIcc a b)) :
    AbsolutelyContinuousOnInterval g a b := by
  rw [absolutelyContinuousOnInterval_iff] at hf ⊢
  intro ε hε
  obtain ⟨δ,hδ,step⟩ := hf ε hε
  refine ⟨δ,hδ,fun E hE he' => lt_of_le_of_lt ?_ (step E hE he')⟩
  apply Finset.sum_le_sum
  intro j hj
  exact le_of_eq (congrArg₂ dist (he (hE.1 j hj).1).symm (he (hE.1 j hj).2).symm)

/-- The integrated identity on the closed interval suffices. No
derivative or absolute continuity of the trace is an extra input. -/
theorem work_calculus {h : ℝ} {e w : ℝ → ℝ} (c : ℝ)
    (hi : IntervalIntegrable w volume 0 (slabLength h))
    (identity : ∀ t ∈ Icc (0 : ℝ) (slabLength h), e t = c + ∫ r in (0 : ℝ)..t, w r) :
    AbsolutelyContinuousOnInterval e 0 (slabLength h) ∧
    ∀ᵐ t ∂slabMeasure h, deriv e t = w t := by
  let F := fun t => c + ∫ r in (0 : ℝ)..t, w r
  have hf : AbsolutelyContinuousOnInterval F 0 (slabLength h) :=
    (show ContDiffOn ℝ 1 (fun _ : ℝ => c) (uIcc 0 (slabLength h)) from
      contDiffOn_const).absolutelyContinuousOnInterval.add
      (hi.absolutelyContinuousOnInterval_intervalIntegral (c := 0) left_mem_uIcc)
  have he : EqOn F e (uIcc 0 (slabLength h)) := by
    rw [uIcc_of_le (length_pos h).le]
    intro t ht
    exact (identity t ht).symm
  refine ⟨ac_replace hf he,?_⟩
  unfold slabMeasure
  rw [← Measure.restrict_congr_set (μ := volume) (Ioo_ae_eq_Icc (a := 0) (b := slabLength h))]
  filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioo (a := 0) (b := slabLength h)),
    ae_restrict_of_ae hi.ae_hasDerivAt_integral] with t ht hd
  have hmem : t ∈ uIcc (0 : ℝ) (slabLength h) := by
    rw [uIcc_of_le (length_pos h).le]
    exact Ioo_subset_Icc_self ht
  have hF : HasDerivAt F (w t) t := (hd hmem 0 left_mem_uIcc).const_add c
  have agree : e =ᶠ[𝓝 t] F := by
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
    exact identity s (Ioo_subset_Icc_self hs)
  exact (hF.congr_of_eventuallyEq agree).deriv

end MMSMPhysical.LocalNative
end
