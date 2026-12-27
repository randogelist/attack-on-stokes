import MMSMPhysical.WholeThree.Spine.Transfer

/-!
MMSM on ℝ³ for the image of the registered T³ Fourier Gaussian.
The law is chosen before viscosity. The isolated whole-space theorem needs
only its own action nullity. The paired theorem uses the original CX on
the family with these two marginals.
-/

noncomputable section
open BTierLeanTreeMirror MMSMQuantumExclusion MeasureTheory
open BTierLeanTreeMirror.QUANTUM_EXCLUSION
open StrongMeasureman.TorusGaussian
open scoped ENNReal
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
set_option maxRecDepth 4000

namespace MMSMPhysical.WholeThree
open CXCore

/-- Global smooth finite-energy evolution for almost every original draw. -/
theorem sample_regular (ν : MMSM.RealViscosity)
    (cx : ZeroDefect fixed.μ (action ν)) :
    ∀ᵐ ω ∂standardLaw, ∃ (u : ModifiedNSE.Euclidean.Velocity 3)
      (p : ModifiedNSE.Euclidean.Pressure 3),
      ModifiedNSE.Euclidean.Evolution ν.val (wholeInput (d := 3) (draw ω)) u p ⊤ := by
  have h := null_exception ν fixed cx
  rw [fixed_eq_pushforward, Measure.map_apply measurable_draw
    (measurable_trace ν).compl, trace_eq ν] at h
  exact h

/-- No CX premise in any other domain, dimension or viscosity is needed. -/
theorem at_viscosity (ν : MMSM.RealViscosity)
    (cx : ZeroDefect fixed.μ (action ν)) :
    MMSM.FrontierAt fixed.μ (selected ν) ∧
    admitted ν = Regular threeWhole ν ∧
    admitted ν = regularityDomain (action ν) ∧
    IsGδ (admitted ν) ∧ Dense (admitted ν) ∧ fixed.μ (admitted ν) = 1 :=
  let hf := (cell_iff ν fixed).mpr cx
  ⟨hf, trace_eq ν, trace_eq_action ν, gdelta_trace ν,
    fixed.dense_of_null_compl (null_exception ν fixed cx), hf.2.2⟩

/-- Common regular data for an arbitrary prescribed sequence of viscosities. -/
theorem countable_viscosities (v : ℕ → MMSM.RealViscosity)
    (cx : ∀ j, ZeroDefect fixed.μ (action (v j))) :
    IsGδ (⋂ j, admitted (v j)) ∧ Dense (⋂ j, admitted (v j)) ∧
      fixed.μ (⋂ j, admitted (v j)) = 1 := by
  letI : IsProbabilityMeasure fixed.μ := fixed.prob
  have hn : fixed.μ (⋂ j, admitted (v j))ᶜ = 0 := by
    rw [Set.compl_iInter]
    exact measure_iUnion_null fun j => null_exception (v j) fixed (cx j)
  have hm : MeasurableSet (⋂ j, admitted (v j)) :=
    MeasurableSet.iInter fun j => measurable_trace (v j)
  exact ⟨IsGδ.iInter (fun j => gdelta_trace (v j)), fixed.dense_of_null_compl hn,
    (NativeImports.Nativizer02.ProbabilityMass.prob_compl_eq_zero_iff (μ := fixed.μ) hm).mp hn⟩

/-- One draw works in both domains for every viscosity in a prescribed sequence. -/
theorem paired_sample (v : ℕ → MMSM.RealViscosity)
    (ht : TorusThree.CX_T3) (hr : CX_R3) :
    ∀ᵐ ω ∂standardLaw, ∀ j : ℕ,
      ModifiedNSE.Periodic.Regular (d := 3) (v j).val (synthesis ω).val.1 ∧
      ModifiedNSE.Euclidean.Regular (v j).val (wholeInput (d := 3) (draw ω)) := by
  refine ae_all_iff.mpr fun j => ?_
  exact (TorusThree.sample_regular (v j) (ht (v j))).and (sample_regular (v j) (hr (v j)))

theorem main (cx : CX_R3) : MMSM_R3 := equivalence.mpr cx

theorem both_of_quantum_exclusion
    (cx : CX_quantum_exclusion Data (law coupledLaws)
      (profile LocalNative.Deterministic.PW.analysis.nativeFlows)) :
    TorusThree.MMSM_T3 ∧ MMSM_R3 :=
  ⟨TorusThree.main (coupled_cx cx).1, main (coupled_cx cx).2⟩

end MMSMPhysical.WholeThree
end
