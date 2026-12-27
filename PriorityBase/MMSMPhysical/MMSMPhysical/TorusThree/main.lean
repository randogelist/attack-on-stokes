import MMSMPhysical.TorusThree.Spine.Cell
import MMSMPhysical.TorusThree.Spine.Sampler

/-!
MMSM on the unit three-torus for StrongMeasureman.TorusGaussian.fieldLaw.
The physical readout of the Gaussian is fixed independently of viscosity.
CX is restricted to that law and the T³ action of the r15 native flow.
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

namespace MMSMPhysical.TorusThree
open CXCore

def CX_T3 : Prop := ∀ ν : MMSM.RealViscosity, ZeroDefect Fourier.fixed.μ (action ν)

def MMSM_T3 : Prop := ∀ ν : MMSM.RealViscosity, MMSM.FrontierAt Fourier.fixed.μ (selected ν)

theorem equivalence : MMSM_T3 ↔ CX_T3 :=
  forall_congr' fun ν => cell_iff ν Fourier.fixed

/-- The outstanding probability assertion, including failure exactly at n+1. -/
theorem cx_iff_duration :
    CX_T3 ↔ ∀ (ν : MMSM.RealViscosity) (n : ℕ),
      Fourier.fixed.μ {a | duration threeTorus ν a ≤ ((n + 1 : ℕ) : ℝ≥0∞)} = 0 := by
  unfold CX_T3
  apply forall_congr'
  intro ν
  rw [zeroDefect_iff_horizon_null]
  apply forall_congr'
  intro n
  have he : {a : Data threeTorus | action ν n a = ∞} =
      {a | duration threeTorus ν a ≤ ((n + 1 : ℕ) : ℝ≥0∞)} := by
    ext a
    simp only [Set.mem_setOf_eq, ← not_lt, ← finite_action_iff ν n a, not_ne_iff]
  rw [he]

/-- On the original product probability space the same velocity-pressure
pair works through every positive finite horizon of a given draw. -/
theorem sample_regular (ν : MMSM.RealViscosity)
    (cx : ZeroDefect Fourier.fixed.μ (action ν)) :
    ∀ᵐ ω ∂standardLaw, ∃ (u : ModifiedNSE.Physical.Velocity 3)
      (p : ModifiedNSE.Periodic.Pressure 3), ∀ T : ℝ, 0 < T →
      ModifiedNSE.Periodic.ClassicalOn ν.val (synthesis ω).val.1 u p T := by
  have h := null_exception ν Fourier.fixed cx
  rw [Fourier.fixed_eq_pushforward, Measure.map_apply Fourier.measurable_draw
    (measurable_trace ν).compl, trace_eq ν] at h
  exact h

/-- No CX premise in any other domain, dimension or viscosity is needed. -/
theorem at_viscosity (ν : MMSM.RealViscosity)
    (cx : ZeroDefect Fourier.fixed.μ (action ν)) :
    MMSM.FrontierAt Fourier.fixed.μ (selected ν) ∧
    admitted ν = Regular threeTorus ν ∧
    admitted ν = regularityDomain (action ν) ∧
    IsGδ (admitted ν) ∧ Dense (admitted ν) ∧ Fourier.fixed.μ (admitted ν) = 1 :=
  let hf := (cell_iff ν Fourier.fixed).mpr cx
  ⟨hf, trace_eq ν, trace_eq_action ν, gdelta_trace ν,
    Fourier.fixed.dense_of_null_compl (null_exception ν Fourier.fixed cx), hf.2.2⟩

/-- Common regular data for an arbitrary prescribed sequence of viscosities. -/
theorem countable_viscosities (v : ℕ → MMSM.RealViscosity)
    (cx : ∀ j, ZeroDefect Fourier.fixed.μ (action (v j))) :
    IsGδ (⋂ j, admitted (v j)) ∧ Dense (⋂ j, admitted (v j)) ∧
      Fourier.fixed.μ (⋂ j, admitted (v j)) = 1 := by
  letI : IsProbabilityMeasure Fourier.fixed.μ := Fourier.fixed.prob
  have hn : Fourier.fixed.μ (⋂ j, admitted (v j))ᶜ = 0 := by
    rw [Set.compl_iInter]
    exact measure_iUnion_null fun j => null_exception (v j) Fourier.fixed (cx j)
  have hm : MeasurableSet (⋂ j, admitted (v j)) :=
    MeasurableSet.iInter fun j => measurable_trace (v j)
  exact ⟨IsGδ.iInter (fun j => gdelta_trace (v j)), Fourier.fixed.dense_of_null_compl hn,
    (NativeImports.Nativizer02.ProbabilityMass.prob_compl_eq_zero_iff (μ := Fourier.fixed.μ) hm).mp hn⟩

/-- The Gaussian and all deterministic inputs are constructed. -/
theorem main (cx : CX_T3) : MMSM_T3 := equivalence.mpr cx

end MMSMPhysical.TorusThree
end
