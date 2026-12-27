import MMSMPhysical.WholeThree.Spine.Law

/-! Regularity is measured separately for the two evolutions. The operator
sends initial data to initial data. No commutation with NSE is required. -/

noncomputable section
open BTierLeanTreeMirror MMSMQuantumExclusion MeasureTheory
open BTierLeanTreeMirror.QUANTUM_EXCLUSION
open scoped ENNReal
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
set_option maxRecDepth 4000

namespace MMSMPhysical.WholeThree
open CXCore

def CX_R3 : Prop := ∀ ν : MMSM.RealViscosity, ZeroDefect fixed.μ (action ν)

def MMSM_R3 : Prop := ∀ ν : MMSM.RealViscosity, MMSM.FrontierAt fixed.μ (selected ν)

theorem equivalence : MMSM_R3 ↔ CX_R3 :=
  forall_congr' fun ν => cell_iff ν fixed

/-- Admitted periodic data whose image fails whole-space admission. -/
def gap (ν : MMSM.RealViscosity) : Set (Data threeTorus) :=
  (operator ⁻¹' (admitted ν)ᶜ) ∩ TorusThree.admitted ν

theorem exception_pullback (ν : MMSM.RealViscosity) :
    fixed.μ (admitted ν)ᶜ = TorusThree.Fourier.fixed.μ (operator ⁻¹' (admitted ν)ᶜ) := by
  rw [fixed_eq_map, Measure.map_apply operator.continuous.measurable (measurable_trace ν).compl]

theorem gap_mass (ν : MMSM.RealViscosity)
    (ht : ZeroDefect TorusThree.Fourier.fixed.μ (TorusThree.action ν)) :
    TorusThree.Fourier.fixed.μ (gap ν) = fixed.μ (admitted ν)ᶜ := by
  rw [exception_pullback]
  exact measure_inter_conull (TorusThree.null_exception ν TorusThree.Fourier.fixed ht)

/-- Exactly what remains if only the periodic CX is supplied. -/
theorem transfer_iff (ht : TorusThree.CX_T3) :
    MMSM_R3 ↔ ∀ ν, TorusThree.Fourier.fixed.μ (gap ν) = 0 := by
  rw [equivalence]
  unfold CX_R3
  apply forall_congr'
  intro ν
  change fixed.μ (regularityDomain (action ν))ᶜ = 0 ↔ _
  rw [gap_mass ν (ht ν), trace_eq_action]

/-- The outstanding probability assertion, including failure exactly at n+1. -/
theorem cx_iff_duration :
    CX_R3 ↔ ∀ (ν : MMSM.RealViscosity) (n : ℕ),
      fixed.μ {a | duration threeWhole ν a ≤ ((n + 1 : ℕ) : ℝ≥0∞)} = 0 := by
  unfold CX_R3
  apply forall_congr'
  intro ν
  rw [zeroDefect_iff_horizon_null]
  apply forall_congr'
  intro n
  have he : {a : Data threeWhole | action ν n a = ∞} =
      {a | duration threeWhole ν a ≤ ((n + 1 : ℕ) : ℝ≥0∞)} := by
    ext a
    simp only [Set.mem_setOf_eq, ← not_lt, ← finite_action_iff ν n a, not_ne_iff]
  rw [he]

/-- Specialize the original all-cases premise at the two prescribed laws. -/
theorem coupled_cx
    (cx : CX_quantum_exclusion Data (law coupledLaws)
      (profile LocalNative.Deterministic.PW.analysis.nativeFlows)) :
    TorusThree.CX_T3 ∧ CX_R3 := by
  constructor
  · intro ν
    have h := cx threeTorus ν
    rw [law_torus] at h
    exact h
  · intro ν
    have h := cx threeWhole ν
    rw [law_whole] at h
    exact h

end MMSMPhysical.WholeThree
end
