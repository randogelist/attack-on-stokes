import MMSMPhysical.LocalNative.Deterministic.PW.main
import Mathlib.Topology.GDelta.Basic

/-! The native three-torus cell. A single viscosity uses only its own
zero-defect hypothesis. The event, action and topology are independent of
the probability argument. -/

noncomputable section
open BTierLeanTreeMirror MMSMQuantumExclusion MeasureTheory
open BTierLeanTreeMirror.QUANTUM_EXCLUSION
open scoped ENNReal
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
set_option maxRecDepth 4000

namespace MMSMPhysical.TorusThree
open CXCore LocalNative.Deterministic.PW

def selected (ν : MMSM.RealViscosity) := analysis.selected threeTorus ν
def evolution (ν : MMSM.RealViscosity) := profile analysis.nativeFlows threeTorus ν
def admitted (ν : MMSM.RealViscosity) := (selected ν).admitted
def survives (ν : MMSM.RealViscosity) (n : ℕ) := (evolution ν).survives n
def action (ν : MMSM.RealViscosity) := (evolution ν).action ν

variable (ν : MMSM.RealViscosity)

theorem calibrated : (evolution ν).Calibrated ν :=
  restart_calibrated (analysis.nativeFlows threeTorus ν)
    (analysis.solvers threeTorus ν).restart

theorem finite_action_iff (n : ℕ) (a : Data threeTorus) :
    action ν n a ≠ ∞ ↔ ((n + 1 : ℕ) : ℝ≥0∞) < duration threeTorus ν a :=
  analysis.finite_action threeTorus ν n a

theorem trace_eq : admitted ν = Regular threeTorus ν :=
  analysis.trace_eq threeTorus ν

theorem trace_eq_action : admitted ν = regularityDomain (action ν) :=
  (trace_eq ν).trans (analysis.action_eq threeTorus ν).symm

theorem trace_eq_windows : admitted ν = ⋂ n : ℕ, survives ν n := by
  rw [trace_eq, (analysis.nativeFlows threeTorus ν).regular_eq]
  ext a
  rw [Set.mem_iInter]
  exact (evolution ν).regular_iff_windows a

theorem open_window (n : ℕ) : IsOpen (survives ν n) :=
  (analysis.nativeGraphs threeTorus ν).open_survival n

theorem measurable_trace : MeasurableSet (admitted ν) :=
  (analysis.nativeGraphs threeTorus ν).measurable_admitted

theorem gdelta_trace : IsGδ (admitted ν) := by
  rw [trace_eq_windows]
  exact IsGδ.iInter_of_isOpen (open_window ν)

theorem zero_survives (n : ℕ) : (0 : Data threeTorus) ∈ survives ν n := by
  let G := analysis.nativeGraphs threeTorus ν
  have hit : (G.slab n).Hit 0 0 := by simp [Stokes.Hit, Stokes.residual]
  exact (G.m3_evidence n 0 0 hit).1

theorem zero_admitted : (0 : Data threeTorus) ∈ admitted ν := by
  rw [trace_eq_windows]
  exact Set.mem_iInter.mpr (zero_survives ν)

variable (L : FixedLaw (Data threeTorus))

/-- Unconditional positivity for each finite horizon. -/
theorem window_pos (n : ℕ) : 0 < L.μ (survives ν n) := by
  letI : L.μ.IsOpenPosMeasure := L.support
  exact (open_window ν n).measure_pos L.μ ⟨0, zero_survives ν n⟩

theorem windows_iff :
    MMSM.FrontierAt L.μ (selected ν) ↔ ∀ n : ℕ, L.μ (survives ν n)ᶜ = 0 :=
  (analysis.nativeGraphs threeTorus ν).all_windows L

theorem cell_iff :
    MMSM.FrontierAt L.μ (selected ν) ↔ ZeroDefect L.μ (action ν) :=
  (windows_iff ν L).trans ((evolution ν).zero_iff_survival L.μ (calibrated ν)).symm

theorem exception_eq :
    exclusionMeasure L.μ (action ν) = L.μ.restrict (admitted ν)ᶜ := by
  change L.μ.restrict (regularityDomain (action ν))ᶜ = _
  rw [trace_eq_action]

theorem null_exception (h : ZeroDefect L.μ (action ν)) :
    L.μ (admitted ν)ᶜ = 0 := by
  rw [trace_eq_action]
  exact h

theorem regular_ae (h : ZeroDefect L.μ (action ν)) :
    ∀ᵐ a ∂L.μ, ModifiedNSE.Periodic.Regular ν.val (periodicInput (d := 3) a) := by
  have he := null_exception ν L h
  rw [trace_eq] at he
  exact he

end MMSMPhysical.TorusThree
end
