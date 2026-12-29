import PNorm.SCBAnalysis.core
import PNorm.SCBAnalysis.Spine.NativeFlow
import PNorm.SCBAnalysis.Spine.NativeCoding

/-!
Analytical link from the SCB register. PreLean r1.
The native realization and the infinite-budget bound are hypotheses.
-/
set_option autoImplicit false
open Filter
open scoped Topology
namespace PNorm.SCBAnalysis

/-- Full threshold-to-mode conclusion on one fixed smooth image. -/
theorem analytical_link {S : Spectrum}
    (flow : NativeRealization S) (pass237 : S.passesOften)
    (hs : SCBNativeJoint.SCB) : NativeVisits S := by
  obtain ⟨T, B, h, ⟨cal⟩⟩ := realize flow hs
  exact native_visits (h.fixed76 pass237) cal

theorem complexity {S : Spectrum} (C : PrefixData S)
    (flow : NativeRealization S) (pass237 : S.passesOften) :
    SCBNativeJoint.Complexity :=
  fun hs => C.separate (native_escapes (analytical_link flow pass237 hs))

theorem alpha_zero {S : Spectrum} (C : PrefixData S) (R : Receiver)
    (flow : NativeRealization S) (pass237 : S.passesOften)
    (hs : SCBNativeJoint.SCB) : R.density = 0 :=
  R.zero_iff_ne.mpr (complexity C flow pass237 hs)

/-- Reuse the frozen physical implication. -/
theorem joint {S : Spectrum} (C : PrefixData S)
    (flow : NativeRealization S) (pass237 : S.passesOften) :
    SCBNativeJoint.Statement :=
  SCBNativeJoint.assemble (complexity C flow pass237)

theorem comparison {S : Spectrum} (C : PrefixData S)
    (flow : NativeRealization S) (pass237 : S.passesOften) :
    SCBGoal02.Comparison :=
  SCBGoal02.joint_iff.mpr (joint C flow pass237)

/-- One statement retaining both the physical witness and the series. -/
theorem main {S : Spectrum} (C : PrefixData S) (R : Receiver)
    (flow : NativeRealization S) (pass237 : S.passesOften) :
    SCBNativeJoint.SCB →
    NativeVisits S ∧ ¬ SCBNativeJoint.NSE_global ∧ PNorm.P ≠ PNorm.NP ∧ R.density = 0 := by
  intro hs
  have hv := analytical_link flow pass237 hs
  have hn := C.separate (native_escapes hv)
  exact ⟨hv, SCBNativeJoint.physical hs, hn, R.zero_iff_ne.mpr hn⟩

/-- In the zero branch the per-code eventual rejection law suffices
to identify the passing-stage limit with the weighted series. -/
theorem passing_stages {S : Spectrum} (C : PrefixData S) (R : Receiver)
    (flow : NativeRealization S) (pass237 : S.passesOften)
    {Pass : ℕ → Prop} (sound : StageSound R.correct Pass)
    (hs : SCBNativeJoint.SCB) :
    R.density = 0 ∧ Tendsto (stageRatio Pass) atTop (𝓝 R.density) := by
  have hz := alpha_zero C R flow pass237 hs
  refine ⟨hz, ?_⟩
  rw [hz]
  exact stages_zero sound hz

end PNorm.SCBAnalysis
