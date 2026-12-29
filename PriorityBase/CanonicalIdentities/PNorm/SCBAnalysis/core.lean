import PNorm.SCBAnalysis.Spine.Fixed
import PNorm.SCBAnalysis.Spine.Stages

/-! Mathlib-only endpoint of the analytical transfer. -/
set_option autoImplicit false
open Filter
open scoped Topology
namespace PNorm.SCBAnalysis

theorem bridge {S : Spectrum} {T : Trace} {B : Accounting S}
    (h : Transport S T B) (hp : S.passesOften) {Correct : ℕ → Prop}
    (compile : ∀ w, Correct w → ∃ j, Solves S.verify S.answers j) :
    Summable (T.quietCost S) ∧ T.fixedVisits S ∧
    (¬ ∃ j, Solves S.verify S.answers j) ∧ alpha Correct = 0 :=
  ⟨h.summable242, h.fixed76 hp, h.no_solver hp, h.alpha_zero hp compile⟩

theorem bridge_stages {S : Spectrum} {T : Trace} {B : Accounting S}
    (h : Transport S T B) (hp : S.passesOften) {Correct Pass : ℕ → Prop}
    (compile : ∀ w, Correct w → ∃ j, Solves S.verify S.answers j)
    (hs : StageSound Correct Pass) :
    alpha Correct = 0 ∧ Tendsto (stageRatio Pass) atTop (𝓝 0) := by
  have hz := h.alpha_zero hp compile
  exact ⟨hz, stages_zero hs hz⟩

end PNorm.SCBAnalysis
