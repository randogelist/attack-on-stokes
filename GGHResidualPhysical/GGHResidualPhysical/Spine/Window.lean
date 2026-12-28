import GGHResidualPhysical.Spine.Segment
import GGHResidualPhysical.Spine.Modulus
import GGHResidualPhysical.Spine.Peak
import GGHResidualPhysical.Spine.Spatial

noncomputable section
namespace GGHResidualPhysical
open GGHResidualCH GGHResidualCH.Window Set MeasureTheory Filter
open scoped Topology
set_option autoImplicit false

variable {S H W Z : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]

namespace Scale
variable {X : Scale S H W Z} (F : Forms X)

/-- BX13. The continuation argument only inspects the last squared norm.
Uniform control of peaks is sufficient even when the final cut is a limit. -/
theorem restart (L : X.LocalSteps) (a : S) (n : ℕ) (B : ℝ)
    (h : ∀ t, 0 < t → t ≤ horizon n → ∀ v, X.Lift a n t none v → v.peak ≤ B) :
    ∃ v, X.Lift a n (horizon n) none v := by
  apply reach L a n none B (horizon_pos n) le_rfl
  intro t ht v hv
  exact (v.y_le (show t ∈ Icc 0 v.b from ⟨hv.1.le, hv.tag.ge⟩)).trans
    (h t hv.1 ht v hv)

/-- This constructor fills every field of the unchanged r4 record. -/
def assemble (L : X.LocalSteps) : Window.Model S (ℝ → Z) budget where
  Path := Trace H
  lift := X.Lift
  stop := X.Stop
  err := Trace.err
  energy := Trace.energy
  action := X.action
  peak := Trace.peak
  base := X.base
  mass := GGHResidualPhysical.mass
  C := F.C
  Cpos := F.Cpos
  nonneg _ := Real.sqrt_nonneg _
  mass_nonneg := mass_pos
  dilation := mass_bound
  unique _ _ _ _ _ _ hv hw := F.unique hv hw
  restrict _ _ _ v _ hv ht hn :=
    ⟨v.cut ht, hv.cut ht hn, X.action_cut v ht (hn.trans hv.tag.ge)⟩
  trial _ _ _ _ j _ _ _ _ hv _ := stopped_trial L hv j
  gronwall _ _ _ _ _ _ _ _ _ _ hv hs hw := F.gronwall hv hs hw
  first_exit _ _ _ _ _ _ h hn := Scale.first_exit h hn
  action_modulus _ _ _ _ hv := Scale.action_modulus hv
  energy_bound _ _ _ _ _ _ hv hw he := Scale.energy_bound hv hw he
  peak_bound _ _ _ _ hv := F.peak_bound hv
  restart := Scale.restart L

/-- BX14. The physical equivalence holds for all allowed options,
and every shortened cut uses the original n, including none. -/
theorem assembled_matches (L : X.LocalSteps) :
    Matches (assemble F L) X.chart X.graph X.ν where
  viscosity := X.positive
  mass n _ hr := mass_good n (good_continuous hr)
  lifts a n t i v ht hn hi := by
    change X.Lift a n t i v ↔ _
    unfold Lift
    rw [clean_allowed hi]
    exact ⟨fun h => h.2.2, fun h => ⟨ht, hn, h⟩⟩
  action a n t i v _ _ _ hv := by
    change X.Lift a n t i v at hv
    exact congrArg (fun b => X.chart.cost X.ν b v) hv.tag

variable [CompleteSpace H] (R : X.LinearTheory)

def model : Window.Model S (ℝ → Z) budget :=
  assemble F (localSteps_of_linear R)

theorem model_matches : Matches (model F R) X.chart X.graph X.ν :=
  assembled_matches F (localSteps_of_linear R)

end Scale
end GGHResidualPhysical
end
