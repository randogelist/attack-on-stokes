import MAJOR_MAJOR_STRONG_MEASUREMAN_ALL_DIMENSIONS.dependencies.MMObjects
import XRegular.Action

/-! Node 20 on one datum and one finite physical time interval. -/

open Filter MeasureTheory Set AttackOnStokes.XRegular
open scoped ENNReal Topology

namespace StrongMeasureman.AllDimensions

/-- A divergent sequence of integrated lower bounds forces the supremum of the
actual cutoff actions at the same horizon to be infinite. -/
theorem iSup_action_eq_top_of_lower_integrals
    {q lower : ℕ → ℝ → ℝ≥0∞} {H : ℝ} {cutoff : ℕ → ℕ}
    (hbelow : ∀ j, ∀ᵐ t ∂volume.restrict (Icc 0 H), lower j t ≤ q (cutoff j) t)
    (hdiv : Tendsto (fun j => action lower H j) atTop (𝓝 ⊤)) :
    (⨆ n, action q H n) = ⊤ := by
  apply top_unique
  apply le_of_tendsto hdiv
  exact Eventually.of_forall fun j =>
    (lintegral_mono_ae (hbelow j)).trans (le_iSup (action q H) (cutoff j))

/-- The node 20 action witness, the preterminal bound from node 12, and
soundness of the node 00 trace exclude the same datum from global admission. -/
theorem heisenbergEhrenfest_obstruction {D : Type} (M : Model D)
    {a : D} {H : ℝ} {τ : ℝ≥0∞} {B : ℕ → ℝ≥0∞}
    (hs : M.admitted ⊆ M.regular) (hregular : a ∈ M.regular → τ = ⊤)
    (hbefore : ENNReal.ofReal H < τ → (⨆ n, B n) < ⊤)
    (hpass : (⨆ n, B n) = ⊤) :
    τ ≤ ENNReal.ofReal H ∧ a ∉ M.regular ∧ a ∉ M.admitted := by
  have hstop : τ ≤ ENNReal.ofReal H :=
    le_of_not_gt fun h => (hbefore h).ne hpass
  have hirregular : a ∉ M.regular :=
    fun ha => (hstop.trans_lt ENNReal.ofReal_lt_top).ne (hregular ha)
  exact ⟨hstop, hirregular, fun ha => hirregular (hs ha)⟩

end StrongMeasureman.AllDimensions
