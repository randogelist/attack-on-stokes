import MMSMPhysical.TotalAction.Compact.Spine.Skew
import MMSMPhysical.TotalAction.Compact.Spine.Decay

/-! BX44. A single time-independent bound for the bilinear operator. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace BigOperators ENNReal
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 4000

namespace MMSMPhysical.TotalAction.Realize.R05.Compact
namespace Frequencies

variable {X : Type} [MeasurableSpace X] [AddCommGroup X] {d : ℕ}
    {a : Frequencies X d} [SFinite a.σ] {B : ↥(a.core) →ₗ[ℝ] ↥(a.core) →ₗ[ℝ] ↥(a.core)}

theorem Grid.estimate (p : a.Grid) (law : a.TransportLaw B) :
    ∃ (n : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ f g : ↥(a.core), ‖B f g‖ ≤
      C * Real.sqrt (a.calculus.moment 0 f + a.calculus.moment n f) *
        Real.sqrt (a.calculus.moment 2 g) := by
  obtain ⟨n,C,hC,h⟩ := p.toGeometry.sobolev
  refine ⟨n,C,hC,fun f g => ?_⟩
  exact (p.first_of_integrable law (f := f) (h f).1 g).trans
    (mul_le_mul_of_nonneg_right (h f).2 (Real.sqrt_nonneg (a.calculus.moment 2 g)))

end Frequencies
end MMSMPhysical.TotalAction.Realize.R05.Compact
end
