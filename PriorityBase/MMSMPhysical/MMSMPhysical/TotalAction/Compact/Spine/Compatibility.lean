import MMSMPhysical.TotalAction.Compact.Spine.Spatial
import MMSMPhysical.TotalAction.Compact.Spine.Spectral

/-! BX47. The same calculus used in the observation estimate supplies
the Laplacian and both frequency comparisons in the spatial proof. -/
noncomputable section
open scoped RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 4000

namespace MMSMPhysical.TotalAction.Realize.R05.Compact

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

def Calculus.spatial (c : Calculus H) {d : ℕ} {k : ℝ} {B : H →ₗ[ℝ] H →ₗ[ℝ] H}
    (hk : 0 < k) (p : SpatialBounds d k (c.Q k) B c.grad)
    (cancel : ∀ f g, ⟪g, B f g⟫ = 0) : Spatial d k (c.Q k) B c.lap :=
  Spatial.ofBounds p (fun f => Real.sqrt_nonneg (c.moment 2 f)) cancel
    (c.commute k) c.grad_sq (c.below hk) (c.above hk)

end MMSMPhysical.TotalAction.Realize.R05.Compact
end
