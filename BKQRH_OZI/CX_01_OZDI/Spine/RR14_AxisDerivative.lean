import CX_01_OZDI.Spine.RR13_RealAxis

noncomputable section
namespace CX01OZDI

-- Isolate the real scalar derivative uniqueness argument from the complex API.
theorem rr_axis_scalar_zero (g : ℝ → ℝ) (x d : ℝ)
    (hg : HasDerivAt g d x)
    (hz : g =ᶠ[nhds x] (fun _ : ℝ => (0 : ℝ))) : d = 0 := by
  have hzero : HasDerivAt (fun _ : ℝ => (0 : ℝ)) 0 x := by simpa using (hasDerivAt_const x (0 : ℝ))
  have hgzero : HasDerivAt g 0 x := hzero.congr_of_eventuallyEq hz
  exact hg.unique hgzero

-- Remaining chain-rule API contract, explicitly scoped to the native jet.
def RRAxisScalarDerivative : Prop :=
  ∀ m : ℕ, ∀ x : ℝ, 1 < x →
    HasDerivAt (fun t : ℝ => (iteratedDeriv m riemannZeta (t : ℂ)).im)
      (iteratedDeriv (m + 1) riemannZeta (x : ℂ)).im x

theorem rr_axis_step_of_scalar (hd : RRAxisScalarDerivative) :
    RRZetaAxisStep := by
  intro m hm x hx
  apply rr_axis_scalar_zero _ x _ (hd m x hx)
  filter_upwards [Ioi_mem_nhds hx] with t ht
  exact hm t ht

end CX01OZDI
