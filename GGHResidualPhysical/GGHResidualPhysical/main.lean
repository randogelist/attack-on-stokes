import GGHResidualPhysical.Spine.Window
import GGHResidualPhysical.Spine.Shear
import GGHResidualPhysical.Spine.Time
import GGHResidualPhysical.Spine.Linear
import GGHResidualPhysical.Spine.Duhamel
import GGHResidualPhysical.Spine.Topology

/-!
# GGH_RESIDUAL_PHYSICAL, BX01–BX18

The public construction takes the spatial and energy data and the family
of linear segment solvers. Neither a Window.Model nor a proof of Matches
is an argument. The separate Integration.main imports the project flow.
-/
noncomputable section
namespace GGHResidualPhysical
open GGHResidualCH GGHResidualCH.Window Set MeasureTheory Filter
open scoped Topology
set_option autoImplicit false

variable {S H W Z : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]

namespace Scale
variable {X : Scale S H W Z} [CompleteSpace H] (F : Forms X) (R : X.LinearTheory)

theorem p00 : Matches (model F R) X.chart (momentumGraph X.ν X.D X.A X.B) X.ν :=
  model_matches F R

theorem physical_energy (n : ℕ) (r : ℝ → Z) : Quant.EnergyNonneg (model F R) n r := by
  intro _ v _
  exact Trace.energy_nonneg v

include F R in
theorem physical_complement {Γ : Set (ℝ → Z)} (hc : ∀ r ∈ Γ, ContinuousOn r unitTimes)
    (ha : Accum budget Γ) :
    (X.chart.exceptional X.graph X.ν Γ)ᶜ = X.chart.regular X.graph :=
  (model_matches F R).chart_complement hc ha

theorem passes {g : ℕ → ℝ → Z} (hg : Tendsto (fun j => budget (g j)) atTop (𝓝 0))
    (a : S) (n : ℕ) :
    Survives (model F R) a n ↔ ∃ j, Quant.Q (model F R) (2 * F.C) a n (g j) < 1 :=
  Quant.bx18_pass (model F R) hg a n (fun j => physical_energy F R n (g j))

include F R in
theorem fixed_family {d m : ℕ} {P : X.Spatial d m} (U : FirstMode P) :
    ∃ g : ℕ → ℝ → Z, Function.Injective g ∧
      (∀ j, X.graph.realized (fun u => AnalyticOnNhd ℝ u unitTimes) (g j)) ∧
      Tendsto (fun j => budget (g j)) atTop (𝓝 0) ∧
      (X.chart.exceptional X.graph X.ν (range g))ᶜ = X.chart.regular X.graph := by
  let c := X.ν * (2 * Real.pi)^2
  obtain ⟨_, hc, ha⟩ := Quant.shear_family c U.unit_norm
  exact ⟨_, Quant.shear_injective c U.unit_norm, U.realized, Quant.shear_small c U.unit_norm,
    physical_complement F R (fun r hr => (hc r hr).1) ha⟩

end Scale
end GGHResidualPhysical
end
