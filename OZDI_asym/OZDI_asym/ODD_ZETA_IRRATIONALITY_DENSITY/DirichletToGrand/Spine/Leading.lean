import LanglandsAssembly.GrandRHTaylorObstruction

set_option autoImplicit false
noncomputable section

namespace Secondgen.Admission.OddURH.DirichletToGrand

open Filter LanglandsAssembly.GrandRHTaylorObstruction
open scoped Topology

/-- Real part of the expansion after subtracting the nearest simple poles
of F'/F. A zero of order m gives m copies of its phase. -/
def LeadingTerms (x : ℕ → ℂ) : Prop :=
  ∃ (m : ℕ) (u : Fin (m+1) → ℂ) (b : ℝ), (∀ i, ‖u i‖ = 1) ∧ 1 < b ∧
    Tendsto (fun n : ℕ => (x (n-1)).re / b ^ n + ∑ i, (u i ^ n).re) atTop (𝓝 0)

/-- The expansion property proved in Disk.pole_expansion. -/
def PoleExpansion (F : ℂ → ℂ) : Prop :=
  (∃ w ∈ Metric.ball (0 : ℂ) 1, F w = 0) → LeadingTerms (logarithmicTaylor F)

end Secondgen.Admission.OddURH.DirichletToGrand

end
