import Mathlib.Analysis.InnerProductSpace.Basic

/-! The squared-distance identity gives the same strong trace in a real
or complex inner-product space, with no completeness assumption. -/

namespace NativeTopology
open Filter
open scoped Topology

theorem tendsto_of_energy_pairing {𝕜 ι E : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] {l : Filter ι} {f : ι → E} {a : E}
    (hpair : Tendsto (fun i => RCLike.re (inner 𝕜 (f i) a)) l (𝓝 (‖a‖ ^ 2)))
    (henergy : ∀ᶠ i in l, ‖f i‖ ^ 2 ≤ ‖a‖ ^ 2) : Tendsto f l (𝓝 a) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have lower : ‖a‖ ^ 2 - ε ^ 2 / 2 < ‖a‖ ^ 2 := sub_lt_self _ (by positivity)
  filter_upwards [hpair.eventually (lt_mem_nhds lower), henergy] with i hi hb
  rw [dist_eq_norm]
  apply (sq_lt_sq₀ (norm_nonneg _) hε.le).mp
  rw [norm_sub_sq (𝕜 := 𝕜)]
  linarith

end NativeTopology
