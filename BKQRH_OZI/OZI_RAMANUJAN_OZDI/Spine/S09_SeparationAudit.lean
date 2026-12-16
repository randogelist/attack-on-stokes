import OZI_RAMANUJAN_OZDI.Spine.S08_CanonicalLocalization
open Filter Topology
namespace OZI_RAMANUJAN_OZDI
theorem eventual_positive_of_nonzero (E : ℕ → ℝ) (z : ℂ)
    (hz : z ≠ 0) (hLimit : Tendsto E atTop (𝓝 (‖z‖ ^ 2))) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ n in atTop, ε ≤ E n := by
  have hp : 0 < ‖z‖ ^ 2 := pow_pos (norm_pos_iff.mpr hz) 2
  refine ⟨‖z‖ ^ 2 / 2, by linarith, ?_⟩
  have hlt : ‖z‖ ^ 2 / 2 < ‖z‖ ^ 2 := by linarith
  filter_upwards [hLimit.eventually (Ioi_mem_nhds hlt)] with n hn
  exact le_of_lt hn
end OZI_RAMANUJAN_OZDI
