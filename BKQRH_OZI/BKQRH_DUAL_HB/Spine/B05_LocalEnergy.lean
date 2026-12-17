import CX_01_OZDI.Spine.RR02_SpectralEnergy

noncomputable section
namespace BKQRHDualHB
open CX01OZDI

def localEnergy (p : Poly) (n : ℕ) : ℝ :=
  ‖coefficient p n‖ ^ 2

theorem localEnergy_nonneg (p : Poly) (n : ℕ) :
    0 ≤ localEnergy p n := by
  unfold localEnergy
  positivity

theorem minimal_localEnergy_pos (p : Poly) (hp : RRMinimal p) :
    ∃ n : ℕ, 0 < localEnergy p n := by
  obtain ⟨n, hn⟩ := rr_minimal_coefficient p hp
  refine ⟨n, ?_⟩
  have hnorm : 0 < ‖coefficient p n‖ := norm_pos_iff.mpr hn
  unfold localEnergy
  positivity

end BKQRHDualHB
#print axioms BKQRHDualHB.minimal_localEnergy_pos
