import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.WaveDirection
import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.WaveBound
import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.CenteredRank
import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.AnchorIteration

/-! A rank-preserving family of sequences for testing the odd rows. -/

noncomputable section

namespace Secondgen.Admission.Anchored

open OZDIAsym.OddDensity

def model (k : ℕ) (c t : ℝ) (j : ℕ) : ℝ :=
  centered j + c * wave (2*Real.pi) j + t * direction k j

theorem model_rank (hBR : CX_BR) (k : ℕ) (c : ℝ) :
    Set.Countable {t : ℝ | ¬ InfiniteRank (model k c t)} :=
  rank_stability (centered_infiniteRank hBR) k (direction_ratio k) c

theorem direction_bound (k : ℕ) :
    ∃ B : ℝ, 0 < B ∧ ∀ j, |direction k j| ≤ B * centered j := by
  obtain ⟨A, hA, ha⟩ := wave_bound (4 * Real.pi)
  obtain ⟨B, hB, hb⟩ := wave_bound (2 * Real.pi)
  refine ⟨A + 2^(2*k+2) * B, by positivity, ?_⟩
  intro j
  unfold direction
  apply (abs_sub _ _).trans
  rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (2:ℝ)^(2*k+2)), add_mul, mul_assoc]
  exact add_le_add (ha j) (mul_le_mul_of_nonneg_left (hb j) (by positivity))

#print axioms model_rank
#print axioms direction_bound

end Secondgen.Admission.Anchored

end
