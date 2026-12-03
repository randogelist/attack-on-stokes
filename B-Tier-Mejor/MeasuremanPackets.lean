import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith

namespace Measureman

/-- A packet with inverse Fourier norm bounded by C/K can be made small
at every amplitude up to B by taking an integer frequency K. -/
theorem exists_packetFrequency {C B δ : ℝ} (hC : 0 ≤ C) (hδ : 0 < δ) :
    ∃ K : ℕ, 0 < K ∧ ∀ t : ℝ, |t| ≤ B → |t| * (C / (K : ℝ)) < δ := by
  obtain ⟨K, hK⟩ := exists_nat_gt (max 0 (B * C / δ))
  have hk : 0 < (K : ℝ) := (le_max_left _ _).trans_lt hK
  have hsmall : B * C < δ * (K : ℝ) := by
    have := (div_lt_iff₀ hδ).mp ((le_max_right _ _).trans_lt hK)
    simpa [mul_comm] using this
  refine ⟨K, by exact_mod_cast hk, fun t ht => ?_⟩
  calc
    |t| * (C / (K : ℝ)) ≤ B * (C / (K : ℝ)) :=
      mul_le_mul_of_nonneg_right ht (div_nonneg hC hk.le)
    _ < δ := by
      rw [← mul_div_assoc]
      exact (div_lt_iff₀ hk).mpr (by simpa [mul_comm] using hsmall)

/-- A unit-energy packet with critical norm at least one meets both size
tests at any signed amplitude at least 2R, for R > 1. -/
theorem packetAmplitude_large {R t critical : ℝ} (hR : 1 < R)
    (ht : 2 * R ≤ |t|) (hcritical : 1 ≤ critical) :
    R < |t| ^ 2 ∧ R < |t| * critical := by
  have hbase : R < |t| := by linarith
  have hone : 1 < |t| := hR.trans hbase
  have hpositive : 0 < |t| := zero_lt_one.trans hone
  constructor
  · have hmul := mul_lt_mul_of_pos_left hone hpositive
    exact hbase.trans (by simpa [pow_two] using hmul)
  · exact hbase.trans_le (by
      simpa using mul_le_mul_of_nonneg_left hcritical (abs_nonneg t))

end Measureman

#print axioms Measureman.exists_packetFrequency
#print axioms Measureman.packetAmplitude_large
