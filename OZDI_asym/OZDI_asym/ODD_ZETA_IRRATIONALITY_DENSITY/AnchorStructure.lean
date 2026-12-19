import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.PowerDensity
import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.OneAtom

/-!
One coefficient versus a density of auxiliary values. The finite-rank
hypothesis and the positive numerical density input are separate.
-/

namespace Secondgen.Admission.Anchored

open OZDIAsym.LogarithmicDensity

/-- A common arithmetic rank bound is equivalent to passing every fixed-site
test on a set with the supplied logarithmic density lower bound. -/
theorem atomTwo_iff_power_density (hBR : CX_BR) (K : ℕ)
    (r s : ℕ → ℚ) (hrs : ∀ i, r i ≠ s i)
    {η : ℝ} (hη : 0 < η) (hg : η ≤ logLower good) :
    FiniteDimensional ℚ (atomTwoSpace K) ↔
      ∀ k : ℕ, η ≤ logLower (powerSuccess k r s) := by
  rw [← all_outsideQ_iff_finite_atomTwo_rank hBR K]
  exact forall_congr' fun k => fixed_iff_power_logLower k r s (fun i _ => hrs i) hη hg

#print axioms fixed_iff_cofinal_mix
#print axioms fixed_iff_anchor_descent
#print axioms fixed_iff_diagonal
#print axioms power_mix_iff
#print axioms fixed_iff_power_logLower_half_local
#print axioms all_outsideQ_iff_finite_atomTwo_rank
#print axioms atomTwo_iff_power_density

end Secondgen.Admission.Anchored
