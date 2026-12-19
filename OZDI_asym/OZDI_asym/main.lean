import OZDI_asym.Spine.Windows

/-!
# OZDI_asym for fixed finite polynomial families

No degree restriction is imposed across families. The cutoff depends on
the family. The variables are the actual complex odd-zeta jets at a common
translation. This is a source candidate for a native Lean 4.33.0 check.
-/

namespace Secondgen.Admission

open OZDIAsym

/-- The uniform interval count implies density one. The stronger common
tail and the margin (r+1)^(-2r) are part of the statement. -/
theorem OZDI_asym (S : Finset (MvPolynomial Index ℂ)) :
    ∃ C : ℕ,
      (∀ r ≥ C, ∀ P ∈ S, P ≠ 0 →
        (1 / (((r : ℝ) + 1) ^ 2)) ^ r < ‖MvPolynomial.aeval (shiftedJet r) P‖) ∧
      (∀ u N : ℕ, failures S u N ≤ C) :=
  tail_and_windows S

end Secondgen.Admission
