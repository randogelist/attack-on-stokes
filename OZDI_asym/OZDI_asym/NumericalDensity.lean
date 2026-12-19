import OZDI_asym.NumericalDensity.Windows

/-!
# Positive lower density of transcendental odd-zeta values

Optional target +OZDI_asym.NumericalDensity:leanArts.
The numerical window hypothesis remains open. This module does not
declare it as an axiom. The same ρ occurs in the assumption and bound.
-/

noncomputable section

namespace Secondgen.Admission

open Filter OZDIAsym.NumericalDensity
open scoped Classical

/-- Fixed-rate receiver. Both the argument of ζ and the count start at
the same index as in the paper: r = 1 gives ζ(5). -/
theorem OZDI_NUMERICAL_DENSITY {ρ : ℝ} (input : 0 < ρ ∧ WindowInput ρ) :
    ρ / 2 ≤ liminf (fun N : ℕ =>
      (((Finset.Icc 1 N).filter (fun r : ℕ =>
        Transcendental ℚ (riemannZeta ((2 * r + 3 : ℕ) : ℂ)))).card : ℝ) / N) atTop := by
  change ρ / 2 ≤ liminf (fun N : ℕ => ((sites N).card : ℝ) / N) atTop
  have hb : IsCoboundedUnder (· ≥ ·) atTop
      (fun N : ℕ => ((sites N).card : ℝ) / N) :=
    isCoboundedUnder_ge_of_le atTop (x := (1 : ℝ)) fraction_le_one
  exact le_liminf_of_le hb (eventual_half input.2)

/-- The existential form requires a single positive ρ for all large N. -/
theorem OZDI_NUMERICAL_DENSITY_exists (input : ∃ ρ : ℝ, 0 < ρ ∧ WindowInput ρ) :
    ∃ ρ : ℝ, 0 < ρ ∧
      ρ / 2 ≤ liminf (fun N : ℕ => ((sites N).card : ℝ) / N) atTop := by
  obtain ⟨ρ, hρ⟩ := input
  exact ⟨ρ, hρ.1, OZDI_NUMERICAL_DENSITY hρ⟩

end Secondgen.Admission

end
