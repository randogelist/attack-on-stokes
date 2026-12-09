import MontgomeryTheoremPackage.Spine.WA01_MONTGOMERY_UNIFORM_BOUNDARY.SUB_PACKAGE_MAIN
import Mathlib.Tactic.Linarith

/-!
# WA04: low-zero envelope plus uniform tail

This is the exact A-Tierable replacement for the former opaque WX01 boundary
provider.  It separates the upper-bound mechanism into a low-frequency model,
a symmetric amplitude envelope, and a uniformly vanishing normalized tail.
-/

namespace MontgomeryTheoremPackage
namespace Spine
namespace WA04_MONTGOMERY_LOW_ZERO_ENVELOPE_TAIL

/-- Uniform asymptotic closeness at infinity. -/
def EventuallyCloseAtTop (f g : ℝ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε →
    ∃ X : ℝ, ∀ x : ℝ, X ≤ x →
      g x - ε ≤ f x ∧ f x ≤ g x + ε

/--
A low-zero model whose absolute size is controlled by an amplitude envelope,
whose envelope has the Montgomery upper constant, and whose tail uniformly
approximates the normalized prime error.
-/
structure Holds (ψ : PrimeCountingProfile) : Prop where
  block : ℝ → ℝ
  amplitude : ℝ → ℝ
  block_bounded : ∀ x : ℝ, -amplitude x ≤ block x ∧ block x ≤ amplitude x
  amplitude_upper : EventuallyLEAtTop amplitude montgomeryConstant
  tail_close : EventuallyCloseAtTop (normalizedPrimeError ψ) block

/-- WA04 theoremically supplies the two-sided WA01 boundary package. -/
theorem to_WA01 {ψ : PrimeCountingProfile} (h : Holds ψ) :
    WA_MONTGOMERY_UNIFORM_BOUNDARY ψ := by
  constructor
  · intro ε hε
    have hhalf : 0 < ε / 2 := by linarith
    rcases h.amplitude_upper (ε / 2) hhalf with ⟨Xa, ha⟩
    rcases h.tail_close (ε / 2) hhalf with ⟨Xt, ht⟩
    refine ⟨max Xa Xt, ?_⟩
    intro x hx
    have hxa : Xa ≤ x := le_trans (le_max_left Xa Xt) hx
    have hxt : Xt ≤ x := le_trans (le_max_right Xa Xt) hx
    have hamp := ha x hxa
    have hblock := (h.block_bounded x).2
    have htail := (ht x hxt).2
    linarith
  · intro ε hε
    have hhalf : 0 < ε / 2 := by linarith
    rcases h.amplitude_upper (ε / 2) hhalf with ⟨Xa, ha⟩
    rcases h.tail_close (ε / 2) hhalf with ⟨Xt, ht⟩
    refine ⟨max Xa Xt, ?_⟩
    intro x hx
    have hxa : Xa ≤ x := le_trans (le_max_left Xa Xt) hx
    have hxt : Xt ≤ x := le_trans (le_max_right Xa Xt) hx
    have hamp := ha x hxa
    have hblock := (h.block_bounded x).1
    have htail := (ht x hxt).1
    linarith

end WA04_MONTGOMERY_LOW_ZERO_ENVELOPE_TAIL
end Spine
end MontgomeryTheoremPackage
