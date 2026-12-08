import FRONTDOOR_SPECIALISATION_2.KINGS_THEOREM.NATIVE_PACKAGE.Core_uncompiled
import Frontdoor.NativeArithmetic

/-! Prepared conditional construction; no native verification is claimed. -/
noncomputable section

namespace NumberTheory.FrontdoorSpecialisation2.Kings

open NumberTheory.FrontdoorSpecialisation2
open scoped BigOperators

/-- Admissibility is monotone into the full family. -/
def FullCodeAdmission : Prop :=
  ∀ (b : ℕ) (σ : ℝ), 2 ≤ b → 0 ≤ σ → σ ≤ 1 →
    ∀ c : ℕ → ℕ, NumberTheory.Frontdoor.Admissible b σ c →
      NumberTheory.Frontdoor.Admissible b 1 c

theorem kx01_admission_from_frontdoor : FullCodeAdmission := by
  intro b σ hb hs ht c hc j
  exact ⟨(hc j).1, (hc j).2.trans
    ((NumberTheory.Frontdoor.arithmeticCertificate_of_variable_tail b hb).alphabet_mono
      σ 1 hs ht le_rfl j)⟩

end NumberTheory.FrontdoorSpecialisation2.Kings
