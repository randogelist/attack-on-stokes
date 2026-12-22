import PrimeHarness.Spine.Characterization
import PrimeHarness.Spine.Enclosure
import PrimeHarness.Spine.MassCodes

/-!
The general bridge converts code separation and persistent collisions
into a characterization for any proposition. Two polynomial families
supply these proofs for an arbitrary real input.
-/
set_option autoImplicit false
namespace PrimeHarness

theorem Rounding.characterizes {ι : ℕ → Type*} {v : (d : ℕ) → ι d → ℝ}
    [∀ d, Fintype (ι d)] [∀ d, DecidableEq (ι d)]
    (R : Rounding v) {G : Prop}
    (good : G → ∀ d : ℕ, Separated (v d))
    (bad : ¬ G → ∃ D : ℕ, ∀ d : ℕ, D ≤ d →
      ∃ a b : ι d, a ≠ b ∧ ∃ k : ℤ, v d a - v d b = (k : ℝ)) :
    Characterizes R.harness G where
  levels := good
  obstruction := by
    intro hn
    obtain ⟨D, hD⟩ := bad hn
    refine ⟨D, ?_⟩
    intro d hd hsep
    obtain ⟨a, b, hab, k, hk⟩ := hD d hd
    change Separated (v d) at hsep
    exact hsep a b hab k hk

theorem mass_characterizes {x : ℝ} (R : Rounding (massValue x)) :
    Characterizes R.harness (Transcendental ℤ x) :=
  R.characterizes (G := Transcendental ℤ x) (mass_exact x) (mass_obstruction x)

theorem box_characterizes {x : ℝ} (R : Rounding (polyValue x)) :
    Characterizes R.harness (Transcendental ℤ x) :=
  R.characterizes (G := Transcendental ℤ x) (poly_exact x) (poly_obstruction x)

end PrimeHarness
