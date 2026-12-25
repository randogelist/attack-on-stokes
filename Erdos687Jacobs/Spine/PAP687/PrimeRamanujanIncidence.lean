import Mathlib

/-!
PAP-687 prelean: prime Ramanujan packet as the centered
one-residue incidence column (D180, R1).
-/

noncomputable section

namespace Erdos687Jacobs.Spine.PAP687

/-- Prime Ramanujan sum in its elementary two-value form. -/
def primeRamanujanPacket (p : ℕ) (t : ℤ) : ℝ :=
  if (p : ℤ) ∣ t then (p : ℝ) - 1 else -1

/-- Centered residue indicator at the prime modulus p. -/
def centeredPrimeResidue
    (p : ℕ) (n b : ℤ) : ℝ :=
  (if (p : ℤ) ∣ n - b then 1 else 0) - (p : ℝ)⁻¹

/-- Exact D180 identity: centered residue indicator is c_p/p. -/
theorem centeredPrimeResidue_eq_ramanujan
    (p : ℕ) (hp : 0 < p) (n b : ℤ) :
    centeredPrimeResidue p n b =
      (p : ℝ)⁻¹ * primeRamanujanPacket p (n - b) := by
  unfold centeredPrimeResidue primeRamanujanPacket
  by_cases h : (p : ℤ) ∣ n - b
  · simp [h]
    have hpR : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp
    field_simp
    ring
  · simp [h]
    have hpR : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp
    field_simp

end Erdos687Jacobs.Spine.PAP687
