-- Modified for the BitwiseVisits source package. The module path and internal
-- imports use R7Descent in place of Level.Descent. Declarations are unchanged.
module

public import R7Descent.Base.SeedLift
public import Level.Five.EarlyEstimate

/-!
# A seed first reaching the threshold at a prescribed target

The arithmetic selection starts above the threshold at a unit modulo
three. Its mass comparison through level 96 is uniform in that unit.
The one remaining accelerated move descends to the prescribed target.
-/

@[expose] public section
namespace CollatzLocal.Gate
open CollatzLocal.Five

theorem seed {b B : ℕ} (hb : Odd b) (hu : ¬ 3 ∣ b) (hbB : b ≤ B) :
    ∃ t k : ℕ, Odd t ∧ 1024 ≤ t ∧ 4 * B ≤ t ∧ t ≤ 2 ^ (3757815652 : ℕ) * B ∧
      3740000000 ≤ Real.logb 2 ((t : ℝ) / B) ∧
      0.14 ≤ massAt t 96 ∧ massAt t 95 ≤ 2 * massAt t 96 ∧
      collatzAccel^[5791674] t = b ∧ (∀ i < 5791674, B < collatzAccel^[i] t) ∧
      collatz^[k] t = b ∧ (k : ℝ) ≤ Real.logb 2 ((t : ℝ) / b) + 3 * (5791674 : ℝ) := by
  obtain ⟨u, e, ho, hz, hl, hh, hbu⟩ := lift_unit hb hu hbB 5791673
  obtain ⟨t, h, ht, hm, _⟩ := chosen_start (q := 99652) rfl ho.pos hz
  obtain ⟨hmass, hratio⟩ := entry_handoff (massAt_nonneg t 0) hm (early_comparison ht.pos)
  obtain ⟨hmin, hfour, hmax, htall, hacc, hguard, k, hord, hcost⟩ :=
    assemble hb hbB ho ht (by decide) (by decide) hl hh hbu h
  rw [show (3752023969 + (5791673 + 10) : ℕ) = 3757815652 by decide] at hmax
  refine ⟨t, k, ht, hmin, hfour, hmax, le_trans ?_ htall, hmass, hratio,
    hacc, hguard, hord, ?_⟩
  · norm_num
  · simpa only [show (5791673 + 1 : ℕ) = 5791674 by decide, Nat.cast_ofNat] using hcost

end CollatzLocal.Gate
end
