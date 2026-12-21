import QQRH_PartB.Spine.Accuracy

namespace QQRHPrimeRootArithmetic.PartB
noncomputable section

open Enclosure

/-- All input-dependent conditions for the two families of approximants.
    Soundness applies to every successful precision, not just late trials. -/
structure TermEnclosures : Prop where
  main : ∀ t y : ℚ, 0 < t →
    Tracks (mainTerm t y) (Real.exp ((y : ℝ) / 2 + (t : ℝ) / 4))
  prime : ∀ t y : ℚ, 0 < t → ∀ p : ℕ, 2 ≤ p →
    Tracks (primeTerm t y p)
      (Real.log p * Real.exp (-((Real.log p - (y : ℝ)) ^ 2) / (4 * (t : ℝ))) /
        Real.sqrt (4 * Real.pi * (t : ℝ) * p))

theorem termRounding_of_enclosures (h : TermEnclosures) : TermRounding := by
  intro m _hm k _hk b
  have ht : 0 < timeParam k := by unfold timeParam; positivity
  refine ⟨(h.main _ (centerParam m k b) ht).accurate (scale_pos m), ?_⟩
  intro p hp
  have hprime : Nat.Prime p := (Finset.mem_filter.mp hp).2
  exact (h.prime _ (centerParam m k b) ht p hprime.two_le).accurate (scale_pos m)

end
end QQRHPrimeRootArithmetic.PartB
