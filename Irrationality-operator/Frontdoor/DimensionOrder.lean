import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

/-!
# Extending interior dimension identities to the endpoints

This elementary order lemma isolates the endpoint argument used by FRONTDOOR.
It concerns a real-valued function only; the conversion from finite ENNReal
Hausdorff dimensions belongs to the geometry adapter.

Static source candidate. No local or native Lean execution has been performed
for this file.
-/

namespace NumberTheory.Frontdoor

/-- A monotone function from `[0, 1]` into `[0, 1]` which equals the identity
on `(0, 1)` also equals the identity at both endpoints. -/
theorem dimension_eq_of_interior
    (d : ℝ → ℝ)
    (hmono : ∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ 1 → d s ≤ d t)
    (hbound : ∀ s : ℝ, 0 ≤ s → s ≤ 1 → 0 ≤ d s ∧ d s ≤ 1)
    (hinterior : ∀ s : ℝ, 0 < s → s < 1 → d s = s) :
    ∀ s : ℝ, 0 ≤ s → s ≤ 1 → d s = s := by
  have hd0 : 0 ≤ d 0 ∧ d 0 ≤ 1 :=
    hbound 0 (le_refl 0) (by linarith)
  have hzero : d 0 = 0 := by
    apply le_antisymm ?_ hd0.1
    by_contra hnot
    have hpos : 0 < d 0 := lt_of_not_ge hnot
    have ht0 : 0 < d 0 / 2 := by linarith
    have ht1 : d 0 / 2 < 1 := by linarith [hd0.2]
    have hdt : d (d 0 / 2) = d 0 / 2 :=
      hinterior (d 0 / 2) ht0 ht1
    have hle : d 0 ≤ d (d 0 / 2) :=
      hmono 0 (d 0 / 2) (le_refl 0) (le_of_lt ht0) (le_of_lt ht1)
    linarith
  have hd1 : 0 ≤ d 1 ∧ d 1 ≤ 1 :=
    hbound 1 (by linarith) (le_refl 1)
  have hone : d 1 = 1 := by
    apply le_antisymm hd1.2
    by_contra hnot
    have hlt : d 1 < 1 := lt_of_not_ge hnot
    have ht0 : 0 < (d 1 + 1) / 2 := by linarith [hd1.1]
    have ht1 : (d 1 + 1) / 2 < 1 := by linarith
    have hdt : d ((d 1 + 1) / 2) = (d 1 + 1) / 2 :=
      hinterior ((d 1 + 1) / 2) ht0 ht1
    have hle : d ((d 1 + 1) / 2) ≤ d 1 :=
      hmono ((d 1 + 1) / 2) 1 (le_of_lt ht0) (le_of_lt ht1) (le_refl 1)
    linarith
  intro s hs0 hs1
  by_cases hzero_s : s = 0
  · simpa only [hzero_s] using hzero
  by_cases hone_s : s = 1
  · simpa only [hone_s] using hone
  have hspos : 0 < s := by
    rcases lt_or_eq_of_le hs0 with h | h
    · exact h
    · exact (hzero_s h.symm).elim
  have hslt : s < 1 := by
    rcases lt_or_eq_of_le hs1 with h | h
    · exact h
    · exact (hone_s h).elim
  exact hinterior s hspos hslt

end NumberTheory.Frontdoor
