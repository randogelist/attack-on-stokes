import CollatzDeltaOne.Positive.Prefix.Spine.Uniform

/-!
For a fixed K it suffices to find one finite time for each power of two.
A successful test needs only ordinary orbit values at times up to T.
The extension to all cutoffs costs a factor of two in the denominator.
-/
namespace CollatzDeltaOne.Positive.Prefix
set_option autoImplicit false

def checkAt (K j T : ℕ) : Bool :=
  decide (2^j ≤ K * (witnessed (2^j) T).card)

theorem checkAt_iff (K j T : ℕ) :
    checkAt K j T = true ↔ 2^j ≤ K * (witnessed (2^j) T).card := by
  unfold checkAt
  exact ⟨fun h => of_decide_eq_true h, fun h => decide_eq_true h⟩

def Dyadic (K : ℕ) : Prop := ∀ j : ℕ, ∃ T : ℕ, checkAt K j T = true

theorem dyadic_of_common {K : ℕ} (h : CommonTime K) : Dyadic K := by
  intro j
  obtain ⟨T,ht⟩ := h (2^j)
  exact ⟨T, (checkAt_iff K j T).mpr (ht _ le_rfl)⟩

private theorem cover (X : ℕ) (hx : 0 < X) :
    ∃ j : ℕ, 2^j ≤ X ∧ X < 2 * 2^j := by
  refine ⟨Nat.log 2 X, Nat.pow_log_le_self 2 hx.ne', ?_⟩
  rw [← pow_succ']
  exact Nat.lt_pow_succ_log_self (by decide : 1 < 2) X

theorem counts_of_dyadic {K : ℕ} (h : Dyadic K) : Counts (2*K) := by
  intro X
  by_cases hx : 0 < X
  · obtain ⟨j,hj,hX⟩ := cover X hx
    obtain ⟨T,ht⟩ := h j
    have hs : witnessed (2^j) T ⊆ Inverse.hits X := by
      intro n hn
      have hh := (mem_hits (2^j) n).mp (witnessed_subset (2^j) T hn)
      exact (mem_hits X n).mpr ⟨hh.1.trans hj,hh.2⟩
    have hb := ((checkAt_iff K j T).mp ht).trans
      (Nat.mul_le_mul_left K (Finset.card_le_card hs))
    rw [hits_count] at hb
    change X ≤ 2 * K * DensityCounts.count hit (X+1)
    rw [Nat.mul_assoc]
    exact hX.le.trans (Nat.mul_le_mul_left 2 hb)
  · exact (le_of_not_gt hx).trans (Nat.zero_le _)

theorem positive_iff_dyadic :
    CollatzDensity.COLLATZ_POSITIVE_NATURAL_DENSITY ↔
      ∃ K : ℕ, 0 < K ∧ ∀ j : ℕ, ∃ T : ℕ, checkAt K j T = true := by
  rw [positive_iff_common]
  constructor
  · rintro ⟨K,hK,h⟩
    exact ⟨K,hK,dyadic_of_common h⟩
  · rintro ⟨K,hK,h⟩
    exact ⟨2*K,Nat.mul_pos (by decide) hK,(counts_iff_common (2*K)).mp (counts_of_dyadic h)⟩

#print axioms CollatzDeltaOne.Positive.Prefix.positive_iff_dyadic

end CollatzDeltaOne.Positive.Prefix
