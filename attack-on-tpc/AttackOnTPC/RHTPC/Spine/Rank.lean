import AttackOnTPC.RHTPC.Spine.Definitions

open Filter
set_option autoImplicit false

namespace AttackOnTPC.RHTPC

theorem B_nonneg (X : ℕ) : 0 ≤ B X := by
  unfold B
  exact Finset.sum_nonneg fun _ _ => sq_nonneg _

-- Each new prime increases the rank permanently.
private theorem rank_threshold (k : ℕ) :
    ∃ M : ℕ, ∀ m : ℕ, M ≤ m → k ≤ primeCount m := by
  induction k with
  | zero => exact ⟨0, fun _ _ => Nat.zero_le _⟩
  | succ k ih =>
    obtain ⟨M, hM⟩ := ih
    obtain ⟨p, hp, hpPrime⟩ := Nat.exists_infinite_primes (M + 1)
    refine ⟨p, ?_⟩
    intro m hm
    have hlt : primeCount M < primeCount m := by
      unfold primeCount
      apply Finset.card_lt_card
      constructor
      · intro q hq
        obtain ⟨hqI, hqPrime⟩ := Finset.mem_filter.mp hq
        obtain ⟨hlo, hhi⟩ := Finset.mem_Icc.mp hqI
        exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hlo, by omega⟩, hqPrime⟩
      · intro hback
        have hpin : p ∈ (Finset.Icc 2 m).filter Nat.Prime :=
          Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpPrime.two_le, hm⟩, hpPrime⟩
        have hpM := (Finset.mem_Icc.mp (Finset.mem_filter.mp (hback hpin)).1).2
        omega
    exact Nat.succ_le_of_lt (lt_of_le_of_lt (hM M le_rfl) hlt)

theorem B_bounded_of_rank (h : ∀ᶠ k : ℕ in atTop, 0 ≤ D k) :
    ∃ K : ℝ, ∀ X : ℕ, B X ≤ K := by
  obtain ⟨k, hk⟩ := eventually_atTop.1 h
  obtain ⟨M, hM⟩ := rank_threshold k
  have hsub {a b : ℕ} (hab : a ≤ b) : Finset.Icc 2 a ⊆ Finset.Icc 2 b := by
    intro m hm
    obtain ⟨hlo, hhi⟩ := Finset.mem_Icc.mp hm
    exact Finset.mem_Icc.mpr ⟨hlo, hhi.trans hab⟩
  refine ⟨B M, ?_⟩
  intro X
  unfold B
  rcases le_total X M with hXM | hMX
  · refine Finset.sum_le_sum_of_subset_of_nonneg (hsub hXM) ?_
    intro m _ _
    exact sq_nonneg _
  · apply le_of_eq
    symm
    refine Finset.sum_subset (hsub hMX) ?_
    intro m hm hnot
    have hMm : M ≤ m := by
      by_contra! hlt
      exact hnot (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hm).1, hlt.le⟩)
    have hD : 0 ≤ D (primeCount m) := hk _ (hM m hMm)
    simp [max_eq_left (neg_nonpos.mpr hD)]

end AttackOnTPC.RHTPC
