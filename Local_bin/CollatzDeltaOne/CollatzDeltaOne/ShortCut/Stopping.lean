import CollatzDeltaOne.Spine.Cut

/-!
A finite double count converts persistent lower bounds by odd rank
to arbitrarily late lower bounds by shortcut time. Contributions
from any prescribed finite prefix of times are charged only once.
-/

namespace CollatzDeltaOne.ShortCut

open Filter Finset
set_option autoImplicit false
set_option maxHeartbeats 800000

/-- Each rank eventually supplies at least 1/25 through time 8*j.
At any one time the scores for different ranks share the same budget. -/
theorem stopping (y : ℕ) (f : ℕ → ℕ → ℝ)
    (hf : ∀ j t, 0 ≤ f j t)
    (hcol : ∀ K t : ℕ, (∑ j ∈ range (K+1), f j t) ≤ Inverse.atNode t y)
    (hrow : ∀ᶠ j : ℕ in atTop,
      (1 : ℝ) / 25 ≤ ∑ t ∈ range (8*j+1), f j t) :
    ∃ᶠ t : ℕ in atTop, (1 : ℝ) / 1000 ≤ Inverse.atNode t y := by
  obtain ⟨J, hJ⟩ := eventually_atTop.1 hrow
  refine frequently_atTop.2 ?_
  intro N
  by_contra hnone
  have hsmall (t : ℕ) (ht : N ≤ t) : Inverse.atNode t y ≤ (1 : ℝ) / 1000 := by
    have hlt : ¬ (1 : ℝ) / 1000 ≤ Inverse.atNode t y := fun h => hnone ⟨t, ht, h⟩
    exact (lt_of_not_ge hlt).le
  let B : ℝ := ∑ t ∈ range N, Inverse.atNode t y
  obtain ⟨M, hM⟩ := exists_nat_gt (1000 * B)
  let K := max J (M+1)
  have hjk : J ≤ K := le_max_left _ _
  have hmk : M + 1 ≤ K := le_max_right _ _
  have hk : (1 : ℝ) ≤ K := by
    exact_mod_cast (show 1 ≤ K by omega)
  have hb : 1000 * B < (K : ℝ) :=
    hM.trans_le (Nat.cast_le.mpr (by omega : M ≤ K))
  let T := N + (16*K+1)
  let F : ℕ → ℝ := fun j => ∑ t ∈ range T, f j t
  have hF (j : ℕ) : 0 ≤ F j :=
    sum_nonneg (fun t _ => hf j t)
  have hblock (i : ℕ) (hi : i ∈ range K) : (1 : ℝ) / 25 ≤ F (J+i) := by
    have hik := mem_range.mp hi
    have ht : 8*(J+i)+1 ≤ T := by unfold T; omega
    refine (hJ (J+i) (by omega)).trans ?_
    exact sum_le_sum_of_subset_of_nonneg (range_mono ht)
      (fun t _ _ => hf (J+i) t)
  have hlower : (K : ℝ) * (1/25) ≤ ∑ t ∈ range T, Inverse.atNode t y := by
    calc
      (K : ℝ) * (1/25) = ∑ _i ∈ range K, (1 : ℝ) / 25 := by
        rw [sum_const, card_range, nsmul_eq_mul]
      _ ≤ ∑ i ∈ range K, F (J+i) := sum_le_sum hblock
      _ ≤ ∑ j ∈ range (J+K), F j := by
        rw [sum_range_add]
        exact le_add_of_nonneg_left (sum_nonneg (fun j _ => hF j))
      _ ≤ ∑ j ∈ range (J+K+1), F j :=
        sum_le_sum_of_subset_of_nonneg (range_mono (Nat.le_succ (J+K)))
          (fun j _ _ => hF j)
      _ ≤ ∑ t ∈ range T, Inverse.atNode t y := by
        unfold F
        rw [sum_comm]
        exact sum_le_sum (fun t _ => hcol (J+K) t)
  have hupper : (∑ t ∈ range T, Inverse.atNode t y) ≤
      B + (16 * (K : ℝ) + 1) * (1/1000) := by
    unfold T
    rw [sum_range_add]
    refine add_le_add le_rfl ?_
    calc
      (∑ i ∈ range (16*K+1), Inverse.atNode (N+i) y)
          ≤ ∑ _i ∈ range (16*K+1), (1 : ℝ) / 1000 :=
        sum_le_sum (fun i _ => hsmall (N+i) (by omega))
      _ = (16 * (K : ℝ) + 1) * (1/1000) := by
        rw [sum_const, card_range, nsmul_eq_mul]
        norm_num
  linarith only [hlower.trans hupper, hk, hb]

end CollatzDeltaOne.ShortCut
