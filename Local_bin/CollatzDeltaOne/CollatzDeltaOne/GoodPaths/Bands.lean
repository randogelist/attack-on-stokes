import CollatzDeltaOne.GoodPaths.Core

/-!
Group the inverse weights by their exact number of odd moves. For
R < j ≤ 33R the time bands lie in (R,264R]. At each fixed time the
groups are disjoint, so their combined weight is at most W.
-/
namespace CollatzDeltaOne.GoodPaths.Schedule
open Finset Filter
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000

def part (t j y : ℕ) : ℝ :=
  ∑ x ∈ (fiber t y).filter (fun x => Inverse.odds t x = j), Inverse.factor t x

def band (j y : ℕ) : ℝ :=
  ∑ t ∈ Icc j (8*j), part t j y

theorem part_nonneg (t j y : ℕ) : 0 ≤ part t j y :=
  sum_nonneg fun x _ => Inverse.factor_nonneg t x

theorem sum_part_le (J : Finset ℕ) (t y : ℕ) :
    (∑ j ∈ J, part t j y) ≤ W t y := by
  let F (j : ℕ) := (fiber t y).filter (fun x => Inverse.odds t x = j)
  have hd : Set.PairwiseDisjoint (↑J : Set ℕ) F := by
    intro i _ j _ hij
    apply Finset.disjoint_left.mpr
    intro x hi hj
    exact hij ((mem_filter.mp hi).2.symm.trans (mem_filter.mp hj).2)
  have hs : J.biUnion F ⊆ fiber t y := by
    intro x hx
    obtain ⟨j, _, hj⟩ := mem_biUnion.mp hx
    exact (mem_filter.mp hj).1
  change (∑ j ∈ J, ∑ x ∈ F j, Inverse.factor t x) ≤ W t y
  rw [← sum_biUnion hd]
  simp only [W, op, mul_one]
  exact sum_le_sum_of_subset_of_nonneg hs (fun x _ _ => Inverse.factor_nonneg t x)

theorem bands_le (R y : ℕ) :
    (∑ j ∈ Ioc R (33*R), band j y) ≤ ∑ t ∈ Ioc R (264*R), W t y := by
  calc
    _ ≤ ∑ j ∈ Ioc R (33*R), ∑ t ∈ Ioc R (264*R), part t j y := by
      refine sum_le_sum ?_
      intro j hj
      rw [mem_Ioc] at hj
      have hs : Icc j (8*j) ⊆ Ioc R (264*R) := by
        intro t ht
        rw [mem_Icc] at ht
        rw [mem_Ioc]
        omega
      unfold band
      exact sum_le_sum_of_subset_of_nonneg hs (fun t _ _ => part_nonneg t j y)
    _ ≤ _ := by
      rw [sum_comm]
      exact sum_le_sum fun t _ => sum_part_le _ t y

theorem exists_of_band_interval (R y : ℕ) (hR : 0 < R)
    (h : ∀ j ∈ Ioc R (33*R), (7:ℝ)/125 ≤ band j y) :
    ∃ t ∈ Ioc R (264*R), (1:ℝ)/150 ≤ W t y := by
  by_contra hn
  push Not at hn
  have hsum : (∑ _j ∈ Ioc R (33*R), (7:ℝ)/125) ≤
      ∑ _t ∈ Ioc R (264*R), (1:ℝ)/150 := by
    calc
      _ ≤ ∑ j ∈ Ioc R (33*R), band j y := sum_le_sum h
      _ ≤ ∑ t ∈ Ioc R (264*R), W t y := bands_le R y
      _ ≤ _ := sum_le_sum fun t ht => (hn t ht).le
  rw [sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul, Nat.card_Ioc, Nat.card_Ioc,
    show 33*R - R = 32*R by omega, show 264*R - R = 263*R by omega] at hsum
  push_cast at hsum
  have hp : (0:ℝ) < R := by exact_mod_cast hR
  linarith only [hsum, hp]

theorem frequent_of_band (y : ℕ)
    (h : ∀ᶠ j : ℕ in atTop, (7:ℝ)/125 ≤ band j y) :
    ∃ᶠ t : ℕ in atTop, (1:ℝ)/150 ≤ W t y := by
  obtain ⟨M, hM⟩ := eventually_atTop.1 h
  refine frequently_atTop.2 ?_
  intro N
  let R := N + M + 1
  have hR : 0 < R := by unfold R; omega
  have hB (j : ℕ) (hj : j ∈ Ioc R (33*R)) : (7:ℝ)/125 ≤ band j y := by
    apply hM j
    rw [mem_Ioc] at hj
    unfold R at hj
    omega
  obtain ⟨t, ht, hw⟩ := exists_of_band_interval R y hR hB
  rw [mem_Ioc] at ht
  unfold R at ht
  exact ⟨t, by omega, hw⟩

end
end CollatzDeltaOne.GoodPaths.Schedule
