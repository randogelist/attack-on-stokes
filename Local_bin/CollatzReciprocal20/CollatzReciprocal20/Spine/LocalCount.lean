import CollatzReciprocal20.Spine.Record

/-!
# Cost of short first visits to exceptional record values

This module takes a finite covering by record visits and a per-shell
exceptional-site count. The output is a bound for the original starts.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

namespace CollatzRS20

open scoped BigOperators

private theorem record_cover_cost {ι : Type*} (s : Finset ℕ) (u : Finset ι)
    (fiber : ι → Finset ℕ) {w cost : ℕ}
    (hcover : ∀ n ∈ s, ∃ i ∈ u, n ∈ fiber i)
    (hcost : ∀ i ∈ u, (fiber i).card * w ≤ cost) :
    s.card * w ≤ u.card * cost := by
  classical
  have hsub : s ⊆ u.biUnion fiber := by
    intro n hn
    exact Finset.mem_biUnion.mpr (hcover n hn)
  have hsum : (u.biUnion fiber).card ≤ ∑ i ∈ u, (fiber i).card := by
    apply Finset.card_biUnion_le
  calc
    _ ≤ (∑ i ∈ u, (fiber i).card) * w :=
      Nat.mul_le_mul_right w ((Finset.card_le_card hsub).trans hsum)
    _ = ∑ i ∈ u, (fiber i).card * w := by rw [Finset.sum_mul]
    _ ≤ ∑ _i ∈ u, cost := Finset.sum_le_sum hcost
    _ = _ := by simp [nsmul_eq_mul]

/-- Sum over the time and the odd count without requiring a unique witness. -/
theorem record_time_cost {X y T : ℕ} (hy : 0 < y) (hT : T ≤ y)
    (s : Finset ℕ) (hs : ∀ n ∈ s, n ≤ X ∧ ∃ t ≤ T, IsRecord t y n) :
    s.card * y ≤ (T + 1) ^ 3 * X := by
  classical
  by_cases hne : s.Nonempty
  · obtain ⟨a, ha⟩ := hne
    obtain ⟨hax, t₀, _, hr₀⟩ := hs a ha
    have hyX := hr₀.le_start.trans hax
    let keys := (Finset.range (T + 1)).product (Finset.range (T + 1))
    let fiber : ℕ × ℕ → Finset ℕ := fun p =>
      s.filter (fun n => IsRecord p.1 y n ∧ oddCount p.1 n = p.2)
    have hkeys : (T + 1) ^ 3 * X = keys.card * ((T + 1) * X) := by
      dsimp only [keys]
      rw [Finset.card_product, Finset.card_range]
      ring
    rw [hkeys]
    apply record_cover_cost s keys fiber
    · intro n hn
      obtain ⟨_, t, ht, hr⟩ := hs n hn
      have hc := (oddCount_le t n).trans ht
      refine ⟨(t, oddCount t n), ?_, ?_⟩
      · exact Finset.mem_product.mpr
          ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le ht),
           Finset.mem_range.mpr (Nat.lt_succ_of_le hc)⟩
      · exact Finset.mem_filter.mpr ⟨hn, hr, rfl⟩
    · intro p hp
      have hpt : p.1 ≤ T :=
        Nat.le_of_lt_succ (Finset.mem_range.mp (Finset.mem_product.mp hp).1)
      have hmem : ∀ n ∈ fiber p, n ≤ X ∧ IsRecord p.1 y n ∧ oddCount p.1 n = p.2 := by
        intro n hn
        obtain ⟨hn', hr, hc⟩ := Finset.mem_filter.mp hn
        exact ⟨(hs n hn').1, hr, hc⟩
      have hmul := record_card_mul_le hy (hpt.trans hT) (fiber p) hmem
      have htx := Nat.mul_le_mul_right X hpt
      rw [mul_left_comm] at hmul
      rw [add_mul, one_mul]
      omega
  · have he : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
    simp [he]

/-- Cancel the shell weight against the number of exceptional sites. -/
theorem record_shell_cost {k X T W : ℕ} (s u : Finset ℕ)
    (hs : ∀ n ∈ s, n ≤ X ∧ ∃ y ∈ u, 2 ^ k ≤ y ∧ T ≤ y ∧ ∃ t ≤ T, IsRecord t y n)
    (hu : u.card * W ≤ 2 ^ k) :
    s.card * W ≤ (T + 1) ^ 3 * X := by
  classical
  let fiber : ℕ → Finset ℕ := fun y =>
    s.filter (fun n => 2 ^ k ≤ y ∧ T ≤ y ∧ ∃ t ≤ T, IsRecord t y n)
  have hcost : s.card * 2 ^ k ≤ u.card * ((T + 1) ^ 3 * X) := by
    apply record_cover_cost s u fiber
    · intro n hn
      obtain ⟨_, y, hy, hv⟩ := hs n hn
      exact ⟨y, hy, Finset.mem_filter.mpr ⟨hn, hv⟩⟩
    · intro y _
      by_cases hne : (fiber y).Nonempty
      · obtain ⟨a, ha⟩ := hne
        obtain ⟨_, hy, hT, _⟩ := Finset.mem_filter.mp ha
        have hpos : 0 < y := lt_of_lt_of_le (by positivity) hy
        have hmem : ∀ n ∈ fiber y, n ≤ X ∧ ∃ t ≤ T, IsRecord t y n := by
          intro n hn
          obtain ⟨hn', _, _, hr⟩ := Finset.mem_filter.mp hn
          exact ⟨(hs n hn').1, hr⟩
        exact (Nat.mul_le_mul_left _ hy).trans (record_time_cost hpos hT (fiber y) hmem)
      · have he : fiber y = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
        simp [he]
  have hclear : s.card * W * 2 ^ k ≤ (T + 1) ^ 3 * X * 2 ^ k := by
    calc
      _ = (s.card * 2 ^ k) * W := by ring
      _ ≤ (u.card * ((T + 1) ^ 3 * X)) * W := Nat.mul_le_mul_right _ hcost
      _ = (T + 1) ^ 3 * X * (u.card * W) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ hu
  exact Nat.le_of_mul_le_mul_right hclear (by positivity)

private theorem record_budget {j X : ℕ} (hj : 0 < j) :
    (2 ^ j + 1) * ((2 ^ (2 * j) + 1) ^ 3 * X) ≤ 8 * X * 2 ^ (19 * j) := by
  have h1 : 0 < (2 : ℕ) ^ j := by positivity
  have h2 : 0 < (2 : ℕ) ^ (2 * j) := by positivity
  have hk : (2 : ℕ) ^ j + 1 ≤ 2 ^ (2 * j) := by
    calc
      _ ≤ (2 : ℕ) ^ (j + 1) := by rw [pow_succ]; omega
      _ ≤ _ := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
  have ht : (2 : ℕ) ^ (2 * j) + 1 ≤ 2 * 2 ^ (2 * j) := by omega
  have hs : (2 : ℕ) ^ (8 * j) ≤ 2 ^ (19 * j) :=
    Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
  calc
    _ ≤ 2 ^ (2 * j) * ((2 * 2 ^ (2 * j)) ^ 3 * X) :=
      Nat.mul_le_mul hk (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left ht 3))
    _ = 8 * X * 2 ^ (8 * j) := by
      rw [show 8 * j = (2 * j) * 4 by omega, pow_mul (2 : ℕ) (2 * j) 4]
      ring
    _ ≤ _ := Nat.mul_le_mul_left _ hs

/-- Aggregate the record estimates at the scales used for the twentieth power. -/
theorem local_count {j X : ℕ} (s : Finset ℕ) (bad : ℕ → Finset ℕ)
    (hs : ∀ n ∈ s, n ≤ X ∧ ∃ t ≤ 2 ^ (2 * j), ∃ k ≤ 2 ^ j, ∃ y ∈ bad k,
      2 ^ k ≤ y ∧ 2 ^ (2 * j) ≤ y ∧ 1000000 * j ≤ k ∧ IsRecord t y n)
    (hb : ∀ k, 1000000 * j ≤ k → (bad k).card * 2 ^ (50020 * j) ≤ 2 ^ k) :
    s.card * 2 ^ (50001 * j) ≤ 8 * X := by
  classical
  by_cases hj : j = 0
  · have hsub : s ⊆ Finset.Icc 1 X := by
      intro n hn
      obtain ⟨hx, t, _, k, _, y, _, hy, _, _, hr⟩ := hs n hn
      have hypos : 0 < y := lt_of_lt_of_le (by positivity) hy
      exact Finset.mem_Icc.mpr ⟨hypos.trans_le hr.le_start, hx⟩
    have hcard := Finset.card_le_card hsub
    rw [Nat.card_Icc] at hcard
    rw [hj, Nat.mul_zero, pow_zero, mul_one]
    omega
  have hjpos := Nat.pos_of_ne_zero hj
  let fiber : ℕ → Finset ℕ := fun k =>
    s.filter (fun n => 1000000 * j ≤ k ∧ ∃ y ∈ bad k, 2 ^ k ≤ y ∧
      2 ^ (2 * j) ≤ y ∧ ∃ t ≤ 2 ^ (2 * j), IsRecord t y n)
  have hcost : s.card * 2 ^ (50020 * j) ≤
      (Finset.range (2 ^ j + 1)).card * ((2 ^ (2 * j) + 1) ^ 3 * X) := by
    apply record_cover_cost s (Finset.range (2 ^ j + 1)) fiber
    · intro n hn
      obtain ⟨_, t, ht, k, hk, y, hy, hyk, hyt, hkj, hr⟩ := hs n hn
      exact ⟨k, Finset.mem_range.mpr (Nat.lt_succ_of_le hk),
        Finset.mem_filter.mpr ⟨hn, hkj, y, hy, hyk, hyt, t, ht, hr⟩⟩
    · intro k _
      by_cases hkj : 1000000 * j ≤ k
      · refine record_shell_cost (fiber k) (bad k) ?_ (hb k hkj)
        intro n hn
        obtain ⟨hn', _, hv⟩ := Finset.mem_filter.mp hn
        exact ⟨(hs n hn').1, hv⟩
      · have he : fiber k = ∅ := by
          apply Finset.not_nonempty_iff_eq_empty.mp
          rintro ⟨n, hn⟩
          exact hkj (Finset.mem_filter.mp hn).2.1
        simp [he]
  rw [Finset.card_range] at hcost
  have hclear : s.card * 2 ^ (50001 * j) * 2 ^ (19 * j) ≤ 8 * X * 2 ^ (19 * j) := by
    rw [mul_assoc, ← pow_add, show 50001 * j + 19 * j = 50020 * j by omega]
    exact hcost.trans (record_budget hjpos)
  exact Nat.le_of_mul_le_mul_right hclear (by positivity)

end CollatzRS20
