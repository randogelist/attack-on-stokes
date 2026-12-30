import FrontierArchive.Crown.Green

/-!
# Finite routing into an actual shortcut fibre

The landing relation in this file is the actual arithmetic equality
`iter (d n) n = m`. The prescribed depths may vary with the source. No
injectivity of the landing map, acyclicity, or uniform global hitting-time
bound is assumed.

The result keeps the discount and the square-root source weight. It is not an
undiscounted ordinary-density estimate.
-/

open scoped BigOperators

namespace CollatzHalfHeight

/-- A list may repeat entries; these repetitions only increase a nonnegative
weighted sum relative to a finite set contained in that list. -/
private theorem finset_sum_le_list_sum
    (f : ℕ → ℝ) (hf : ∀ n, 0 ≤ f n)
    (l : List ℕ) (s : Finset ℕ)
    (hContains : ∀ n ∈ s, n ∈ l) :
    (∑ n ∈ s, f n) ≤ (l.map f).sum := by
  classical
  induction l generalizing s with
  | nil =>
      have hs : s = ∅ := by
        apply Finset.ext
        intro n
        constructor
        · intro hn
          simpa using hContains n hn
        · intro hn
          simp at hn
      simp [hs]
  | cons a l ih =>
      by_cases ha : a ∈ s
      · have hErase : ∀ n ∈ s.erase a, n ∈ l := by
          intro n hn
          obtain ⟨hna, hns⟩ := Finset.mem_erase.mp hn
          simpa [hna] using hContains n hns
        have hSum := ih (s.erase a) hErase
        have hDecompose :
            (∑ n ∈ s, f n) = f a + ∑ n ∈ s.erase a, f n := by
          calc
            (∑ n ∈ s, f n) =
                ∑ n ∈ insert a (s.erase a), f n := by
                  rw [Finset.insert_erase ha]
            _ = f a + ∑ n ∈ s.erase a, f n := by
                  rw [Finset.sum_insert (by simp)]
        rw [hDecompose]
        simpa only [List.map_cons, List.sum_cons] using
          add_le_add (le_refl (f a)) hSum
      · have hTail : ∀ n ∈ s, n ∈ l := by
          intro n hn
          rcases List.mem_cons.mp (hContains n hn) with hna | hnl
          · subst n
            exact (ha hn).elim
          · exact hnl
        have hSum := ih s hTail
        simpa only [List.map_cons, List.sum_cons] using
          hSum.trans (le_add_of_nonneg_left (hf a))

/-- A finite collection of sources at prescribed depths below `N` is bounded
by the actual arithmetic Green sum. -/
theorem ROUTED_FIBRE_LE_GREEN
    (s : Finset ℕ) (d : ℕ → ℕ) (N m : ℕ)
    (hm : 0 < m)
    (hPositive : ∀ n ∈ s, 0 < n)
    (hDepth : ∀ n ∈ s, d n < N)
    (hRoute : ∀ n ∈ s, iter (d n) n = m) :
    (∑ n ∈ s, (1 / 2 : ℝ) ^ d n * Real.sqrt (n : ℝ)) ≤
      green N m := by
  classical
  have hSingle : ∀ n ∈ s,
      (1 / 2 : ℝ) ^ d n * Real.sqrt (n : ℝ) ≤
        ∑ t ∈ Finset.range N,
          if d n = t then (1 / 2 : ℝ) ^ t * Real.sqrt (n : ℝ) else 0 := by
    intro n hn
    have hNonnegative : ∀ t ∈ Finset.range N,
        (0 : ℝ) ≤
          if d n = t then (1 / 2 : ℝ) ^ t * Real.sqrt (n : ℝ) else 0 := by
      intro t ht
      split_ifs <;> positivity
    have h := Finset.single_le_sum hNonnegative
      (Finset.mem_range.mpr (hDepth n hn))
    simpa using h
  have hLayer : ∀ t,
      (∑ n ∈ s,
        if d n = t then (1 / 2 : ℝ) ^ t * Real.sqrt (n : ℝ) else 0) ≤
      (1 / 2 : ℝ) ^ t * treeMass t m := by
    intro t
    have hTree :
        (∑ n ∈ s.filter (fun n => d n = t), Real.sqrt (n : ℝ)) ≤
          treeMass t m := by
      unfold treeMass
      apply finset_sum_le_list_sum
        (fun n => Real.sqrt (n : ℝ)) (fun n => Real.sqrt_nonneg (n : ℝ))
      intro n hn
      obtain ⟨hns, hnt⟩ := Finset.mem_filter.mp hn
      apply (preimageTree_iff t (hPositive n hns) hm).mpr
      simpa only [hnt] using hRoute n hns
    calc
      (∑ n ∈ s,
        if d n = t then (1 / 2 : ℝ) ^ t * Real.sqrt (n : ℝ) else 0) =
          (1 / 2 : ℝ) ^ t *
            ∑ n ∈ s.filter (fun n => d n = t), Real.sqrt (n : ℝ) := by
              simp only [Finset.sum_filter, Finset.mul_sum, mul_ite, mul_zero]
      _ ≤ (1 / 2 : ℝ) ^ t * treeMass t m :=
        mul_le_mul_of_nonneg_left hTree (by positivity)
  calc
    (∑ n ∈ s, (1 / 2 : ℝ) ^ d n * Real.sqrt (n : ℝ)) ≤
        ∑ n ∈ s, ∑ t ∈ Finset.range N,
          if d n = t then (1 / 2 : ℝ) ^ t * Real.sqrt (n : ℝ) else 0 :=
            Finset.sum_le_sum hSingle
    _ = ∑ t ∈ Finset.range N, ∑ n ∈ s,
          if d n = t then (1 / 2 : ℝ) ^ t * Real.sqrt (n : ℝ) else 0 :=
            Finset.sum_comm
    _ ≤ ∑ t ∈ Finset.range N, (1 / 2 : ℝ) ^ t * treeMass t m :=
          Finset.sum_le_sum (fun t ht => hLayer t)
    _ = green N m := rfl

/-- The routed finite-fibre bound with an explicit finite depth cap. -/
theorem ROUTED_FIBRE_BOUND_WITH_CAP
    (s : Finset ℕ) (d : ℕ → ℕ) (N m : ℕ)
    (hm : 0 < m)
    (hPositive : ∀ n ∈ s, 0 < n)
    (hDepth : ∀ n ∈ s, d n < N)
    (hRoute : ∀ n ∈ s, iter (d n) n = m) :
    (∑ n ∈ s, (1 / 2 : ℝ) ^ d n * Real.sqrt (n : ℝ)) ≤
      84 * Real.sqrt (m : ℝ) := by
  exact (ROUTED_FIBRE_LE_GREEN s d N m hm hPositive hDepth hRoute).trans
    (green_le_eightyFour_sqrt N m)

/-- Every finite source set has a depth cap. Consequently the routed bound
does not require any external uniform bound on its prescribed hitting times. -/
theorem ROUTED_FIBRE_BOUND
    (s : Finset ℕ) (d : ℕ → ℕ) (m : ℕ)
    (hm : 0 < m)
    (hPositive : ∀ n ∈ s, 0 < n)
    (hRoute : ∀ n ∈ s, iter (d n) n = m) :
    (∑ n ∈ s, (1 / 2 : ℝ) ^ d n * Real.sqrt (n : ℝ)) ≤
      84 * Real.sqrt (m : ℝ) := by
  have hDepth : ∀ n ∈ s, d n < (∑ x ∈ s, d x) + 1 := by
    intro n hn
    exact Nat.lt_succ_of_le
      (Finset.single_le_sum (fun x hx => Nat.zero_le (d x)) hn)
  exact ROUTED_FIBRE_BOUND_WITH_CAP s d ((∑ x ∈ s, d x) + 1) m
    hm hPositive hDepth hRoute

/-- Normalize each term by the positive landing height. The actual shortcut
depth and the discount are retained. -/
theorem ROUTED_FIBRE_NORMALIZED_BOUND
    (s : Finset ℕ) (d : ℕ → ℕ) (m : ℕ)
    (hm : 0 < m)
    (hPositive : ∀ n ∈ s, 0 < n)
    (hRoute : ∀ n ∈ s, iter (d n) n = m) :
    (∑ n ∈ s,
      (1 / 2 : ℝ) ^ d n * Real.sqrt (n : ℝ) / Real.sqrt (m : ℝ)) ≤ 84 := by
  have hSqrt : 0 < Real.sqrt (m : ℝ) :=
    Real.sqrt_pos.mpr (by exact_mod_cast hm)
  rw [← Finset.sum_div]
  exact (div_le_iff₀ hSqrt).mpr (ROUTED_FIBRE_BOUND s d m hm hPositive hRoute)

/-- Sum the normalized discounted fibre estimate over a finite set of actual
forward landing points. Different sources may have the same landing point. -/
theorem ROUTED_TARGET_SET_BOUND
    (s A : Finset ℕ) (d pi : ℕ → ℕ)
    (hPositive : ∀ n ∈ s, 0 < n)
    (hTargets : ∀ m ∈ A, 0 < m)
    (hLanding : ∀ n ∈ s, pi n ∈ A)
    (hRoute : ∀ n ∈ s, iter (d n) n = pi n) :
    (∑ n ∈ s,
      (1 / 2 : ℝ) ^ d n * Real.sqrt (n : ℝ) / Real.sqrt (pi n : ℝ)) ≤
      84 * (A.card : ℝ) := by
  classical
  have hSingle : ∀ n ∈ s,
      (1 / 2 : ℝ) ^ d n * Real.sqrt (n : ℝ) / Real.sqrt (pi n : ℝ) ≤
        ∑ m ∈ A,
          if pi n = m then
            (1 / 2 : ℝ) ^ d n * Real.sqrt (n : ℝ) / Real.sqrt (m : ℝ)
          else 0 := by
    intro n hn
    have hNonnegative : ∀ m ∈ A,
        (0 : ℝ) ≤
          if pi n = m then
            (1 / 2 : ℝ) ^ d n * Real.sqrt (n : ℝ) / Real.sqrt (m : ℝ)
          else 0 := by
      intro m hm
      split_ifs <;> positivity
    have h := Finset.single_le_sum hNonnegative (hLanding n hn)
    simpa using h
  have hLayer : ∀ m ∈ A,
      (∑ n ∈ s,
        if pi n = m then
          (1 / 2 : ℝ) ^ d n * Real.sqrt (n : ℝ) / Real.sqrt (m : ℝ)
        else 0) ≤ 84 := by
    intro m hm
    have hSourcePositive : ∀ n ∈ s.filter (fun n => pi n = m), 0 < n := by
      intro n hn
      exact hPositive n (Finset.mem_filter.mp hn).1
    have hSourceRoute : ∀ n ∈ s.filter (fun n => pi n = m),
        iter (d n) n = m := by
      intro n hn
      obtain ⟨hns, hnm⟩ := Finset.mem_filter.mp hn
      simpa only [hnm] using hRoute n hns
    simpa only [Finset.sum_filter] using
      ROUTED_FIBRE_NORMALIZED_BOUND (s.filter (fun n => pi n = m)) d m
        (hTargets m hm) hSourcePositive hSourceRoute
  calc
    (∑ n ∈ s,
      (1 / 2 : ℝ) ^ d n * Real.sqrt (n : ℝ) / Real.sqrt (pi n : ℝ)) ≤
        ∑ n ∈ s, ∑ m ∈ A,
          if pi n = m then
            (1 / 2 : ℝ) ^ d n * Real.sqrt (n : ℝ) / Real.sqrt (m : ℝ)
          else 0 := Finset.sum_le_sum hSingle
    _ = ∑ m ∈ A, ∑ n ∈ s,
          if pi n = m then
            (1 / 2 : ℝ) ^ d n * Real.sqrt (n : ℝ) / Real.sqrt (m : ℝ)
          else 0 := Finset.sum_comm
    _ ≤ ∑ m ∈ A, (84 : ℝ) := Finset.sum_le_sum hLayer
    _ = 84 * (A.card : ℝ) := by simp [mul_comm]

end CollatzHalfHeight
