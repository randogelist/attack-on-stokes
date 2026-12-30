import FrontierArchive.Crown.Routing
import FrontierArchive.Crown.FirstPassage

/-!
Finite ordinary counting from the actual first-arrival clock.
The discount is removed fibre by fibre. The resulting carrier quantity is
the sum of inverse square roots of actual landing heights.
-/

open scoped BigOperators

namespace CollatzHalfHeight

theorem ROUTED_FIBRE_COUNT_FROM_CLOCK_BOUND
    (s : Finset ℕ) (d : ℕ → ℕ) (m U : ℕ) (H : ℝ)
    (hm : 0 < m) (hH : 0 ≤ H)
    (hPositive : ∀ n ∈ s, 0 < n)
    (hRoute : ∀ n ∈ s, iter (d n) n = m)
    (hRange : ∀ n ∈ s, n ≤ U)
    (hClock : ∀ n ∈ s, (2 : ℝ) ^ d n * (m : ℝ) ≤ H * (n : ℝ)) :
    (s.card : ℝ) ≤ 84 * H * Real.sqrt (U : ℝ) / Real.sqrt (m : ℝ) := by
  have hSqrt : 0 < Real.sqrt (m : ℝ) :=
    Real.sqrt_pos.mpr (by exact_mod_cast hm)
  have hPoint : ∀ n ∈ s,
      (m : ℝ) ≤ H * Real.sqrt (U : ℝ) *
        ((1 / 2 : ℝ) ^ d n * Real.sqrt (n : ℝ)) := by
    intro n hn
    have hCancel : (1 / 2 : ℝ) ^ d n * (2 : ℝ) ^ d n = 1 := by
      rw [← mul_pow]
      norm_num
    have hHeight : (n : ℝ) ≤ Real.sqrt (U : ℝ) * Real.sqrt (n : ℝ) := by
      have hMono : Real.sqrt (n : ℝ) ≤ Real.sqrt (U : ℝ) :=
        Real.sqrt_le_sqrt (by exact_mod_cast hRange n hn)
      have h := mul_le_mul_of_nonneg_right hMono (Real.sqrt_nonneg (n : ℝ))
      simpa only [Real.mul_self_sqrt (Nat.cast_nonneg n)] using h
    calc
      (m : ℝ) = (1 / 2 : ℝ) ^ d n * ((2 : ℝ) ^ d n * (m : ℝ)) := by
        rw [← mul_assoc, hCancel, one_mul]
      _ ≤ (1 / 2 : ℝ) ^ d n * (H * (n : ℝ)) :=
        mul_le_mul_of_nonneg_left (hClock n hn) (by positivity)
      _ ≤ (1 / 2 : ℝ) ^ d n *
          (H * (Real.sqrt (U : ℝ) * Real.sqrt (n : ℝ))) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hHeight hH) (by positivity)
      _ = H * Real.sqrt (U : ℝ) *
          ((1 / 2 : ℝ) ^ d n * Real.sqrt (n : ℝ)) := by ring
  have hSum : (s.card : ℝ) * (m : ℝ) ≤
      H * Real.sqrt (U : ℝ) *
        ∑ n ∈ s, (1 / 2 : ℝ) ^ d n * Real.sqrt (n : ℝ) := by
    simpa only [Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum] using
      Finset.sum_le_sum hPoint
  have hUpper : (s.card : ℝ) * (m : ℝ) ≤
      84 * H * Real.sqrt (U : ℝ) * Real.sqrt (m : ℝ) := by
    calc
      _ ≤ H * Real.sqrt (U : ℝ) *
          ∑ n ∈ s, (1 / 2 : ℝ) ^ d n * Real.sqrt (n : ℝ) := hSum
      _ ≤ H * Real.sqrt (U : ℝ) * (84 * Real.sqrt (m : ℝ)) :=
        mul_le_mul_of_nonneg_left
          (ROUTED_FIBRE_BOUND s d m hm hPositive hRoute) (by positivity)
      _ = _ := by ring
  apply (le_div_iff₀ hSqrt).mpr
  apply (mul_le_mul_iff_left₀ hSqrt).mp
  calc
    ((s.card : ℝ) * Real.sqrt (m : ℝ)) * Real.sqrt (m : ℝ) =
        (s.card : ℝ) * (m : ℝ) := by
      rw [mul_assoc, Real.mul_self_sqrt (Nat.cast_nonneg m)]
    _ ≤ _ := hUpper

private theorem fibre_card_sum
    (s A : Finset ℕ) (e : ℕ → ℕ)
    (hLanding : ∀ n ∈ s, e n ∈ A) :
    (s.card : ℝ) = ∑ m ∈ A, ((s.filter (fun n => e n = m)).card : ℝ) := by
  classical
  calc
    (s.card : ℝ) = ∑ n ∈ s, (1 : ℝ) := by simp
    _ = ∑ n ∈ s, ∑ m ∈ A, if e n = m then (1 : ℝ) else 0 := by
      apply Finset.sum_congr rfl
      intro n hn
      simp [hLanding n hn]
    _ = ∑ m ∈ A, ∑ n ∈ s, if e n = m then (1 : ℝ) else 0 :=
      Finset.sum_comm
    _ = ∑ m ∈ A, ((s.filter (fun n => e n = m)).card : ℝ) := by
      apply Finset.sum_congr rfl
      intro m hm
      simp

/-- Actual first-arrival routes with at most `R` odd steps satisfy the
weighted-root ordinary-counting estimate. -/
theorem FIRST_HIT_WEIGHTED_ROOT_COUNT
    (s A : Finset ℕ) (d e : ℕ → ℕ) (U R : ℕ)
    (hPositive : ∀ n ∈ s, 0 < n)
    (hTargets : ∀ m ∈ A, 0 < m)
    (hLanding : ∀ n ∈ s, e n ∈ A)
    (hFirst : ∀ n ∈ s, FirstHit n (e n) (d n))
    (hRange : ∀ n ∈ s, n ≤ U)
    (hOdd : ∀ n ∈ s, oddCount n (d n) ≤ R) :
    (s.card : ℝ) ≤
      84 * (3 : ℝ) ^ R * Real.sqrt ((R : ℝ) + 1) * Real.sqrt (U : ℝ) *
        ∑ m ∈ A, (Real.sqrt (m : ℝ))⁻¹ := by
  classical
  let H : ℝ := (3 : ℝ) ^ R * Real.sqrt ((R : ℝ) + 1)
  have hH : 0 ≤ H := by dsimp [H]; positivity
  have hLayer : ∀ m ∈ A,
      ((s.filter (fun n => e n = m)).card : ℝ) ≤
        84 * H * Real.sqrt (U : ℝ) / Real.sqrt (m : ℝ) := by
    intro m hm
    apply ROUTED_FIBRE_COUNT_FROM_CLOCK_BOUND
      (s.filter (fun n => e n = m)) d m U H (hTargets m hm) hH
    · intro n hn
      exact hPositive n (Finset.mem_filter.mp hn).1
    · intro n hn
      obtain ⟨hns, hnm⟩ := Finset.mem_filter.mp hn
      simpa only [hnm] using (hFirst n hns).1
    · intro n hn
      exact hRange n (Finset.mem_filter.mp hn).1
    · intro n hn
      obtain ⟨hns, hnm⟩ := Finset.mem_filter.mp hn
      have hFirstM : FirstHit n m (d n) := by
        simpa only [hnm] using hFirst n hns
      have hActual := FIRST_HIT_INVERSE_WEIGHT_BOUND
        (hPositive n hns) (hTargets m hm) hFirstM
      have hPow : (3 : ℝ) ^ oddCount n (d n) ≤ (3 : ℝ) ^ R :=
        pow_le_pow_right₀ (by norm_num) (hOdd n hns)
      have hSqrt : Real.sqrt ((oddCount n (d n) : ℝ) + 1) ≤
          Real.sqrt ((R : ℝ) + 1) := by
        apply Real.sqrt_le_sqrt
        exact_mod_cast Nat.succ_le_succ (hOdd n hns)
      have hCoefficient : (3 : ℝ) ^ oddCount n (d n) *
          Real.sqrt ((oddCount n (d n) : ℝ) + 1) ≤ H := by
        exact mul_le_mul hPow hSqrt (by positivity) (by positivity)
      exact hActual.trans
        (mul_le_mul_of_nonneg_right hCoefficient (Nat.cast_nonneg n))
  calc
    (s.card : ℝ) = ∑ m ∈ A, ((s.filter (fun n => e n = m)).card : ℝ) :=
      fibre_card_sum s A e hLanding
    _ ≤ ∑ m ∈ A, 84 * H * Real.sqrt (U : ℝ) / Real.sqrt (m : ℝ) :=
      Finset.sum_le_sum hLayer
    _ = 84 * H * Real.sqrt (U : ℝ) *
        ∑ m ∈ A, (Real.sqrt (m : ℝ))⁻¹ := by
      simp only [div_eq_mul_inv, Finset.mul_sum]
    _ = _ := by dsimp [H]; ring

def oddShort (s : Finset ℕ) (d : ℕ → ℕ) (R : ℕ) : Finset ℕ :=
  s.filter (fun n => oddCount n (d n) ≤ R)

def oddLong (s : Finset ℕ) (d : ℕ → ℕ) (R : ℕ) : Finset ℕ :=
  s.filter (fun n => R < oddCount n (d n))

theorem ODD_STEP_PARTITION (s : Finset ℕ) (d : ℕ → ℕ) (R : ℕ) :
    s.card = (oddShort s d R).card + (oddLong s d R).card := by
  have hUnion : oddShort s d R ∪ oddLong s d R = s := by
    ext n
    simp only [oddShort, oddLong, Finset.mem_union, Finset.mem_filter]
    constructor
    · exact fun h => h.elim And.left And.left
    · intro hn
      rcases le_or_gt (oddCount n (d n)) R with hs | hl
      · exact Or.inl ⟨hn, hs⟩
      · exact Or.inr ⟨hn, hl⟩
  have hDisjoint : Disjoint (oddShort s d R) (oddLong s d R) := by
    apply Finset.disjoint_left.mpr
    intro n hShort hLong
    have hs := (Finset.mem_filter.mp hShort).2
    have hl := (Finset.mem_filter.mp hLong).2
    omega
  simpa only [hUnion] using Finset.card_union_of_disjoint hDisjoint

theorem ODD_STEP_NORMALIZED_GAP
    (s : Finset ℕ) (d : ℕ → ℕ) (R : ℕ) (Q M : ℝ)
    (hQ : 0 < Q) (hShort : ((oddShort s d R).card : ℝ) ≤ M) :
    0 ≤ (s.card : ℝ) / Q - ((oddLong s d R).card : ℝ) / Q ∧
    (s.card : ℝ) / Q - ((oddLong s d R).card : ℝ) / Q ≤ M / Q := by
  have hPartition : (s.card : ℝ) =
      ((oddShort s d R).card : ℝ) + ((oddLong s d R).card : ℝ) := by
    exact_mod_cast ODD_STEP_PARTITION s d R
  have hGap : (s.card : ℝ) / Q - ((oddLong s d R).card : ℝ) / Q =
      ((oddShort s d R).card : ℝ) / Q := by rw [hPartition]; ring
  rw [hGap]
  exact ⟨div_nonneg (Nat.cast_nonneg _) hQ.le,
    div_le_div_of_nonneg_right hShort hQ.le⟩

theorem FIRST_HIT_ODD_TAIL_REDUCTION
    (s A : Finset ℕ) (d e : ℕ → ℕ) (U R : ℕ) (Q : ℝ)
    (hQ : 0 < Q)
    (hPositive : ∀ n ∈ s, 0 < n)
    (hTargets : ∀ m ∈ A, 0 < m)
    (hLanding : ∀ n ∈ s, e n ∈ A)
    (hFirst : ∀ n ∈ s, FirstHit n (e n) (d n))
    (hRange : ∀ n ∈ s, n ≤ U) :
    0 ≤ (s.card : ℝ) / Q - ((oddLong s d R).card : ℝ) / Q ∧
    (s.card : ℝ) / Q - ((oddLong s d R).card : ℝ) / Q ≤
      (84 * (3 : ℝ) ^ R * Real.sqrt ((R : ℝ) + 1) * Real.sqrt (U : ℝ) *
        ∑ m ∈ A, (Real.sqrt (m : ℝ))⁻¹) / Q := by
  apply ODD_STEP_NORMALIZED_GAP s d R Q _ hQ
  apply FIRST_HIT_WEIGHTED_ROOT_COUNT (oddShort s d R) A d e U R
  · intro n hn
    exact hPositive n (Finset.mem_filter.mp hn).1
  · exact hTargets
  · intro n hn
    exact hLanding n (Finset.mem_filter.mp hn).1
  · intro n hn
    exact hFirst n (Finset.mem_filter.mp hn).1
  · intro n hn
    exact hRange n (Finset.mem_filter.mp hn).1
  · intro n hn
    exact (Finset.mem_filter.mp hn).2

end CollatzHalfHeight
