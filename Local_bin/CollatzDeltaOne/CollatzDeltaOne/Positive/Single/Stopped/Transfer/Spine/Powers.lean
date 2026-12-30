import CollatzDeltaOne.GoodPaths.Congruence

/-!
The exponents record how many letters follow each odd step in a
schedule. The unused positions are even steps. Reading the exponents
in decreasing order assigns successive factors of three.
-/
namespace CollatzDeltaOne.Positive.Single.Steering

open GoodPaths.Schedule
set_option autoImplicit false

def polynomial {r : ℕ} (h : Fin r → ℕ) : ℕ :=
  ∑ i : Fin r, 3^i.val * 2^(h i)

private theorem polynomial_succ {r : ℕ} (h : Fin (r+1) → ℕ) :
    polynomial h = 2^(h 0) + 3 * polynomial (fun i : Fin r => h i.succ) := by
  unfold polynomial
  rw [Fin.sum_univ_succ, Finset.mul_sum]
  refine congrArg₂ Nat.add ?_ ?_
  · simp
  · refine Finset.sum_congr rfl ?_
    intro i _
    change 3^(i.val+1) * 2^(h i.succ) = 3 * (3^i.val * 2^(h i.succ))
    rw [pow_succ' (3 : ℕ) i.val, Nat.mul_assoc]

private theorem pad (w : List Bool) {d : ℕ} (hd : w.length ≤ d) :
    ∃ z : List Bool, z.length = d ∧ countO z = countO w ∧ offset z = offset w := by
  induction d, hd using Nat.le_induction with
  | base => exact ⟨w, rfl, rfl, rfl⟩
  | succ d _ ih =>
    obtain ⟨z, hz, hc, ho⟩ := ih
    exact ⟨false :: z, by rw [List.length_cons, hz], hc, ho⟩

theorem encode {r d : ℕ} (h : Fin r → ℕ) (hd : ∀ i, h i < d) (hs : StrictAnti h) :
    ∃ w : List Bool, w.length = d ∧ GoodPaths.Schedule.countO w = r ∧
      GoodPaths.Schedule.offset w = polynomial h := by
  induction r generalizing d with
  | zero =>
    obtain ⟨w, hw, hc, ho⟩ := pad [] (d := d) (Nat.zero_le d)
    exact ⟨w, hw, hc, by simpa [offset, polynomial] using ho⟩
  | succ r ih =>
    have ht (i : Fin r) : h i.succ < h 0 :=
      hs (show (0 : Fin (r+1)) < i.succ from Nat.succ_pos i.val)
    have ha : StrictAnti (fun i : Fin r => h i.succ) := by
      intro i j hij
      exact hs (show i.succ < j.succ from Nat.succ_lt_succ hij)
    obtain ⟨w, hw, hc, ho⟩ :=
      ih (d := h 0) (fun i : Fin r => h i.succ) ht ha
    have hl : (true :: w).length ≤ d := by
      rw [List.length_cons, hw]
      exact hd 0
    obtain ⟨z, hz, hzc, hzo⟩ := pad (true :: w) hl
    refine ⟨z, hz, ?_, ?_⟩
    · rw [hzc, countO, hc]
    · rw [hzo, offset, hw, ho, polynomial_succ h]

end CollatzDeltaOne.Positive.Single.Steering
