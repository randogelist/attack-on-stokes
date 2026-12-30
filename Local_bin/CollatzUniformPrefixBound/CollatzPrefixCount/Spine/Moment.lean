import CollatzPrefixCount.Spine.Records

set_option autoImplicit false
noncomputable section
namespace ConditionalClosure.Reciprocal20
open CollatzAP
open scoped BigOperators

/-- Adding a multiple of the parity period preserves the prefix and gives
the exact difference between the two terminal values. -/
theorem record_lift (j y a : ℕ) :
    recordOdds j (y + 2 ^ j * a) = recordOdds j y ∧
    orbit j (y + 2 ^ j * a) = orbit j y + 3 ^ recordOdds j y * a := by
  induction j generalizing y a with
  | zero =>
    have horb (n : ℕ) : orbit 0 n = n := rfl
    simp [recordOdds, horb]
  | succ j ih =>
    have hd : 2 ^ (j + 1) * a = 2 * (2 ^ j * a) := by rw [pow_succ]; ring
    have hm : (y + 2 ^ (j + 1) * a) % 2 = y % 2 := by rw [hd]; omega
    simp only [recordOdds, orbit_succ_first, hm]
    by_cases he : y % 2 = 0
    · have hH : H (y + 2 ^ (j + 1) * a) = H y + 2 ^ j * a := by
        simp only [H, hm, he, ite_true]
        rw [hd]
        omega
      rw [hH, if_pos he, Nat.add_zero, Nat.add_zero]
      exact ih (H y) a
    · have hH : H (y + 2 ^ (j + 1) * a) = H y + 2 ^ j * (3 * a) := by
        simp only [H, hm, if_neg he]
        rw [hd, show 2 ^ j * (3 * a) = 3 * (2 ^ j * a) by ring]
        omega
      obtain ⟨hc, ho⟩ := ih (H y) (3 * a)
      rw [hH, if_neg he, hc, ho, pow_succ 3, Nat.mul_assoc]
      exact ⟨rfl, rfl⟩

private theorem record_last (j y : ℕ) :
    recordOdds (j + 1) y =
      recordOdds j y + (if orbit j y % 2 = 0 then 0 else 1) := by
  induction j generalizing y with
  | zero => simp [recordOdds, show orbit 0 y = y from rfl]
  | succ j ih =>
    calc
      recordOdds (j + 1 + 1) y =
          recordOdds (j + 1) (H y) + (if y % 2 = 0 then 0 else 1) := rfl
      _ = _ := by
        rw [ih (H y), orbit_succ_first, recordOdds]
        omega

private theorem record_pair (w : ℝ) (j y : ℕ) :
    w ^ recordOdds (j + 1) y + w ^ recordOdds (j + 1) (y + 2 ^ j) =
      (1 + w) * w ^ recordOdds j y := by
  obtain ⟨hc, ho⟩ := record_lift j y 1
  simp only [mul_one] at hc ho
  have hp (k : ℕ) : (3 ^ k : ℕ) % 2 = 1 := by
    induction k with
    | zero => norm_num
    | succ k ih => rw [pow_succ]; omega
  have hodd := hp (recordOdds j y)
  rw [record_last j y, record_last j (y + 2 ^ j), hc, ho]
  by_cases he : orbit j y % 2 = 0
  · have hf : (orbit j y + 3 ^ recordOdds j y) % 2 ≠ 0 := by omega
    rw [if_pos he, if_neg hf, Nat.add_zero, pow_succ]
    ring
  · have hf : (orbit j y + 3 ^ recordOdds j y) % 2 = 0 := by omega
    rw [if_neg he, if_pos hf, Nat.add_zero, pow_succ]
    ring

/-- The moment on every complete interval of length 2^j. -/
theorem record_moment (w : ℝ) (x j : ℕ) :
    (∑ i ∈ Finset.range (2 ^ j), w ^ recordOdds j (x + i)) = (1 + w) ^ j := by
  induction j with
  | zero => simp [recordOdds]
  | succ j ih =>
    rw [pow_succ (2 : ℕ), Nat.mul_two, Finset.sum_range_add, ← Finset.sum_add_distrib]
    calc
      _ = ∑ i ∈ Finset.range (2 ^ j), (1 + w) * w ^ recordOdds j (x + i) := by
        apply Finset.sum_congr rfl
        intro i _
        rw [show x + (2 ^ j + i) = x + i + 2 ^ j by omega]
        exact record_pair w j (x + i)
      _ = (1 + w) ^ (j + 1) := by rw [← Finset.mul_sum, ih, pow_succ]; ring

theorem shell_moment (w : ℝ) (j : ℕ) :
    (∑ y ∈ Finset.Ico (2 ^ j) (2 ^ (j + 1)), w ^ recordOdds j y) = (1 + w) ^ j := by
  rw [← record_moment w (2 ^ j) j]
  symm
  have hd : (2 : ℕ) ^ (j + 1) = 2 ^ j * 2 := pow_succ _ _
  refine Finset.sum_bij (fun i _ => 2 ^ j + i) ?_ ?_ ?_ ?_
  · intro i hi
    have := Finset.mem_range.mp hi
    exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
  · intro i _ k _ he
    omega
  · intro y hy
    obtain ⟨hl, hu⟩ := Finset.mem_Ico.mp hy
    exact ⟨y - 2 ^ j, Finset.mem_range.mpr (by omega), by omega⟩
  · intro i _
    rfl

theorem record_affine_upper (j y : ℕ) :
    2 ^ j * orbit j y ≤ 3 ^ recordOdds j y * (y + 2 ^ j) := by
  induction j generalizing y with
  | zero => simp [recordOdds, show orbit 0 y = y from rfl]
  | succ j ih =>
    have hs : 2 * (H y + 2 ^ j) ≤
        3 ^ (if y % 2 = 0 then (0 : ℕ) else 1) * (y + 2 ^ (j + 1)) := by
      rw [pow_succ (2 : ℕ)]
      by_cases he : y % 2 = 0
      · simp only [H, if_pos he, pow_zero, one_mul]
        omega
      · have hp : 0 < (2 : ℕ) ^ j := by positivity
        simp only [H, if_neg he, pow_one]
        omega
    rw [orbit_succ_first, recordOdds, pow_add (3 : ℕ), Nat.mul_assoc]
    calc
      2 ^ (j + 1) * orbit j (H y) = 2 * (2 ^ j * orbit j (H y)) := by rw [pow_succ]; ring
      _ ≤ 2 * (3 ^ recordOdds j (H y) * (H y + 2 ^ j)) := Nat.mul_le_mul_left 2 (ih _)
      _ = 3 ^ recordOdds j (H y) * (2 * (H y + 2 ^ j)) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ hs

theorem shell_image_bound {j y : ℕ} (hy : y ∈ Finset.Ico (2 ^ j) (2 ^ (j + 1))) :
    orbit j y ≤ 3 * 3 ^ recordOdds j y := by
  have hu := (Finset.mem_Ico.mp hy).2
  rw [pow_succ] at hu
  have hb : y + 2 ^ j ≤ 3 * 2 ^ j := by omega
  refine le_of_mul_le_mul_left ?_ (by positivity : 0 < (2 : ℕ) ^ j)
  calc
    2 ^ j * orbit j y ≤ 3 ^ recordOdds j y * (y + 2 ^ j) := record_affine_upper j y
    _ ≤ 3 ^ recordOdds j y * (3 * 2 ^ j) := Nat.mul_le_mul_left _ hb
    _ = 2 ^ j * (3 * 3 ^ recordOdds j y) := by ring

end ConditionalClosure.Reciprocal20
end
