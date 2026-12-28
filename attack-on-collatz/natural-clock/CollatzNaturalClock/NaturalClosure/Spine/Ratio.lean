import CollatzNaturalClock.NaturalClosure.Spine.Reflect
import CollatzNaturalClock.NaturalClosure.Spine.Binomial

namespace CollatzNaturalClock.BX106a

set_option autoImplicit false
set_option maxHeartbeats 1000000

/-- Clearing the two adjacent denominators gives the exact reflected gap. -/
theorem ratio_identity (n a : ℕ) :
    (n+a+1)*(n+a+2) * (2*n).choose (n+a+2) +
      (4*n+2) * ((a+1) * (2*n).choose (n+a)) =
    (n+a+1)*(n+a+2) * (2*n).choose (n+a) := by
  have h := adjacent_identity (2*n) (n+a)
  have h' := adjacent_identity (2*n) (n+a+1)
  have h₁ := congrArg (fun x : ℕ => n*x) h
  have h₂ := congrArg (fun x : ℕ => (a+1)*x) h
  have h₃ := congrArg (fun x : ℕ => (n+a+1)*x) h'
  rw [show n+a+2 = n+a+1+1 by omega]
  linarith only [h₁, h₂, h₃]

theorem reflected_identity (n a : ℕ) :
    (n+a+1)*(n+a+2)*(completions n a).card =
      (4*n+2)*((a+1)*(2*n).choose (n+a)) := by
  have he := congrArg (fun x : ℕ => (n+a+1)*(n+a+2)*x) (reflection n a)
  linarith only [he,ratio_identity n a]

private theorem partial_choose (n l : ℕ) :
    (∑ i ∈ Finset.range l, n.choose i) ≤ 2^n := by
  induction n generalizing l with
  | zero =>
    cases l with
    | zero => simp
    | succ l =>
      rw [Finset.sum_range_succ']
      have he (i : ℕ) : Nat.choose 0 (i+1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
      simp [he]
  | succ n ih =>
    cases l with
    | zero => simp
    | succ l =>
      have hh := ih (l+1)
      have hu := ih l
      simp only [Finset.sum_range_succ', Nat.choose_zero_right] at hh
      rw [pow_succ]
      simp only [Finset.sum_range_succ', Nat.choose_zero_right,
        Nat.choose_succ_succ, Finset.sum_add_distrib]
      rw [Nat.add_assoc, Nat.mul_two]
      exact Nat.add_le_add hu hh

private theorem outer_le (n a : ℕ) :
    (2*n).choose (n+(a+1)) ≤ (2*n).choose (n+a) := by
  rw [← Nat.add_assoc]
  have hi := adjacent_identity (2*n) (n+a)
  have he : n * (2*n).choose (n+a+1) + a * (2*n).choose (n+a) +
      (a+1) * (2*n).choose (n+a+1) = n * (2*n).choose (n+a) := by linarith only [hi]
  by_cases hn : n=0
  · rw [hn, Nat.choose_eq_zero_of_lt (show 2*0 < 0+a+1 by omega)]
    exact Nat.zero_le _
  · refine Nat.le_of_mul_le_mul_left ?_ (show 0 < n by omega)
    rw [← he]
    exact (Nat.le_add_right _ _).trans (Nat.le_add_right _ _)

theorem atom_bound (n a : ℕ) :
    (a+1)*(2*n).choose (n+a) ≤ 4^n := by
  have hh : ∀ i : ℕ, i ≤ a → (2*n).choose (n+a) ≤ (2*n).choose (n+i) := by
    intro i hi
    induction a, hi using Nat.le_induction with
    | base => exact le_rfl
    | succ j _ ih => exact (outer_le n j).trans ih
  have hs := partial_choose (2*n) (n+(a+1))
  rw [Finset.sum_range_add,pow_mul] at hs
  calc
    _ = ∑ _i ∈ Finset.range (a+1), (2*n).choose (n+a) := by
      rw [Finset.sum_const,Finset.card_range,smul_eq_mul]
    _ ≤ ∑ i ∈ Finset.range (a+1), (2*n).choose (n+i) :=
      Finset.sum_le_sum (fun i hi => hh i (Nat.le_of_lt_succ (Finset.mem_range.mp hi)))
    _ ≤ _ := (Nat.le_add_left _ _).trans hs

/-- NC3 at every length, including zero remaining pairs. -/
theorem reflected_upper (n a : ℕ) : (n+1)*(completions n a).card ≤ 4*4^n := by
  refine Nat.le_of_mul_le_mul_left ?_ (show 0 < n+1 by omega)
  calc
    _ = (n+1)*(n+1)*(completions n a).card := (mul_assoc _ _ _).symm
    _ ≤ (n+a+1)*(n+a+2)*(completions n a).card :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul (by omega) (by omega))
    _ = (4*n+2)*((a+1)*(2*n).choose (n+a)) := reflected_identity n a
    _ ≤ (4*(n+1))*4^n := Nat.mul_le_mul (by omega) (atom_bound n a)
    _ = _ := by ring

/-- NC4 after clearing the fair denominator. -/
theorem last_pair_bound {m k : ℕ} (h : k < m) (a : ℕ) :
    m * (completions (m-k-1) a).card ≤ 4*(k+1)*4^(m-k-1) := by
  have hm : m ≤ (k+1)*(m-k-1+1) := by
    have hu := Nat.mul_le_mul_left k (show 1 ≤ m-k-1+1 by omega)
    rw [mul_one] at hu
    rw [add_mul,one_mul]
    omega
  calc
    _ ≤ (k+1)*(m-k-1+1)*(completions (m-k-1) a).card := Nat.mul_le_mul_right _ hm
    _ = (k+1)*((m-k-1+1)*(completions (m-k-1) a).card) := mul_assoc _ _ _
    _ ≤ (k+1)*(4*4^(m-k-1)) := Nat.mul_le_mul_left _ (reflected_upper _ a)
    _ = _ := by ring

end CollatzNaturalClock.BX106a
