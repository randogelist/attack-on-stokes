import CollatzReciprocal20.Spine.Record

/-!
Dyadic parity and the local contraction estimate of revision 6, section 2.
The tail exponent is 47499/50000. The contraction exponent is 59999/60000.
Both are expressed by natural powers so no logarithm estimates are needed.
-/

open Finset CollatzAP

set_option exponentiation.threshold 150000
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

namespace CollatzRS20

private theorem three_pow_mod_two (k : ℕ) : 3 ^ k % 2 = 1 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ]
    omega

/-- One factor of a per odd input, one factor of b per even input. -/
def parityWeight (a b j n : ℕ) : ℕ :=
  a ^ (oddCount j n) * b ^ (j - oddCount j n)

private theorem parityWeight_succ (a b j n : ℕ) :
    parityWeight a b (j + 1) n =
      parityWeight a b j n * (if orbit j n % 2 = 0 then b else a) := by
  have hj := oddCount_le j n
  unfold parityWeight
  by_cases h : orbit j n % 2 = 0
  · rw [if_pos h, oddCount, h, Nat.add_zero,
        show j + 1 - oddCount j n = j - oddCount j n + 1 by omega, pow_succ]
    ring
  · have h1 : orbit j n % 2 = 1 := by omega
    rw [if_neg h, oddCount, h1,
        show j + 1 - (oddCount j n + 1) = j - oddCount j n by omega, pow_succ]
    ring

private theorem parityWeight_pair (a b j n : ℕ) :
    parityWeight a b (j + 1) n + parityWeight a b (j + 1) (n + 2 ^ j) =
      parityWeight a b j n * (a + b) := by
  have hl := oddCount_lift j n 1
  simp only [mul_one] at hl
  obtain ⟨hc, ho⟩ := hl
  have hw : parityWeight a b j (n + 2 ^ j) = parityWeight a b j n := by
    simp only [parityWeight, hc]
  rw [parityWeight_succ, parityWeight_succ, hw, ho]
  have hp := three_pow_mod_two (oddCount j n)
  by_cases h : orbit j n % 2 = 0
  · have h' : (orbit j n + 3 ^ (oddCount j n)) % 2 ≠ 0 := by omega
    rw [if_pos h, if_neg h']
    ring
  · have h' : (orbit j n + 3 ^ (oddCount j n)) % 2 = 0 := by omega
    rw [if_neg h, if_pos h']
    ring

/-- Exact binomial generating function on every translated dyadic interval. -/
theorem parityWeight_sum (a b j s : ℕ) :
    ∑ n ∈ Ico s (s + 2 ^ j), parityWeight a b j n = (a + b) ^ j := by
  have shifted : ∑ i ∈ range (2 ^ j), parityWeight a b j (s + i) = (a + b) ^ j := by
    induction j with
    | zero => simp [parityWeight, oddCount]
    | succ j ih =>
      rw [pow_succ 2, Nat.mul_two, sum_range_add, ← sum_add_distrib,
          pow_succ (a + b), ← ih, sum_mul]
      apply sum_congr rfl
      intro i _
      rw [show s + (2 ^ j + i) = s + i + 2 ^ j by omega]
      exact parityWeight_pair a b j (s + i)
  rw [← shifted]
  symm
  refine sum_bij (fun i _ => s + i) ?_ ?_ ?_ ?_
  · intro i hi
    have h := mem_range.mp hi
    exact mem_Ico.mpr ⟨by omega, by omega⟩
  · intro i _ k _ h
    exact Nat.add_left_cancel h
  · intro n hn
    obtain ⟨hl, hu⟩ := mem_Ico.mp hn
    exact ⟨n - s, mem_range.mpr (by omega), Nat.add_sub_of_le hl⟩
  · intro i _
    rfl

private theorem parityWeight_mono {a b k i t : ℕ}
    (hba : b ≤ a) (hit : i ≤ t) (htk : t ≤ k) :
    a ^ i * b ^ (k - i) ≤ a ^ t * b ^ (k - t) := by
  have ht : a ^ t = a ^ i * a ^ (t - i) := by
    rw [← pow_add, Nat.add_sub_of_le hit]
  have hk : b ^ (k - i) = b ^ (t - i) * b ^ (k - t) := by
    rw [← pow_add, show t - i + (k - t) = k - i by omega]
  rw [ht, hk, ← Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hba _))

private theorem parityWeight_floor {a b p q j n : ℕ}
    (hba : b ≤ a) (h : p * j ≤ oddCount j n * q) :
    (a ^ p * b ^ (q - p)) ^ j ≤ (parityWeight a b j n) ^ q := by
  have h' := Nat.mul_le_mul_right q (oddCount_le j n)
  simp only [parityWeight, mul_pow, ← pow_mul, Nat.sub_mul]
  rw [Nat.mul_comm q j]
  exact parityWeight_mono hba h h'

/-- Integer Chernoff inequality. The only numerical input is a comparison
of two natural numbers for the chosen weight and exponent. -/
theorem parity_tail_pow {a b p q L j : ℕ} (s t : Finset ℕ)
    (hb : 0 < b) (hba : b ≤ a) (hq : 0 < q)
    (hsub : t ⊆ s)
    (hodd : ∀ n ∈ t, p * j ≤ oddCount j n * q)
    (hs : ∑ n ∈ s, parityWeight a b j n = (a + b) ^ j)
    (hnum : (a + b) ^ q ≤ 2 ^ L * (a ^ p * b ^ (q - p))) :
    t.card ^ q ≤ 2 ^ (L * j) := by
  rcases t.eq_empty_or_nonempty with ht | ht
  · simp [ht, Nat.ne_of_gt hq]
  obtain ⟨n, hn, hmin⟩ := Finset.exists_min_image t (parityWeight a b j) ht
  have hw : t.card * parityWeight a b j n ≤ (a + b) ^ j := by
    calc
      _ = ∑ _m ∈ t, parityWeight a b j n := by simp
      _ ≤ ∑ m ∈ t, parityWeight a b j m := sum_le_sum (fun m hm => hmin m hm)
      _ ≤ ∑ m ∈ s, parityWeight a b j m :=
        sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.zero_le _)
      _ = _ := hs
  have ha := lt_of_lt_of_le hb hba
  have hmul :
      t.card ^ q * (a ^ p * b ^ (q - p)) ^ j ≤
      2 ^ (L * j) * (a ^ p * b ^ (q - p)) ^ j := by
    calc
      _ ≤ t.card ^ q * (parityWeight a b j n) ^ q :=
        Nat.mul_le_mul_left _ (parityWeight_floor hba (hodd n hn))
      _ = (t.card * parityWeight a b j n) ^ q := (mul_pow _ _ _).symm
      _ ≤ ((a + b) ^ j) ^ q := Nat.pow_le_pow_left hw _
      _ = ((a + b) ^ q) ^ j := by rw [← pow_mul, ← pow_mul, Nat.mul_comm j q]
      _ ≤ (2 ^ L * (a ^ p * b ^ (q - p))) ^ j := Nat.pow_le_pow_left hnum _
      _ = _ := by rw [mul_pow, ← pow_mul]
  by_contra! hgt
  exact (not_lt_of_ge hmul) (Nat.mul_lt_mul_of_pos_right hgt (by positivity))

/-- One half of the exponents in the integer comparison of revision 6. -/
theorem entropy_arithmetic :
    (6309 + 3691 : ℕ) ^ 50000 ≤
    2 ^ 47499 * (6309 ^ 31545 * 3691 ^ (50000 - 31545)) := by
  decide +kernel

def exceptionalShell (j : ℕ) : Finset ℕ :=
  (Ico (2 ^ j) (2 ^ (j + 1))).filter (fun n => 6309 * j < 10000 * oddCount j n)

theorem exceptionalShell_pow_bound (j : ℕ) :
    (exceptionalShell j).card ^ 50000 ≤ 2 ^ (47499 * j) := by
  apply parity_tail_pow (a := 6309) (b := 3691) (p := 31545) (q := 50000)
    (L := 47499) (j := j) (Ico (2 ^ j) (2 ^ (j + 1))) (exceptionalShell j)
    (by decide) (by decide) (by decide) (Finset.filter_subset _ _)
  · intro n hn
    have h := (mem_filter.mp hn).2
    omega
  · rw [show (2 : ℕ) ^ (j + 1) = 2 ^ j + 2 ^ j by rw [pow_succ, Nat.mul_two]]
    exact parityWeight_sum 6309 3691 j (2 ^ j)
  · exact entropy_arithmetic

theorem exceptionalShell_scaled (j k : ℕ) (hk : 1000000 * j ≤ k) :
    (exceptionalShell k).card * 2 ^ (50020 * j) ≤ 2 ^ k := by
  have hh : ((exceptionalShell k).card * 2 ^ (50020 * j)) ^ 50000 ≤
      ((2 : ℕ) ^ k) ^ 50000 := by
    calc
      _ = (exceptionalShell k).card ^ 50000 * 2 ^ (50020 * j * 50000) := by
        rw [mul_pow, pow_mul 2 (50020 * j) 50000]
      _ ≤ 2 ^ (47499 * k) * 2 ^ (50020 * j * 50000) :=
        Nat.mul_le_mul_right _ (exceptionalShell_pow_bound k)
      _ = 2 ^ (47499 * k + 50020 * j * 50000) := (pow_add _ _ _).symm
      _ ≤ 2 ^ (k * 50000) := Nat.pow_le_pow_right (by decide) (by omega)
      _ = _ := pow_mul 2 k 50000
  by_contra! h
  apply not_lt_of_ge hh
  calc
    _ = ((2 : ℕ) ^ k) ^ 49999 * 2 ^ k := pow_succ (2 ^ k) 49999
    _ < ((2 : ℕ) ^ k) ^ 49999 * ((exceptionalShell k).card * 2 ^ (50020 * j)) :=
      Nat.mul_lt_mul_of_pos_left h (by positivity)
    _ ≤ ((exceptionalShell k).card * 2 ^ (50020 * j)) ^ 49999 *
        ((exceptionalShell k).card * 2 ^ (50020 * j)) :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (le_of_lt h) _)
    _ = _ := (pow_succ _ 49999).symm

private theorem shortcut_linear_upper (n : ℕ) :
    2 * H n ≤ 3 ^ (n % 2) * n + 1 := by
  by_cases hn : n % 2 = 0
  · simp only [H, hn, if_true, pow_zero, one_mul]
    omega
  · have hn' : n % 2 = 1 := by omega
    simp only [H, hn', Nat.one_ne_zero, if_false, pow_one]
    omega

theorem orbit_scaled_upper (j n : ℕ) :
    2 ^ j * orbit j n ≤ 3 ^ (oddCount j n) * (n + 2 ^ j) := by
  induction j with
  | zero => simp [orbit, oddCount]
  | succ j ih =>
    have hp : 0 < (3 : ℕ) ^ (oddCount j n + orbit j n % 2) := by positivity
    have he : 2 ^ j ≤ 3 ^ (oddCount j n + orbit j n % 2) * 2 ^ j := by
      simpa only [one_mul] using Nat.mul_le_mul_right (2 ^ j) (Nat.succ_le_of_lt hp)
    calc
      _ = 2 ^ j * (2 * H (orbit j n)) := by rw [pow_succ, Nat.mul_assoc, orbit]
      _ ≤ 2 ^ j * (3 ^ (orbit j n % 2) * orbit j n + 1) :=
        Nat.mul_le_mul_left _ (shortcut_linear_upper _)
      _ = 3 ^ (orbit j n % 2) * (2 ^ j * orbit j n) + 2 ^ j := by ring
      _ ≤ 3 ^ (orbit j n % 2) * (3 ^ (oddCount j n) * (n + 2 ^ j)) +
          3 ^ (oddCount j n + orbit j n % 2) * 2 ^ j :=
        Nat.add_le_add (Nat.mul_le_mul_left _ ih) he
      _ = _ := by rw [oddCount, pow_add, pow_succ]; ring

theorem orbit_shell_lt {j n : ℕ} (hn : n < 2 ^ (j + 1)) :
    orbit j n < 3 * 3 ^ (oddCount j n) := by
  rw [pow_succ] at hn
  have ht : n + 2 ^ j < 3 * 2 ^ j := by omega
  by_contra! h
  apply (not_lt_of_ge (orbit_scaled_upper j n))
  calc
    _ < 3 ^ (oddCount j n) * (3 * 2 ^ j) :=
      Nat.mul_lt_mul_of_pos_left ht (by positivity)
    _ = 2 ^ j * (3 * 3 ^ (oddCount j n)) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ h

theorem contraction_arithmetic : (3 : ℕ) ^ 37854 ≤ 2 ^ 59998 := by
  decide +kernel

/-- A nonexceptional starting point contracts with a fixed rational exponent. -/
theorem contraction_to_shell_pow {j n : ℕ} (hj : 120000 ≤ j)
    (hn : n ∈ Ico (2 ^ j) (2 ^ (j + 1))) (he : n ∉ exceptionalShell j) :
    (orbit j n) ^ 60000 ≤ (2 ^ j) ^ 59999 := by
  have hodd : 10000 * oddCount j n ≤ 6309 * j := by
    exact le_of_not_gt (fun h => he (mem_filter.mpr ⟨hn, h⟩))
  have hu := (mem_Ico.mp hn).2
  have hscale : oddCount j n * 60000 ≤ 37854 * j := by omega
  have hthree : (3 : ℕ) ^ 60000 ≤ 2 ^ 120000 := by decide +kernel
  calc
    _ ≤ (3 * 3 ^ (oddCount j n)) ^ 60000 :=
      Nat.pow_le_pow_left (le_of_lt (orbit_shell_lt hu)) _
    _ = 3 ^ 60000 * 3 ^ (oddCount j n * 60000) := by rw [mul_pow, ← pow_mul]
    _ ≤ 2 ^ 120000 * 3 ^ (37854 * j) :=
      Nat.mul_le_mul hthree (Nat.pow_le_pow_right (by decide) hscale)
    _ = 2 ^ 120000 * (3 ^ 37854) ^ j := by rw [pow_mul 3 37854 j]
    _ ≤ 2 ^ 120000 * (2 ^ 59998) ^ j :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left contraction_arithmetic j)
    _ = 2 ^ (120000 + 59998 * j) := by rw [← pow_mul, ← pow_add]
    _ ≤ 2 ^ (j * 59999) := Nat.pow_le_pow_right (by decide) (by omega)
    _ = (2 ^ j) ^ 59999 := pow_mul 2 j 59999

theorem contraction_off_exceptional {j n : ℕ} (hj : 120000 ≤ j)
    (hn : n ∈ Ico (2 ^ j) (2 ^ (j + 1))) (he : n ∉ exceptionalShell j) :
    (orbit j n) ^ 60000 ≤ n ^ 59999 :=
  le_trans (contraction_to_shell_pow hj hn he) (Nat.pow_le_pow_left (mem_Ico.mp hn).1 _)

theorem orbit_lt_shell {k n : ℕ} (hk : 1000000 ≤ k)
    (hn : n ∈ Finset.Ico (2 ^ k) (2 ^ (k + 1))) (h : n ∉ exceptionalShell k) :
    orbit k n < 2 ^ k := by
  have hp := contraction_to_shell_pow (by omega : 120000 ≤ k) hn h
  have hbase : 1 < (2 : ℕ) ^ k := by
    have hh := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) (by omega : 1 ≤ k)
    exact lt_of_lt_of_le (by decide : 1 < (2 : ℕ) ^ 1) hh
  have hlt : ((2 : ℕ) ^ k) ^ 59999 < (2 ^ k) ^ 60000 := by
    calc
      _ = ((2 : ℕ) ^ k) ^ 59999 * 1 := (mul_one _).symm
      _ < ((2 : ℕ) ^ k) ^ 59999 * 2 ^ k :=
        Nat.mul_lt_mul_of_pos_left hbase (by positivity)
      _ = _ := (pow_succ _ 59999).symm
  by_contra! hge
  exact (not_lt_of_ge (Nat.pow_le_pow_left hge 60000)) (lt_of_le_of_lt hp hlt)

end CollatzRS20
