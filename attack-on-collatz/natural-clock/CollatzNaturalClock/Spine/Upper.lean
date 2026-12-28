import CollatzNaturalClock.Spine.Ballot

namespace CollatzNaturalClock

set_option autoImplicit false
set_option maxHeartbeats 800000

private theorem upper_shift (a i : ℕ) :
    site (shortcut a) i = site a (i + 1) := by
  induction i with
  | zero => rfl
  | succ i ih => exact congrArg shortcut ih

/-- Two starts with identical parity histories agree modulo the cylinder length. -/
theorem parity_dvd {a b k : ℕ} (hab : a ≤ b)
    (he : ∀ i : ℕ, i < k → site a i % 2 = site b i % 2) :
    2 ^ k ∣ b - a := by
  induction k generalizing a b with
  | zero => simp
  | succ k ih =>
    have h₀ : a % 2 = b % 2 := he 0 (by omega)
    have h₁ : shortcut a ≤ shortcut b := by
      unfold shortcut
      rw [h₀]
      by_cases h : b % 2 = 0
      · simp only [if_pos h]
        omega
      · simp only [if_neg h]
        omega
    obtain ⟨d, hd⟩ := ih h₁ (by
      intro i hi
      rw [upper_shift a i, upper_shift b i]
      exact he (i + 1) (by omega))
    have hu : 2 * (shortcut b - shortcut a) = 2 ^ (k + 1) * d := by
      rw [hd, pow_succ]
      ring
    unfold shortcut at hu
    rw [h₀] at hu
    by_cases h : b % 2 = 0
    · simp only [if_pos h] at hu
      exact ⟨d, by omega⟩
    · simp only [if_neg h] at hu
      have hc : Nat.Coprime (2 ^ (k + 1)) 3 :=
        (show Nat.Coprime 2 3 by decide).pow_left _
      exact hc.dvd_of_dvd_mul_left ⟨d, by omega⟩

private theorem upper_separate {a b k : ℕ} (hab : a ≤ b)
    (hf : a / 2 ^ k = b / 2 ^ k)
    (he : ∀ i : ℕ, i < k → site a i % 2 = site b i % 2) : a = b := by
  have ha := Nat.mod_add_div a (2 ^ k)
  have hb := Nat.mod_add_div b (2 ^ k)
  rw [hf] at ha
  have hm := Nat.mod_lt b (show 0 < 2 ^ k by positivity)
  have hd := parity_dvd hab he
  by_contra hn
  have := Nat.le_of_dvd (show 0 < b - a by omega) hd
  omega

/-- Pascal recursion with an upper bound on the final number of odd inputs.
At the middle boundary the even branch uses binomial symmetry. -/
theorem ballot_card_le (k r : ℕ) (S : Finset ℕ) (f : ℕ → ℕ) (B : ℕ)
    (hr : 2 * r ≤ k)
    (hf : ∀ n ∈ S, f n < B)
    (hp : ∀ n ∈ S, Ballot n k)
    (ho : ∀ n ∈ S, oddCount n k ≤ r)
    (hi : ∀ a ∈ S, ∀ b ∈ S, f a = f b →
      (∀ i : ℕ, i < k → site a i % 2 = site b i % 2) → a = b) :
    S.card ≤ B * k.choose r := by
  classical
  induction k generalizing r S with
  | zero =>
    have : r = 0 := by omega
    subst r
    rw [Nat.choose_zero_right, mul_one, ← Finset.card_range B]
    refine Finset.card_le_card_of_injOn f ?_ ?_
    · intro a ha
      exact Finset.mem_range.mpr (hf a ha)
    · intro a ha b hb he
      exact hi a ha b hb he (by intros; omega)
  | succ k ih =>
    have hp' : ∀ n ∈ S, Ballot n k := by
      intro n hn i hi₀ hi₁
      exact hp n hn i hi₀ (by omega)
    have hstep : ∀ n ∈ S, oddCount n k + site n k % 2 ≤ r := by
      intro n hn
      exact ho n hn
    have splitLast : ∀ (T : Finset ℕ) (u : ℕ), T ⊆ S → 2 * u ≤ k →
        (∀ n ∈ T, oddCount n k ≤ u) →
        (∀ a ∈ T, ∀ b ∈ T, site a k % 2 = site b k % 2) →
        T.card ≤ B * k.choose u := by
      intro T u hT hu ht he
      refine ih u T hu (fun n hn => hf n (hT hn)) (fun n hn => hp' n (hT hn)) ht ?_
      intro a ha b hb hab hbits
      apply hi a (hT ha) b (hT hb) hab
      intro i hi'
      by_cases h : i = k
      · subst i
        exact he a ha b hb
      · exact hbits i (by omega)
    cases r with
    | zero =>
      rw [Nat.choose_zero_right, ← Nat.choose_zero_right k]
      refine splitLast S 0 (by intro n hn; exact hn) (by omega) ?_ ?_
      · intro a ha
        have := hstep a ha
        omega
      · intro a ha b hb
        have ha' := hstep a ha
        have hb' := hstep b hb
        omega
    | succ r =>
      let P : ℕ → Prop := fun n => site n k % 2 = 0
      have hodd : (S.filter (fun n => ¬ P n)).card ≤ B * k.choose r := by
        refine splitLast (S.filter (fun n => ¬ P n)) r (Finset.filter_subset _ _) (by omega) ?_ ?_
        · intro n hn
          obtain ⟨hs, hz⟩ := Finset.mem_filter.mp hn
          have := hstep n hs
          unfold P at hz
          omega
        · intro a ha b hb
          have ha' := (Finset.mem_filter.mp ha).2
          have hb' := (Finset.mem_filter.mp hb).2
          unfold P at ha' hb'
          omega
      have heven : (S.filter P).card ≤ B * k.choose (r + 1) := by
        have hz : ∀ a ∈ S.filter P, ∀ b ∈ S.filter P, site a k % 2 = site b k % 2 := by
          intro a ha b hb
          exact Eq.trans (Finset.mem_filter.mp ha).2 (Eq.symm (Finset.mem_filter.mp hb).2)
        by_cases h : 2 * (r + 1) ≤ k
        · refine splitLast (S.filter P) (r + 1) (Finset.filter_subset _ _) h ?_ hz
          intro n hn
          have := hstep n (Finset.mem_filter.mp hn).1
          omega
        · rw [Nat.choose_symm_of_eq_add (show k = (r + 1) + r by omega)]
          refine splitLast (S.filter P) r (Finset.filter_subset _ _) (by omega) ?_ hz
          intro n hn
          have := hp' n (Finset.mem_filter.mp hn).1 k (by omega) le_rfl
          omega
      rw [← Finset.card_filter_add_card_filter_not (s := S) P, Nat.choose_succ_succ,
        mul_add, add_comm (B * k.choose r)]
      exact Nat.add_le_add heven hodd

/-- An elementary squared Wallis bound, requiring no real asymptotics. -/
theorem central_square_le (m : ℕ) :
    (m + 1) * (Nat.centralBinom m) ^ 2 ≤ (4 ^ m) ^ 2 := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h : (m + 1 + 1) * (2 * (2 * m + 1)) ^ 2 ≤
        (m + 1) ^ 2 * 16 * (m + 1) := by
      calc
        _ ≤ (m + 1 + 1) * (2 * (2 * m + 1)) ^ 2 + (12 * m + 8) :=
          Nat.le_add_right _ _
        _ = _ := by ring
    refine Nat.le_of_mul_le_mul_left ?_ (show 0 < (m + 1) ^ 2 by positivity)
    calc
      _ = (m + 1 + 1) * ((m + 1) * Nat.centralBinom (m + 1)) ^ 2 := by ring
      _ = (m + 1 + 1) * (2 * (2 * m + 1)) ^ 2 * Nat.centralBinom m ^ 2 := by
        rw [Nat.succ_mul_centralBinom_succ]
        ring
      _ ≤ (m + 1) ^ 2 * 16 * (m + 1) * Nat.centralBinom m ^ 2 :=
        Nat.mul_le_mul_right _ h
      _ = (m + 1) ^ 2 * 16 * ((m + 1) * Nat.centralBinom m ^ 2) := by ring
      _ ≤ (m + 1) ^ 2 * 16 * (4 ^ m) ^ 2 := Nat.mul_le_mul_left _ ih
      _ = _ := by rw [pow_succ (4 : ℕ) m]; ring

/-- The selected shell fits into at most eight dyadic blocks of length
2^(2m) for m = floor((L N - 1)/2). -/
theorem selected_card_upper (N m : ℕ)
    (hlo : 2 * 2 ^ (2 * m) ≤ N) (hhi : N < 8 * 2 ^ (2 * m)) :
    count N ≤ 8 * Nat.centralBinom m := by
  have hp : ∀ n ∈ selected N, Ballot n (2 * m) := by
    intro n hn
    obtain ⟨⟨_, hs⟩, hg⟩ := mem_selected.mp hn
    exact good_ballot hg (by omega)
  rw [Nat.centralBinom_eq_two_mul_choose]
  refine ballot_card_le (2 * m) m (selected N) (fun n => n / 2 ^ (2 * m)) 8
    le_rfl ?_ hp ?_ ?_
  · intro n hn
    apply (Nat.div_lt_iff_lt_mul (show 0 < 2 ^ (2 * m) by positivity)).mpr
    exact lt_trans (mem_selected.mp hn).1.1 hhi
  · intro n hn
    by_cases h : m = 0
    · subst m
      simp [oddCount]
    have := hp n hn (2 * m) (by omega) le_rfl
    omega
  · intro a _ b _ he hbits
    rcases le_total a b with h | h
    · exact upper_separate h he hbits
    · exact (upper_separate h he.symm (fun i hi => (hbits i hi).symm)).symm

theorem upper_explicit (N : ℕ) (hN : 2 ≤ N) :
    L N * count N ^ 2 ≤ 32 * N ^ 2 := by
  let m := (L N - 1) / 2
  have hL : 1 ≤ L N := Nat.le_log_of_pow_le (by decide : 1 < 2) (by simpa using hN)
  have ha : 2 * m + 1 ≤ L N := by unfold m; omega
  have hb : L N ≤ 2 * (m + 1) := by unfold m; omega
  have hlo : 2 * 2 ^ (2 * m) ≤ N := by
    calc
      _ = 2 ^ (2 * m + 1) := by rw [pow_succ, mul_comm]
      _ ≤ 2 ^ L N := Nat.pow_le_pow_right (by decide) ha
      _ ≤ N := Nat.pow_log_le_self _ (by omega)
  have hhi : N < 8 * 2 ^ (2 * m) := by
    calc
      N < 2 ^ (L N + 1) := Nat.lt_pow_succ_log_self (by decide : 1 < 2) N
      _ ≤ 2 ^ (2 * m + 3) := Nat.pow_le_pow_right (by decide) (by omega)
      _ = 8 * 2 ^ (2 * m) := by rw [pow_add, show (2 : ℕ) ^ 3 = 8 by decide, mul_comm]
  have hc := selected_card_upper N m hlo hhi
  calc
    _ ≤ 2 * (m + 1) * (8 * Nat.centralBinom m) ^ 2 :=
      Nat.mul_le_mul hb (Nat.pow_le_pow_left hc _)
    _ = 128 * ((m + 1) * Nat.centralBinom m ^ 2) := by ring
    _ ≤ 128 * (4 ^ m) ^ 2 := Nat.mul_le_mul_left _ (central_square_le m)
    _ = 32 * (2 * 2 ^ (2 * m)) ^ 2 := by
      rw [pow_mul (2 : ℕ) 2 m, show (2 : ℕ) ^ 2 = 4 by decide]
      ring
    _ ≤ 32 * N ^ 2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hlo _)

end CollatzNaturalClock
