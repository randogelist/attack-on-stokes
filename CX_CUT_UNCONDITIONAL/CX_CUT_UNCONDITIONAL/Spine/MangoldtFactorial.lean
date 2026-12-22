import UniversalRows

/-! The factorial identity and a uniform elementary bound for the Mangoldt sum. -/
set_option autoImplicit false
noncomputable section
namespace CutConstruction
open Finset ArithmeticFunction

private theorem multiples_card (n d : ℕ) (hd : 0 < d) :
    ((Ioc 0 n).filter (fun j => d ∣ j)).card = n / d := by
  have eq : (Ioc 0 (n / d)).card = ((Ioc 0 n).filter (fun j => d ∣ j)).card := by
    refine Finset.card_bij (fun q _ => q * d) ?_ ?_ ?_
    · intro q hq
      obtain ⟨l,u⟩ := Finset.mem_Ioc.mp hq
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_Ioc.mpr ⟨Nat.mul_pos l hd, (Nat.le_div_iff_mul_le hd).mp u⟩,
          dvd_mul_left d q⟩
    · intro q _ r _ e
      exact Nat.eq_of_mul_eq_mul_right hd e
    · intro j hj
      obtain ⟨hj, dvd⟩ := Finset.mem_filter.mp hj
      obtain ⟨l,u⟩ := Finset.mem_Ioc.mp hj
      have e := Nat.div_mul_cancel dvd
      refine ⟨j / d, Finset.mem_Ioc.mpr ⟨?_, (Nat.le_div_iff_mul_le hd).mpr (e.le.trans u)⟩, e⟩
      exact Nat.div_pos (Nat.le_of_dvd l dvd) hd
  simpa only [Nat.card_Ioc, Nat.sub_zero] using eq.symm

private theorem sum_log_Ioc (n : ℕ) :
    Real.log (n.factorial : ℝ) = ∑ j ∈ Ioc 0 n, Real.log (j : ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h : (n.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
    rw [Nat.factorial_succ, Nat.cast_mul, Real.log_mul (by positivity) h,
      ih, Finset.sum_Ioc_succ_top (Nat.zero_le n), add_comm]

/-- The upper summation bound can be enlarged to compare three factorials on one interval. -/
theorem log_factorial_mangoldt (n N : ℕ) (hn : n ≤ N) :
    Real.log (n.factorial : ℝ) =
      ∑ d ∈ Ioc 0 N, ((n / d : ℕ) : ℝ) * Λ d := by
  have inner (j : ℕ) (hj : j ∈ Ioc 0 n) :
      Real.log (j : ℝ) = ∑ d ∈ Ioc 0 N, if d ∣ j then Λ d else 0 := by
    obtain ⟨l,u⟩ := Finset.mem_Ioc.mp hj
    have eq : (Ioc 0 N).filter (fun d => d ∣ j) = j.divisors := by
      ext d
      constructor
      · intro hd
        exact Nat.mem_divisors.mpr ⟨(Finset.mem_filter.mp hd).2, l.ne'⟩
      · intro hd
        exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr
          ⟨Nat.pos_of_mem_divisors hd, (Nat.divisor_le hd).trans (u.trans hn)⟩,
          Nat.dvd_of_mem_divisors hd⟩
    rw [← Finset.sum_filter, eq, vonMangoldt_sum]
  rw [sum_log_Ioc, Finset.sum_congr rfl inner, Finset.sum_comm]
  refine Finset.sum_congr rfl ?_
  intro d hd
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
    multiples_card n d (Finset.mem_Ioc.mp hd).1]

private theorem log_choose_factorials (a b : ℕ) :
    Real.log ((a+b).choose b : ℝ) = Real.log ((a+b).factorial : ℝ) -
      Real.log (a.factorial : ℝ) - Real.log (b.factorial : ℝ) := by
  have hc : ((a+b).choose b : ℝ) ≠ 0 := by
    exact_mod_cast Nat.choose_ne_zero (Nat.le_add_left b a)
  have ha : (a.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero a
  have hb : (b.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero b
  rw [← Nat.add_choose_mul_factorial_mul_factorial a b, Nat.cast_mul, Nat.cast_mul,
    Real.log_mul (mul_ne_zero hc ha) hb, Real.log_mul hc ha]
  ring

private theorem mangoldt_upper_half (a b : ℕ) (hab : a ≤ b) :
    (∑ d ∈ Ioc b (a+b), Λ d) ≤ Real.log ((a+b).choose b : ℝ) := by
  let f := fun d : ℕ =>
    ((((a+b) / d : ℕ) : ℝ) - ((a / d : ℕ) : ℝ) - ((b / d : ℕ) : ℝ)) * Λ d
  have eq : Real.log ((a+b).choose b : ℝ) = ∑ d ∈ Ioc 0 (a+b), f d := by
    rw [log_choose_factorials,
        log_factorial_mangoldt (a+b) (a+b) le_rfl,
        log_factorial_mangoldt a (a+b) (Nat.le_add_right a b),
        log_factorial_mangoldt b (a+b) (Nat.le_add_left b a)]
    simp only [f, sub_mul, Finset.sum_sub_distrib]
  have low : 0 ≤ ∑ d ∈ Ioc 0 b, f d := by
    refine Finset.sum_nonneg ?_
    intro d hd
    have pos := (Finset.mem_Ioc.mp hd).1
    have h : ((a / d : ℕ) : ℝ) + ((b / d : ℕ) : ℝ) ≤ (((a+b) / d : ℕ) : ℝ) := by
      have h' : a / d + b / d ≤ (a+b) / d := by
        apply (Nat.le_div_iff_mul_le pos).mpr
        rw [Nat.add_mul]
        exact Nat.add_le_add (Nat.div_mul_le_self a d) (Nat.div_mul_le_self b d)
      exact_mod_cast h'
    exact mul_nonneg (by linarith only [h]) vonMangoldt_nonneg
  have high : (∑ d ∈ Ioc b (a+b), Λ d) ≤ ∑ d ∈ Ioc b (a+b), f d := by
    refine Finset.sum_le_sum ?_
    intro d hd
    obtain ⟨l,u⟩ := Finset.mem_Ioc.mp hd
    have h : 1 ≤ (a+b) / d :=
      (Nat.le_div_iff_mul_le (Nat.zero_lt_of_lt l)).mpr (by simpa using u)
    have h' : (1 : ℝ) ≤ (((a+b) / d : ℕ) : ℝ) := by exact_mod_cast h
    simp only [f, Nat.div_eq_of_lt (hab.trans_lt l), Nat.div_eq_of_lt l, Nat.cast_zero, sub_zero]
    exact le_mul_of_one_le_left vonMangoldt_nonneg h'
  rw [eq, ← Finset.sum_Ioc_consecutive f (Nat.zero_le b) (Nat.le_add_left b a)]
  exact high.trans (le_add_of_nonneg_left low)

private theorem choose_log_half (a b : ℕ) (ha : 0 < a) (hb : b ≤ a+1) :
    Real.log ((a+b).choose b : ℝ) ≤ 7/5 * (a : ℝ) := by
  have bn : (a+b).choose b ≤ 2^(a+a) := by
    have h := Nat.choose_succ_le_two_pow (a+b-1) b
    rw [Nat.sub_add_cancel (by omega : 1 ≤ a+b)] at h
    exact h.trans (Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (by omega))
  have pos : (0 : ℝ) < ((a+b).choose b : ℝ) := by
    exact_mod_cast Nat.choose_pos (Nat.le_add_left b a)
  have bound : ((a+b).choose b : ℝ) ≤ (2 : ℝ)^(a+a) := by exact_mod_cast bn
  refine (Real.log_le_log pos bound).trans ?_
  rw [Real.log_pow, Nat.cast_add]
  have h2 : Real.log 2 ≤ 7/10 := by linarith only [Real.log_two_lt_d9]
  linarith only [mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg a : (0:ℝ) ≤ a)]

theorem mangoldt_sum_bound (n : ℕ) :
    (∑ d ∈ Ioc 0 n, Λ d) ≤ 7/5 * (n : ℝ) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n ≤ 1
    · interval_cases n
      · simp
      · rw [show Ioc 0 (1:ℕ) = {1} by decide, Finset.sum_singleton, vonMangoldt_apply_one]
        norm_num
    let a := n / 2
    let b := n - a
    have eq : a + b = n := by omega
    have prev := ih b (by omega)
    have tail := (mangoldt_upper_half a b (by omega)).trans
      (choose_log_half a b (by omega) (by omega))
    rw [← eq, ← Finset.sum_Ioc_consecutive _ (Nat.zero_le b) (Nat.le_add_left b a), Nat.cast_add]
    linarith only [prev, tail]

end CutConstruction
end
