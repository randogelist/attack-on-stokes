import CollatzDeltaOne.Monks.RozierLBH.Spine.Entropy

/-! One sufficiently large square of shortcut steps suffices at each start. -/
namespace CollatzDeltaOne.Monks.RozierLBH

open CollatzAP
set_option autoImplicit false

/-- A single local instance of the inequality forces a strict drop by k². -/
theorem square_descent {C : ℝ} {n k : ℕ} (hn : 1 < n) (hc : 0 ≤ C)
    (hk : 0 < k) (hbig : Real.log (n : ℝ) + 2*C < gap * (k : ℝ))
    (hb : Bound C n (k*k)) : ∃ t : ℕ, t ≤ k*k ∧ orbit t n < n := by
  by_contra hnone
  have h : ∀ i : ℕ, i ≤ k*k → n ≤ orbit i n := by
    intro i hi
    exact le_of_not_gt (fun hlt => hnone ⟨i, hi, hlt⟩)
  have hu := cost_of_no_drop hn (Nat.mul_pos hk hk) hb h
  have hp : (0 : ℝ) < k := by exact_mod_cast hk
  have ho : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn.le
  have ha : Real.log (n : ℝ) ≤ Real.log (n : ℝ) * (k : ℝ) := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left ho (Real.log_nonneg hn1)
  have hl : Real.log (k : ℝ) ≤ (k : ℝ) :=
    (Real.log_le_sub_one_of_pos hp).trans (by linarith)
  have hm := mul_le_mul_of_nonneg_left hl hc
  have hd := mul_lt_mul_of_pos_right hbig hp
  rw [Nat.cast_mul, Real.log_mul hp.ne' hp.ne'] at hu
  apply (not_lt_of_ge hu)
  calc
    _ ≤ Real.log (n : ℝ) * (k : ℝ) + (C * (k : ℝ) + C * (k : ℝ)) :=
      add_le_add ha (by rw [mul_add]; exact add_le_add hm hm)
    _ = (Real.log (n : ℝ) + 2*C) * (k : ℝ) := by ring
    _ < (gap * (k : ℝ)) * (k : ℝ) := hd
    _ = gap * ((k : ℝ) * (k : ℝ)) := mul_assoc _ _ _

/-- Every start above 1 has a finite strict descent under Rozier's hypothesis. -/
theorem descent (h : CX_LIT_LBH) (n : ℕ) (hn : 1 < n) :
    ∃ t : ℕ, orbit t n < n := by
  obtain ⟨C, hc, hbound⟩ := h
  obtain ⟨k, hk⟩ := exists_nat_gt ((Real.log (n : ℝ) + 2*C) / gap)
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn.le
  have hsum : 0 ≤ Real.log (n : ℝ) + 2*C :=
    add_nonneg (Real.log_nonneg hn1) (mul_nonneg (by norm_num) hc)
  have hp : (0 : ℝ) < k := (div_nonneg hsum gap_pos.le).trans_lt hk
  have hk0 : 0 < k := by exact_mod_cast hp
  have hbig : Real.log (n : ℝ) + 2*C < gap * (k : ℝ) := by
    rw [mul_comm gap]
    exact (div_lt_iff₀ gap_pos).mp hk
  have hne : (n, k*k) ≠ (1, 1) := by
    intro heq
    exact (ne_of_gt hn) (congrArg Prod.fst heq)
  have hb := hbound n (k*k) (by omega) (Nat.mul_pos hk0 hk0) hne
  obtain ⟨t, _, ht⟩ := square_descent hn hc hk0 hbig hb
  exact ⟨t, ht⟩

/-- Strong induction on the starting integer, using the shortcut orbit. -/
theorem shortcut (h : CX_LIT_LBH) : CollatzAP.Collatz := by
  intro n hn
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h1 : n = 1
    · exact ⟨0, h1⟩
    obtain ⟨t, ht⟩ := descent h n (by omega)
    exact terminates_of_meets (meets_orbit t n)
      (ih (orbit t n) ht (positive_orbit hn t))

end CollatzDeltaOne.Monks.RozierLBH
