import CollatzNaturalClock.main

namespace CollatzNaturalClock.BX106b

set_option autoImplicit false
set_option maxHeartbeats 1000000

/-- Two consecutive small centered representatives forbid a carry.
    q is the ternary modulus and c is the number of ones in this pair. -/
theorem no_carry {x y m q c : ℤ} (hq : 0 < q) (hc : 0 ≤ c) (hu : c ≤ 9)
    (hx : 14 * |x| < q) (hy : 14 * |y| < q)
    (he : 4*y = c*x + m*q) : m = 0 := by
  have he' : m*q = 4*y - c*x := by linarith
  have ht : |m| * q ≤ 4 * |y| + 9 * |x| := by
    calc
      _ = |m*q| := by rw [abs_mul,abs_of_pos hq]
      _ ≤ |4*y| + |c*x| := by
        rw [he',sub_eq_add_neg]
        simpa only [abs_neg] using abs_add_le (4*y) (-(c*x))
      _ ≤ _ := by
        rw [abs_mul,abs_mul,abs_of_nonneg hc,abs_of_pos (by decide : (0:ℤ)<4)]
        exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hu (abs_nonneg _))
  by_contra h
  have hh : (1:ℤ) ≤ |m| := by
    have := abs_pos.mpr h
    omega
  have := mul_le_mul_of_nonneg_right hh hq.le
  linarith

/-- Count a change of carry at either endpoint, with one endpoint
    outside the scan. Each internal large phase is charged at most twice. -/
theorem count_carries (n : ℕ) (large carry : ℕ → ℕ)
    (h : ∀ i < n, carry i ≤ large i + large (i+1)) (hn : large n ≤ 1) :
    (∑ i ∈ Finset.range n, carry i) ≤ 2*(∑ i ∈ Finset.range n, large i) + 1 := by
  have hs : (∑ i ∈ Finset.range n, large (i+1)) + large 0 =
      (∑ i ∈ Finset.range n, large i) + large n := by
    clear h hn
    induction n with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      omega
  have hsum := Finset.sum_le_sum (s := Finset.range n)
    (fun i hi => h i (Finset.mem_range.mp hi))
  rw [Finset.sum_add_distrib] at hsum
  omega

noncomputable section

def β : ℝ := 1 / 1048576

def phase (r : ℕ) : ℝ := β * Real.log (r:ℝ)^2

/-- Quantitative input still needed from the sparse-carry argument.
    A maximal remaining term need only be selected at one shorter length.
    The two scalar inequalities keep all thresholds symbolic. -/
structure Descent (f : ℕ → ℝ) (R : ℕ) : Prop where
  start : 1 ≤ R
  initial : ∀ r : ℕ, r ≤ R → f r ≤ 1
  large : ∀ r : ℕ, R < r → 6 ≤ Real.exp (10*β*Real.log (r:ℝ))
  rare : ∀ r : ℕ, R < r →
    2 * Real.exp (-(r:ℝ)/1000) * Real.exp (phase r) ≤ 1/2
  split : ∀ r : ℕ, R < r → ∃ s : ℕ, s < r ∧
    Real.log (r:ℝ) ≤ Real.log (s:ℝ) + 3 ∧
    f r ≤ 3 * Real.exp (-16*β*Real.log (r:ℝ)) * f s +
      2 * Real.exp (-(r:ℝ)/1000)

private theorem phase_nonneg (r : ℕ) : 0 ≤ phase r := by
  unfold phase β
  positivity

private theorem contract {r s : ℕ} (hr : 1 ≤ r)
    (hs : Real.log (r:ℝ) ≤ Real.log (s:ℝ)+3)
    (hl : 6 ≤ Real.exp (10*β*Real.log (r:ℝ))) :
    3 * Real.exp (-16*β*Real.log (r:ℝ)) * Real.exp (phase r) ≤
      (1/2:ℝ) * Real.exp (phase s) := by
  have hn := Real.log_nonneg (show (1:ℝ) ≤ r by exact_mod_cast hr)
  have he : Real.log (r:ℝ)^2 ≤ Real.log (s:ℝ)^2 + 6*Real.log (r:ℝ) := by
    by_cases h : Real.log (r:ℝ) ≤ 3
    · linarith only [sq_nonneg (Real.log (s:ℝ)), hn, mul_le_mul_of_nonneg_right h hn]
    · have hm := mul_self_le_mul_self (show 0 ≤ Real.log (r:ℝ)-3 by linarith)
        (show Real.log (r:ℝ)-3 ≤ Real.log (s:ℝ) by linarith)
      linarith only [hm]
  have hb := mul_le_mul_of_nonneg_left he (show 0 ≤ β by unfold β; norm_num)
  refine le_of_mul_le_mul_right ?_ (Real.exp_pos (10*β*Real.log (r:ℝ)))
  calc
    _ = 3 * Real.exp (-16*β*Real.log (r:ℝ) + phase r + 10*β*Real.log (r:ℝ)) := by
      rw [Real.exp_add,Real.exp_add]; ring
    _ ≤ 3 * Real.exp (phase s) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      apply Real.exp_le_exp.mpr
      unfold phase
      linarith only [hb]
    _ = 1/2 * Real.exp (phase s) * 6 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hl (by positivity)

theorem nc5_weighted {f : ℕ → ℝ} {R : ℕ} (h : Descent f R) (r : ℕ) :
    f r * Real.exp (phase r) ≤ Real.exp (phase R) := by
  refine Nat.strongRecOn (motive := fun j => f j * Real.exp (phase j) ≤ Real.exp (phase R)) r ?_
  intro r ih
  by_cases hr : r ≤ R
  · have he : phase r ≤ phase R := by
      by_cases hz : r = 0
      · rw [hz,phase,Nat.cast_zero,Real.log_zero,zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero]
        exact phase_nonneg R
      have hn := Real.log_nonneg (show (1:ℝ) ≤ r by exact_mod_cast (show 1 ≤ r by omega))
      have hm := Real.log_le_log (by exact_mod_cast (by omega : 0 < r) : 0 < (r:ℝ))
        (show (r:ℝ) ≤ R by exact_mod_cast hr)
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hn hm 2)
        (by unfold β; norm_num)
    exact (mul_le_of_le_one_left (Real.exp_pos _).le (h.initial r hr)).trans
      (Real.exp_le_exp.mpr he)
  · have hr' : R < r := by omega
    obtain ⟨s,hlt,hs,hh⟩ := h.split r hr'
    let A := 3 * Real.exp (-16*β*Real.log (r:ℝ))
    have hc : A * Real.exp (phase r) ≤ 1/2 * Real.exp (phase s) :=
      contract (by omega) hs (h.large r hr')
    have hi := ih s hlt
    have ha : A * f s * Real.exp (phase r) ≤ 1/2 * Real.exp (phase R) := by
      by_cases hf : 0 ≤ f s
      · linarith only [mul_le_mul_of_nonneg_right hc hf,hi]
      · have ha₀ : 0 ≤ A := by unfold A; positivity
        have hg := mul_nonpos_of_nonneg_of_nonpos ha₀ (le_of_not_ge hf)
        exact (mul_nonpos_of_nonpos_of_nonneg hg (Real.exp_pos _).le).trans (by positivity)
    have hR : 1 ≤ Real.exp (phase R) := by
      simpa only [Real.exp_zero] using Real.exp_le_exp.mpr (phase_nonneg R)
    unfold A at ha
    linarith only [mul_le_mul_of_nonneg_right hh (Real.exp_pos (phase r)).le,ha,h.rare r hr',hR]

theorem nc5 {f : ℕ → ℝ} {R : ℕ} (h : Descent f R) (r : ℕ) :
    f r ≤ Real.exp (phase R - phase r) := by
  rw [Real.exp_sub, le_div_iff₀ (Real.exp_pos _)]
  exact nc5_weighted h r

end
end CollatzNaturalClock.BX106b
