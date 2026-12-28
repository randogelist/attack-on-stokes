import RoyalCourtWOB.PrimeReal.Spine.BX32
import RoyalCourtWOB.PrimeReal.Spine.Lattice

/-! The denominator part of (52) excludes a persistent rational residual.
The finite lists of BX36 have a uniform bound without an infinite
rearrangement of the series. -/
namespace RoyalCourtWOB.PrimeReal

set_option autoImplicit false
noncomputable section

def Fast (b : ℕ → ℚ) (L : ℕ → ℕ) : Prop :=
  ∀ n : ℕ, (L n : ℝ) * (b (n+1) : ℝ) * (2 : ℝ) ^ (n + 4) ≤ 1

def approxSum (b : ℕ → ℚ) (l : Terms) (n : ℕ) : ℝ :=
  ∑ i ∈ Finset.range n, (coeff l i : ℝ) * (b i : ℝ)

def front (b : ℕ → ℚ) (A : Set ℕ) (n : ℕ) : ℝ :=
  ∑ i ∈ Finset.range n, (digit A i : ℝ) * (b i : ℝ)

variable {b : ℕ → ℚ} {L : ℕ → ℕ}

theorem MarkerGap.decompose (h : MarkerGap b) (A : Set ℕ) (n : ℕ) :
    z b A = front b A n + MarkerGap.rest b A n := by
  induction n with
  | zero => simp [front, MarkerGap.rest, z]
  | succ n ih =>
    rw [ih, h.rest_step A n]
    simp only [front, Finset.sum_range_succ, add_assoc]

theorem MarkerGap.front_error (h : MarkerGap b) (A : Set ℕ) (n : ℕ) :
    |z b A - front b A (n+1)| ≤ 2 * (b (n+1) : ℝ) := by
  rw [h.decompose A (n+1), add_sub_cancel_left, abs_of_nonneg (h.rest_bounds A n).1,
    h.rest_step A (n+1)]
  have he := (h.rest_bounds A (n+1)).2
  have hp := h.pos_real (n+1)
  by_cases ha : n+1 ∈ A
  · rw [digit_mem ha, Rat.cast_one, one_mul]
    linarith only [he, hp]
  · rw [digit_notMem ha, Rat.cast_zero, zero_mul]
    linarith only [he, hp]

theorem approxSum_cons (b : ℕ → ℚ) (a : ℚ × Set ℕ) (l : Terms) (n : ℕ) :
    approxSum b (a :: l) n =
      (a.1 : ℝ) * front b a.2 n + approxSum b l n := by
  unfold approxSum front
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [coeff, Rat.cast_add, Rat.cast_mul]
  ring

theorem MarkerGap.term_error (h : MarkerGap b) (l : Terms) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ n : ℕ,
      |eval (z b) l - approxSum b l (n+1)| ≤ M * (b (n+1) : ℝ) := by
  induction l with
  | nil => exact ⟨0, le_rfl, by simp [eval, approxSum, coeff]⟩
  | cons a l ih =>
    obtain ⟨M, hM, hm⟩ := ih
    refine ⟨|(a.1 : ℝ)| * 2 + M, by positivity, ?_⟩
    intro n
    rw [eval, approxSum_cons]
    have hx := mul_le_mul_of_nonneg_left (h.front_error a.2 n) (abs_nonneg (a.1 : ℝ))
    have he : (a.1 : ℝ) * z b a.2 + eval (z b) l -
        ((a.1 : ℝ) * front b a.2 (n+1) + approxSum b l (n+1)) =
        (a.1 : ℝ) * (z b a.2 - front b a.2 (n+1)) +
        (eval (z b) l - approxSum b l (n+1)) := by ring
    rw [he]
    refine le_trans (abs_add_le _ _) ?_
    rw [abs_mul]
    linarith only [hx, hm n]

private theorem pow_lower (n : ℕ) : (n : ℝ) + 1 ≤ (2 : ℝ) ^ (n+4) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [show n.succ + 4 = n + 4 + 1 by omega, pow_succ, Nat.cast_succ]
    linarith only [ih, show 0 ≤ (n : ℝ) by positivity]

theorem MarkerGap.separated (h : MarkerGap b) (hc : Clears b L) (hs : Fast b L) :
    Separated (z b) := by
  intro l q he
  obtain ⟨d,hd,hk⟩ := prefix_lattice hc l q
  obtain ⟨M,hM,hm⟩ := h.term_error l
  obtain ⟨N,hN⟩ := exists_nat_gt ((d : ℝ) * M)
  have heq : ∀ n ≥ N, (q : ℝ) = approxSum b l (n+1) := by
    intro n hn
    obtain ⟨k,hkn⟩ := hk n
    change (d : ℝ) * (L n : ℝ) * ((q : ℝ) - approxSum b l (n+1)) = (k : ℝ) at hkn
    have hl := (hc n).1
    have hpos : 0 < (d : ℝ) * (L n : ℝ) := by positivity
    have hp : 0 < (L n : ℝ) * (b (n+1) : ℝ) :=
      mul_pos (by exact_mod_cast hl) (h.pos_real _)
    have hlt : (d : ℝ) * M < (2 : ℝ)^(n+4) := by
      have hle : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith only [hN, hle, pow_lower n]
    have hklt : |(k : ℝ)| < 1 := by
      rw [← hkn, abs_mul, abs_of_pos hpos, ← he]
      calc
        _ ≤ (d : ℝ) * (L n : ℝ) * (M * (b (n+1) : ℝ)) :=
          mul_le_mul_of_nonneg_left (hm n) hpos.le
        _ = (L n : ℝ) * (b (n+1) : ℝ) * ((d : ℝ) * M) := by ring
        _ < (L n : ℝ) * (b (n+1) : ℝ) * (2 : ℝ)^(n+4) :=
          mul_lt_mul_of_pos_left hlt hp
        _ ≤ 1 := hs n
    obtain ⟨hk₁,hk₂⟩ := abs_lt.mp hklt
    have hlk : (-1 : ℤ) < k := by exact_mod_cast hk₁
    have huk : k < (1 : ℤ) := by exact_mod_cast hk₂
    have hzero : k = 0 := by omega
    rw [hzero, Int.cast_zero] at hkn
    exact sub_eq_zero.mp ((mul_eq_zero.mp hkn).resolve_left hpos.ne')
  refine ⟨N+1, ?_⟩
  intro n hn
  have hprev : (q : ℝ) = approxSum b l n := by
    simpa [Nat.sub_add_cancel (show 1 ≤ n by omega)] using heq (n-1) (by omega)
  have hstep := heq n (by omega)
  unfold approxSum at hprev hstep
  rw [Finset.sum_range_succ, ← hprev] at hstep
  have hzero : (coeff l n : ℝ) * (b n : ℝ) = 0 := by linarith only [hstep]
  have hz : (coeff l n : ℝ) = 0 :=
    (mul_eq_zero.mp hzero).resolve_right (h.pos_real n).ne'
  exact_mod_cast hz

theorem BX36_series (h : MarkerGap b) (hs : Fast b (commonDen b)) :
    Separated (z b) :=
  h.separated (commonDen_clears b) hs

end
end RoyalCourtWOB.PrimeReal
