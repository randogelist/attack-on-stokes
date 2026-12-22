import URHStrong.Spine.Arithmetic

/-! The two polynomial factors and the lower bound for their reflections. -/
set_option autoImplicit false
noncomputable section

namespace URHStrong
open Polynomial

namespace BlockProof

/-- Shift the Chebyshev recurrence from [-1,1] to [0,1/2]. -/
def cp : ℕ → ℝ[X]
  | 0 => 1
  | 1 => C 4 * X - C 1
  | n+2 => (C 8 * X - C 2) * cp (n+1) - cp n

private theorem lin_deg (a b : ℝ) :
    (C a * X - C b : ℝ[X]).natDegree ≤ 1 := by
  apply (natDegree_sub_le _ _).trans
  refine max_le ?_ (by simp)
  exact (natDegree_mul_le (p := C a) (q := X)).trans (by simp)

theorem cp_deg (n : ℕ) : (cp n).natDegree ≤ n := by
  induction n using Nat.twoStepInduction with
  | zero => simp [cp]
  | one => exact lin_deg 4 1
  | more n h₀ h₁ =>
    rw [cp]
    apply (natDegree_sub_le _ _).trans
    exact max_le ((natDegree_mul_le_of_le (lin_deg 8 2) h₁).trans (by omega)) (by omega)

theorem cp_eval (n : ℕ) (x : ℚ) :
    (cp n).eval (x : ℝ) = (cheb n (4*x-1) : ℝ) := by
  induction n using Nat.twoStepInduction with
  | zero => simp [cp, cheb]
  | one => simp [cp, cheb]
  | more n h₀ h₁ =>
    rw [cp, cheb]
    simp only [eval_sub, eval_mul, eval_C, eval_X, h₁, h₀]
    push_cast
    ring

private theorem cp_cos (n : ℕ) (x θ : ℝ) (he : Real.cos θ = 4*x-1) :
    (cp n).eval x = Real.cos ((n : ℝ)*θ) := by
  induction n using Nat.twoStepInduction with
  | zero => simp [cp]
  | one => simp [cp, he]
  | more n h₀ h₁ =>
    rw [cp]
    simp only [eval_sub, eval_mul, eval_C, eval_X, h₁, h₀]
    have hcos : 2 * Real.cos θ * Real.cos (((n+1 : ℕ) : ℝ)*θ) =
        Real.cos (((n+2 : ℕ) : ℝ)*θ) + Real.cos ((n : ℝ)*θ) := by
      have e₁ : (((n+2 : ℕ) : ℝ)*θ) = ((n+1 : ℕ) : ℝ)*θ + θ := by push_cast; ring
      have e₂ : (n : ℝ)*θ = ((n+1 : ℕ) : ℝ)*θ - θ := by push_cast; ring
      rw [e₁, e₂, Real.cos_add, Real.cos_sub]
      ring
    have hs : 8*x - 2 = 2 * Real.cos θ := by rw [he]; ring
    rw [hs, hcos, add_sub_cancel_right]

private theorem cp_abs (n : ℕ) (x : ℝ) (hx : x ∈ Set.Icc (0:ℝ) (1/2)) :
    |(cp n).eval x| ≤ 1 := by
  have he := Real.cos_arccos (show -1 ≤ 4*x-1 by linarith [hx.1])
    (show 4*x-1 ≤ 1 by linarith [hx.2])
  rw [cp_cos n x _ he]
  exact abs_le.mpr ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩

private def rev (n : ℕ) (x : ℝ) : ℝ := ((cp n).reflect n).eval x

private theorem rev_zero (x : ℝ) : rev 0 x = 1 := by
  simp [rev, cp, reflect_one]

private theorem reflect_lin (a b : ℝ) :
    (C a * X - C b : ℝ[X]).reflect 1 = C a - C b * X := by
  rw [reflect_sub, reflect_C_mul, reflect_one_X, reflect_C, pow_one, mul_one]

private theorem rev_one (x : ℝ) : rev 1 x = 4 - x := by
  rw [rev, cp, reflect_lin]
  simp only [eval_sub, eval_mul, eval_C, eval_X, one_mul]

private theorem rev_step (n : ℕ) (x : ℝ) :
    rev (n+2) x = (8 - 2*x)*rev (n+1) x - x^2*rev n x := by
  have e₁ : ((C 8 * X - C 2) * cp (n+1)).reflect (n+2) =
      (C 8 - C 2 * X) * (cp (n+1)).reflect (n+1) := by
    rw [show n+2 = 1+(n+1) by omega,
      reflect_mul _ _ (lin_deg 8 2) (cp_deg (n+1)), reflect_lin]
  have e₂ : (cp n).reflect (n+2) = X^2 * (cp n).reflect n := by
    have e := reflect_mul (1 : ℝ[X]) (cp n) (show (1 : ℝ[X]).natDegree ≤ 2 by simp) (cp_deg n)
    rw [one_mul, reflect_one, Nat.add_comm 2 n] at e
    exact e
  unfold rev
  rw [cp, reflect_sub, e₁, e₂]
  simp only [eval_sub, eval_mul, eval_C, eval_X, eval_pow]

/-- At the endpoint the reflected polynomial gives the advertised gain. -/
private theorem rev_half (n : ℕ) : rev n (1/2) = (cheb n 7 : ℝ) / 2^n := by
  induction n using Nat.twoStepInduction with
  | zero => norm_num [rev_zero, cheb]
  | one => norm_num [rev_one, cheb]
  | more n h₀ h₁ =>
    rw [rev_step, h₁, h₀, cheb]
    push_cast
    rw [pow_succ (2 : ℝ) n, pow_add (2 : ℝ) n 2]
    field_simp
    <;> ring

private theorem rev_pos_inc (n : ℕ) :
    0 < rev n (1/2) ∧ rev n (1/2) ≤ rev (n+1) (1/2) := by
  induction n with
  | zero => norm_num [rev_zero, rev_one]
  | succ n ih =>
    refine ⟨ih.1.trans_le ih.2, ?_⟩
    rw [rev_step]
    linarith only [ih.1, ih.2]

private theorem rev_min (n : ℕ) (x : ℝ) (hx : x ∈ Set.Icc (0:ℝ) (1/2)) :
    rev n (1/2) ≤ rev n x ∧
      rev n x - rev n (1/2) ≤ rev (n+1) x - rev (n+1) (1/2) := by
  induction n with
  | zero =>
    constructor
    · simp [rev_zero]
    · change rev 0 x - rev 0 (1/2) ≤ rev 1 x - rev 1 (1/2)
      simp only [rev_zero, rev_one]
      linarith only [hx.2]
  | succ n ih =>
    have hn : rev (n+1) (1/2) ≤ rev (n+1) x := by linarith only [ih.1, ih.2]
    have hp := (rev_pos_inc n).1.trans_le ih.1
    have hq := (rev_pos_inc (n+1)).1.trans_le hn
    have hs : 0 ≤ 1/4 - x^2 := by
      apply sub_nonneg.mpr
      exact (pow_le_pow_left₀ hx.1 hx.2 2).trans_eq (by norm_num)
    have ht : 0 ≤ 1 - 2*x := by linarith only [hx.2]
    refine ⟨hn, ?_⟩
    rw [rev_step n x, rev_step n (1/2)]
    linarith only [ih.1, ih.2, mul_nonneg hs hp.le, mul_nonneg ht hq.le]

def factor (mode : Bool) (h : ℕ) : ℝ[X] :=
  if mode then cp h else X^h

theorem factor_deg (mode : Bool) (h : ℕ) : (factor mode h).natDegree ≤ h := by
  cases mode
  · simp [factor]
  · exact cp_deg h

theorem factor_at (mode : Bool) (h : ℕ) (x : ℚ) :
    (factor mode h).eval (x : ℝ) =
      ((if mode then cheb h (4*x-1) else x^h : ℚ) : ℝ) := by
  cases mode <;> simp [factor, cp_eval]

theorem factor_bound (mode : Bool) (h : ℕ) (x : ℝ) (hx : x ∈ Set.Icc (0:ℝ) (1/2)) :
    (gain mode h : ℝ) * |(factor mode h).eval x| ≤ |((factor mode h).reflect h).eval x| := by
  cases mode with
  | false =>
    have hr : ((X : ℝ[X]) ^ h).reflect h = 1 := by
      rw [reflect_monomial, revAt_le (show h ≤ h from le_rfl), Nat.sub_self, pow_zero]
    change (((2 : ℚ)^h : ℚ) : ℝ) * |((X : ℝ[X]) ^ h).eval x| ≤
      |(((X : ℝ[X]) ^ h).reflect h).eval x|
    rw [hr, eval_one, abs_one, eval_pow, eval_X, Rat.cast_pow, Rat.cast_ofNat]
    rw [abs_of_nonneg (pow_nonneg hx.1 _), ← mul_pow]
    exact pow_le_one₀ (by linarith only [hx.1]) (by linarith only [hx.2])
  | true =>
    have hg : (gain true h : ℝ) = rev h (1/2) := by simp [gain, rev_half]
    rw [hg]
    change rev h (1/2) * |(cp h).eval x| ≤ |rev h x|
    calc
      _ ≤ rev h (1/2) * 1 := mul_le_mul_of_nonneg_left (cp_abs h x hx) (rev_pos_inc h).1.le
      _ = rev h (1/2) := mul_one _
      _ ≤ rev h x := (rev_min h x hx).1
      _ ≤ _ := le_abs_self _

theorem gain_real_pos (mode : Bool) (h : ℕ) : 0 < (gain mode h : ℝ) := by
  cases mode with
  | false => simp [gain] <;> positivity
  | true =>
    have hg : (gain true h : ℝ) = rev h (1/2) := by simp [gain, rev_half]
    rw [hg]
    exact (rev_pos_inc h).1

end BlockProof

theorem gain_pos (mode : Bool) (h : ℕ) : 0 < gain mode h := by
  exact_mod_cast BlockProof.gain_real_pos mode h

end URHStrong
end
