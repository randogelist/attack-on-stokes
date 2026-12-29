import Mathlib

/-!
Irrationality of the exponential of a nonzero rational.  The two primitives
in the induction have integer coefficients at both endpoints after division
by the exponential.  The mean value theorem controls their difference.
-/

namespace ArithmeticExpNormal.Scalar

open Filter Topology
set_option autoImplicit false

private def u (a b t : ℝ) : ℝ := t * (a - b * t)
private def v (a b t : ℝ) : ℝ := a - 2 * b * t
private noncomputable def kernel (a b : ℝ) (n : ℕ) (t : ℝ) : ℝ :=
  Real.exp t * (u a b t ^ n / (n.factorial : ℝ))

private theorem deriv_u (a b t : ℝ) : HasDerivAt (u a b) (v a b t) t := by
  have hi : HasDerivAt (fun x : ℝ => x) 1 t := hasDerivAt_id t
  rw [show v a b t = 1 * (a - b * t) + t * (-(b * 1)) by unfold v; ring]
  exact hi.mul ((hi.const_mul b).const_sub a)

private theorem deriv_v (a b t : ℝ) : HasDerivAt (v a b) (-(2 * b)) t := by
  have hi : HasDerivAt (fun x : ℝ => x) 1 t := hasDerivAt_id t
  have h := (hi.const_mul (2 * b)).const_sub a
  rw [mul_one] at h
  exact h

private theorem deriv_kernel (a b : ℝ) (n : ℕ) (t : ℝ) :
    HasDerivAt (kernel a b (n+1))
      (kernel a b (n+1) t + v a b t * kernel a b n t) t := by
  have hf : (0 : ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
  have hn : (0 : ℝ) < (↑(n+1 : ℕ) : ℝ) := by positivity
  have h : v a b t * kernel a b n t =
      Real.exp t * (((↑(n+1 : ℕ) : ℝ) * u a b t ^ (n+1-1) * v a b t) /
        ((n+1).factorial : ℝ)) := by
    simp only [kernel, Nat.add_sub_cancel, Nat.factorial_succ, Nat.cast_mul]
    field_simp <;> ring
  rw [h]
  exact (Real.hasDerivAt_exp t).mul
    (((deriv_u a b t).pow (n+1)).div_const ((n+1).factorial : ℝ))

private theorem kernel_step (a b : ℝ) (n : ℕ) (t : ℝ) :
    u a b t * kernel a b n t = ((n : ℝ) + 1) * kernel a b (n+1) t := by
  have hf : (0 : ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
  simp only [kernel, pow_succ, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  field_simp <;> ring

/-- Two simultaneous primitives close under the step from n to n+1 because
`v² = a² - 4bu`.  At each endpoint the new kernel vanishes. -/
private theorem primitives (a : ℤ) (b : ℕ) (hb : 0 < b) (n : ℕ) :
    ∃ G H : ℝ → ℝ,
      (∀ t, HasDerivAt G (kernel a b n t) t) ∧
      (∀ t, HasDerivAt H (v a b t * kernel a b n t) t) ∧
      ∀ t : ℝ, t = 0 ∨ t = (a : ℝ) / b →
        ∃ z w : ℤ, G t = (z : ℝ) * Real.exp t ∧ H t = (w : ℝ) * Real.exp t := by
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  induction n with
  | zero =>
    refine ⟨Real.exp, fun t => (v a b t + 2 * (b : ℝ)) * Real.exp t, ?_, ?_, ?_⟩
    · intro t
      simpa [kernel] using Real.hasDerivAt_exp t
    · intro t
      rw [show v a b t * kernel a b 0 t =
          -(2 * (b : ℝ)) * Real.exp t + (v a b t + 2 * (b : ℝ)) * Real.exp t by
            simp [kernel] <;> ring]
      exact ((deriv_v a b t).add_const (2 * (b : ℝ))).mul (Real.hasDerivAt_exp t)
    · intro t ht
      rcases ht with rfl | rfl
      · exact ⟨1, a + 2 * (b : ℤ), by simp, by simp [v]⟩
      · refine ⟨1, -a + 2 * (b : ℤ), by simp, ?_⟩
        unfold v
        push_cast
        field_simp <;> ring
  | succ n ih =>
    obtain ⟨G, H, hG, hH, he⟩ := ih
    let K := kernel a b (n+1)
    let G₁ := fun t => K t - H t
    let c : ℤ := 4 * (b : ℤ) * ((n : ℤ) + 1) + 2 * (b : ℤ)
    have hG₁ (t : ℝ) : HasDerivAt G₁ (K t) t := by
      have h := (deriv_kernel a b n t).sub (hH t)
      rw [add_sub_cancel_right] at h
      exact h
    refine ⟨G₁, fun t => v a b t * K t + (c : ℝ) * G₁ t - (a : ℝ)^2 * G t,
      hG₁, ?_, ?_⟩
    · intro t
      have hk := kernel_step a b n t
      unfold u at hk
      have hd : v a b t * kernel a b (n+1) t =
          (-(2 * (b : ℝ)) * K t + v a b t * (K t + v a b t * kernel a b n t)) +
            (c : ℝ) * K t - (a : ℝ)^2 * kernel a b n t := by
        dsimp only [v, c, K]
        push_cast
        linear_combination 4 * (b : ℝ) * hk
      rw [hd]
      exact (((deriv_v a b t).mul (deriv_kernel a b n t)).add
        ((hG₁ t).const_mul (c : ℝ))).sub ((hG t).const_mul ((a : ℝ)^2))
    · intro t ht
      obtain ⟨z, w, hz, hw⟩ := he t ht
      have hu : u a b t = 0 := by
        rcases ht with rfl | rfl
        · simp [u]
        · unfold u
          rw [mul_div_cancel₀ _ hb'.ne', sub_self, mul_zero]
      have hK : K t = 0 := by simp [K, kernel, hu]
      refine ⟨-w, -c * w - a^2 * z, ?_, ?_⟩ <;>
        simp only [G₁, hK, hz, hw] <;> push_cast <;> ring

private theorem exp_irrational_pos (a : ℤ) (b : ℕ) (ha : 0 < a) (hb : 0 < b) :
    Irrational (Real.exp ((a : ℝ) / b)) := by
  let y : ℝ := (a : ℝ) / b
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  have hy : 0 < y := div_pos ha' hb'
  rw [irrational_iff_ne_rational]
  intro r q hq hrat
  change Real.exp y = (r : ℝ) / q at hrat
  have hq' : (q : ℝ) ≠ 0 := by exact_mod_cast hq
  have ht : Tendsto (fun n : ℕ =>
      |(q : ℝ)| * (y * Real.exp y) * (((a : ℝ) * y)^n / (n.factorial : ℝ)))
      atTop (𝓝 0) := by
    simpa using (Real.summable_pow_div_factorial ((a : ℝ) * y)).tendsto_atTop_zero.const_mul
      (|(q : ℝ)| * (y * Real.exp y))
  obtain ⟨n, hn⟩ := (ht.eventually (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num))).exists
  obtain ⟨G, H, hG, _, he⟩ := primitives a b hb n
  have hcont : Continuous G := continuous_iff_continuousAt.mpr fun t => (hG t).continuousAt
  obtain ⟨x, hx, hs⟩ := exists_hasDerivAt_eq_slope G (kernel a b n) hy
    hcont.continuousOn (fun t _ => hG t)
  rw [sub_zero] at hs
  have hdiff : kernel a b n x * y = G y - G 0 := (eq_div_iff hy.ne').mp hs
  have hbx : (b : ℝ) * x < a := by
    rw [mul_comm]
    exact (lt_div_iff₀ hb').mp hx.2
  have hu : 0 < u a b x := mul_pos hx.1 (sub_pos.mpr hbx)
  have hu' : u a b x ≤ (a : ℝ) * y := by
    unfold u
    rw [mul_comm (a : ℝ)]
    exact mul_le_mul hx.2.le (sub_le_self _ (mul_nonneg hb'.le hx.1.le))
      (sub_pos.mpr hbx).le hy.le
  have hf : (0 : ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
  have hp : 0 < kernel a b n x * y := by unfold kernel; positivity
  have hbound : kernel a b n x ≤ Real.exp y * (((a : ℝ) * y)^n / (n.factorial : ℝ)) := by
    unfold kernel
    exact mul_le_mul (Real.exp_le_exp.mpr hx.2.le)
      (div_le_div_of_nonneg_right (pow_le_pow_left₀ hu.le hu' n) hf.le)
      (by positivity) (Real.exp_pos y).le
  obtain ⟨z, _, hz, _⟩ := he y (Or.inr rfl)
  obtain ⟨w, _, hw, _⟩ := he 0 (Or.inl rfl)
  let k := z * r - w * q
  have hval : (k : ℝ) = (q : ℝ) * (kernel a b n x * y) := by
    rw [hdiff, hz, hw, Real.exp_zero, hrat]
    dsimp only [k]
    push_cast
    field_simp <;> ring
  have hne : (k : ℝ) ≠ 0 := by rw [hval]; exact mul_ne_zero hq' hp.ne'
  have hlt : |(k : ℝ)| < 1 := by
    rw [hval, abs_mul, abs_of_pos hp]
    calc
      _ ≤ |(q : ℝ)| * (Real.exp y * (((a : ℝ) * y)^n / (n.factorial : ℝ)) * y) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hbound hy.le) (abs_nonneg _)
      _ = |(q : ℝ)| * (y * Real.exp y) * (((a : ℝ) * y)^n / (n.factorial : ℝ)) := by ring
      _ < 1 := hn
  have hk : k ≠ 0 := by exact_mod_cast hne
  have hk' : |k| < 1 := by exact_mod_cast hlt
  obtain ⟨hk₁, hk₂⟩ := abs_lt.mp hk'
  omega

/-- For either sign of the numerator, the scalar exponential avoids all rationals. -/
theorem exp_irrational (a : ℤ) (b : ℕ) (ha : a ≠ 0) (hb : 0 < b) :
    Irrational (Real.exp ((a : ℝ) / b)) := by
  rcases lt_or_gt_of_ne ha with han | hap
  · have h := (exp_irrational_pos (-a) b (neg_pos.mpr han) hb).inv
    rw [Int.cast_neg, neg_div, Real.exp_neg, inv_inv] at h
    exact h
  · exact exp_irrational_pos a b hap hb

end ArithmeticExpNormal.Scalar
