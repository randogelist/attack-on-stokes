import URHStrong.Spine.Arithmetic

/-! The Cauchy matrix is the Gram matrix of x^5 p(x).
All integrals in this module are real integrals on compact intervals. -/

set_option autoImplicit false
noncomputable section
namespace URHStrong.Moments
open Finset MeasureTheory
open scoped Interval

variable {m : ℕ}

def P (v : Fin m → ℚ) (x : ℝ) : ℝ :=
  ∑ i : Fin m, (v i : ℝ) * x^i.val

@[fun_prop] theorem contP (v : Fin m → ℚ) : Continuous (P v) := by
  unfold P
  fun_prop

def W (v : Fin m → ℚ) : ℝ :=
  ∫ x : ℝ in (0:ℝ)..1, x^10 * (P v x)^2

def B (v : Fin m → ℚ) (u : ℝ) : ℝ :=
  ∫ x : ℝ in (0:ℝ)..1, x^10 * (P v (u*x) * P v x)

def V (v : Fin m → ℚ) : ℝ := Real.sqrt (energy v : ℝ)
def S (v : Fin m → ℚ) : ℝ := Real.sqrt (W v)

theorem W_nn (v : Fin m → ℚ) : 0 ≤ W v := by
  unfold W
  apply intervalIntegral.integral_nonneg zero_le_one
  intro x hx
  exact mul_nonneg (pow_nonneg hx.1 _) (sq_nonneg _)

theorem S_nn (v : Fin m → ℚ) : 0 ≤ S v := Real.sqrt_nonneg _
theorem V_nn (v : Fin m → ℚ) : 0 ≤ V v := Real.sqrt_nonneg _
theorem S_sq (v : Fin m → ℚ) : S v ^ 2 = W v := Real.sq_sqrt (W_nn v)
theorem V_sq (v : Fin m → ℚ) : V v ^ 2 = (energy v : ℝ) := by
  unfold V
  apply Real.sq_sqrt
  unfold energy
  rw [Rat.cast_sum]
  exact Finset.sum_nonneg fun i _ => by rw [Rat.cast_pow]; exact sq_nonneg _

theorem unit_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    (hf : ∀ i, Continuous (f i)) :
    (∫ x in (0:ℝ)..1, ∑ i ∈ s, f i x) =
    ∑ i ∈ s, ∫ x in (0:ℝ)..1, f i x :=
  intervalIntegral.integral_finsetSum (f := f)
    (fun i _ => (hf i).intervalIntegrable _ _)

theorem unit_congr {f g : ℝ → ℝ} (h : ∀ x : ℝ, f x = g x) :
    (∫ x in (0:ℝ)..1, f x) = ∫ x in (0:ℝ)..1, g x := by
  rw [funext h]

theorem int_le {a b : ℝ} (hab : a ≤ b) {f g : ℝ → ℝ}
    (hf : Continuous f) (hg : Continuous g) (h : ∀ x ∈ Set.Icc a b, f x ≤ g x) :
    (∫ x in a..b, f x) ≤ ∫ x in a..b, g x :=
  intervalIntegral.integral_mono_on hab (hf.intervalIntegrable _ _)
    (hg.intervalIntegrable _ _) h

theorem unit_pow (n : ℕ) :
    (∫ x : ℝ in (0:ℝ)..1, x^n) = 1 / ((n : ℝ)+1) := by
  rw [integral_pow]
  simp

/-- Linear functional on the exact samples. -/
def F (v : Fin m → ℚ) (a : ℕ → ℝ) : ℝ :=
  ∑ i : Fin m, ∑ j : Fin m,
    ((v i : ℝ) * (v j : ℝ) / (11 + (i.val : ℝ) + (j.val : ℝ))) * a i.val

theorem F_sub (v : Fin m → ℚ) (a b : ℕ → ℝ) :
    F v (fun i => a i - b i) = F v a - F v b := by
  simp only [F, mul_sub, sum_sub_distrib]

theorem F_add (v : Fin m → ℚ) (a b : ℕ → ℝ) :
    F v (fun i => a i + b i) = F v a + F v b := by
  simp only [F, mul_add, sum_add_distrib]

theorem F_mul (v : Fin m → ℚ) (c : ℝ) (a : ℕ → ℝ) :
    F v (fun i => c * a i) = c * F v a := by
  simp only [F, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem F_sum (v : Fin m → ℚ) (s : Finset ℕ) (f : ℕ → ℕ → ℝ) :
    F v (fun i => ∑ r ∈ s, f r i) = ∑ r ∈ s, F v (f r) := by
  induction s using Finset.induction_on with
  | empty => simp [F]
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    rw [F_add, ih]

theorem F_int (v : Fin m → ℚ) (f : ℕ → ℝ → ℝ) (hf : ∀ n, Continuous (f n)) :
    F v (fun i => ∫ x in (0:ℝ)..1, f i x) =
      ∫ x in (0:ℝ)..1, F v (fun i => f i x) := by
  unfold F
  rw [unit_sum univ (fun i : Fin m => fun x => ∑ j : Fin m,
    ((v i : ℝ) * (v j : ℝ) / (11 + (i.val : ℝ) + (j.val : ℝ))) * f i.val x)
    (by
      intro i
      exact continuous_finsetSum _ (fun j _ => continuous_const.mul (hf i.val)))]
  refine sum_congr rfl fun i _ => ?_
  rw [unit_sum univ (fun j : Fin m => fun x =>
    ((v i : ℝ) * (v j : ℝ) / (11 + (i.val : ℝ) + (j.val : ℝ))) * f i.val x)
    (by intro j; exact continuous_const.mul (hf i.val))]
  simp only [intervalIntegral.integral_const_mul]

theorem B_eq (v : Fin m → ℚ) (u : ℝ) :
    B v u = F v (fun i => u^i) := by
  let f := fun (i j : Fin m) (x : ℝ) =>
    ((v i : ℝ) * (v j : ℝ) * u^i.val) * x^(10+i.val+j.val)
  have he : B v u = ∫ x in (0:ℝ)..1, ∑ i : Fin m, ∑ j : Fin m, f i j x := by
    unfold B
    apply unit_congr
    intro x
    unfold P
    rw [Finset.sum_mul_sum, Finset.mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine sum_congr rfl fun j _ => ?_
    simp only [f, pow_add, mul_pow]
    ring
  rw [he, unit_sum univ (fun i : Fin m => fun x => ∑ j : Fin m, f i j x)
    (by intro i; unfold f; fun_prop)]
  unfold F
  refine sum_congr rfl fun i _ => ?_
  rw [unit_sum univ (f i) (by intro j; unfold f; fun_prop)]
  refine sum_congr rfl fun j _ => ?_
  unfold f
  rw [intervalIntegral.integral_const_mul, unit_pow]
  push_cast
  rw [show (10 : ℝ) + i.val + j.val + 1 = 11 + (i.val : ℝ) + j.val by ring]
  ring

@[fun_prop] theorem contB (v : Fin m → ℚ) : Continuous (B v) := by
  rw [show B v = fun u => F v (fun i => u^i) from funext (B_eq v)]
  unfold F
  fun_prop

theorem B_one (v : Fin m → ℚ) : B v 1 = W v := by
  simp only [B, W, one_mul, sq]

/-- Cauchy–Schwarz obtained by integrating the nonnegative square. -/
theorem cauchy (v : Fin m → ℚ) (u : ℝ) :
    B v u ^ 2 ≤ W v * (∫ x in (0:ℝ)..1, x^10 * (P v (u*x))^2) := by
  let T := ∫ x in (0:ℝ)..1, x^10 * (P v (u*x))^2
  have hp (a : ℝ) : 0 ≤ a^2 * W v - (2*a) * B v u + T := by
    have hn : 0 ≤ ∫ x in (0:ℝ)..1,
        a^2 * (x^10 * (P v x)^2) -
        (2*a) * (x^10 * (P v (u*x) * P v x)) + x^10 * (P v (u*x))^2 := by
      apply intervalIntegral.integral_nonneg zero_le_one
      intro x hx
      exact (mul_nonneg (pow_nonneg hx.1 10)
        (sq_nonneg (a * P v x - P v (u*x)))).trans_eq (by ring)
    have h₁ : IntervalIntegrable (fun x => a^2 * (x^10 * (P v x)^2)) volume 0 1 := by
      apply Continuous.intervalIntegrable
      fun_prop
    have h₂ : IntervalIntegrable (fun x =>
        (2*a) * (x^10 * (P v (u*x) * P v x))) volume 0 1 := by
      apply Continuous.intervalIntegrable
      fun_prop
    have h₃ : IntervalIntegrable (fun x => x^10 * (P v (u*x))^2) volume 0 1 := by
      apply Continuous.intervalIntegrable
      fun_prop
    rw [intervalIntegral.integral_add (h₁.sub h₂) h₃,
      intervalIntegral.integral_sub h₁ h₂,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hn
    exact hn
  change _ ≤ W v * T
  rcases (W_nn v).eq_or_lt with hz | hw
  · have hb : B v u = 0 := by
      by_contra hb
      have h := hp ((T+1)/(2*B v u))
      rw [← hz, mul_zero, show 2*((T+1)/(2*B v u))*B v u = T+1 by
        field_simp <;> ring] at h
      linarith
    rw [hb, ← hz]
    simp
  · have h := mul_nonneg hw.le (hp (B v u / W v))
    have h' : W v * ((B v u / W v)^2 * W v -
        2 * (B v u / W v) * B v u + T) = W v * T - B v u ^ 2 := by
      field_simp <;> ring
    rw [h'] at h
    linarith

theorem dilate (v : Fin m → ℚ) {u : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 1) :
    u^11 * (∫ x in (0:ℝ)..1, x^10 * (P v (u*x))^2) ≤ W v := by
  let f : ℝ → ℝ := fun x => x^10 * (P v x)^2
  have hf : Continuous f := by unfold f; fun_prop
  calc
    _ = u * ∫ x in (0:ℝ)..1, f (u*x) := by
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
      apply unit_congr
      intro x
      simp only [f, mul_pow]
      ring
    _ = ∫ x in (0:ℝ)..u, f x := by
      simpa only [smul_eq_mul, mul_zero, mul_one] using
        (intervalIntegral.smul_integral_comp_mul_left (f := f) (a := 0) (b := 1) u)
    _ ≤ W v := by
      have hz : 0 ≤ ∫ x in u..1, f x := by
        apply intervalIntegral.integral_nonneg hu'
        intro x hx
        exact mul_nonneg (pow_nonneg (hu.trans hx.1) 10) (sq_nonneg (P v x))
      have he := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
        (hf.intervalIntegrable 0 u) (hf.intervalIntegrable u 1)
      change _ ≤ ∫ x in (0:ℝ)..1, f x
      exact (le_add_of_nonneg_right hz).trans_eq he

theorem B_sq (v : Fin m → ℚ) {u : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 1) :
    u^11 * B v u ^ 2 ≤ W v ^ 2 := by
  calc
    _ ≤ u^11 * (W v * (∫ x in (0:ℝ)..1, x^10 * (P v (u*x))^2)) :=
      mul_le_mul_of_nonneg_left (cauchy v u) (pow_nonneg hu _)
    _ = W v * (u^11 * (∫ x in (0:ℝ)..1, x^10 * (P v (u*x))^2)) := by ring
    _ ≤ W v ^ 2 := by rw [sq (W v)]; exact mul_le_mul_of_nonneg_left (dilate v hu hu') (W_nn v)

theorem B_small (v : Fin m → ℚ) (u M : ℝ) (hM : 0 ≤ M)
    (h : ∀ x ∈ Set.Icc (0:ℝ) 1, |P v (u*x)| ≤ M) :
    |B v u| ≤ M * S v / Real.sqrt 11 := by
  have ht : (∫ x in (0:ℝ)..1, x^10 * (P v (u*x))^2) ≤ M^2 / 11 := by
    calc
      _ ≤ ∫ x in (0:ℝ)..1, M^2 * x^10 := by
        refine int_le zero_le_one ?_ ?_ ?_
        · fun_prop
        · fun_prop
        intro x hx
        rw [mul_comm (M^2)]
        have hs := (sq_le_sq₀ (abs_nonneg _) hM).mpr (h x hx)
        rw [sq_abs] at hs
        exact mul_le_mul_of_nonneg_left hs (pow_nonneg hx.1 _)
      _ = M^2 / 11 := by
        rw [intervalIntegral.integral_const_mul, unit_pow]
        norm_num
        <;> ring
  apply le_of_sq_le_sq _ (by have := S_nn v; positivity)
  rw [sq_abs, div_pow, mul_pow, S_sq, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 11)]
  exact (cauchy v u).trans ((mul_le_mul_of_nonneg_left ht (W_nn v)).trans_eq (by ring))

end URHStrong.Moments
end
