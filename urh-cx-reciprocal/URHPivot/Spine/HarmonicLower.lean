import URHPivot.Spine.Harmonic

/-! A uniform lower bound for the rational harmonic forms. -/
set_option autoImplicit false
namespace URHConditional.Pivot

/-- In each increment, retain an explicit multiple of the original Cauchy form. -/
private theorem lower_entry (r t x y A B u v : ℚ)
    (hr : 0 < r) (ht : 0 < t) (hx : 0 < x) (hy : 0 < y) :
    u * ((A + (1/r - 1/(t+x)) + (B + (1/r - 1/(t+y)))) / (x+y)) * v =
      u * ((A+B) / (x+y)) * v +
      (2*(t-r)/(r*t)) * (u * (1 / (x+y)) * v) +
      (u / (t+x)) * (v / (t+y)) +
      (2/t) * ((u / (t+x) * x) * (1 / (x+y)) * (v / (t+y) * y)) := by
  have h1 : 0 < t+x := by positivity
  have h2 : 0 < t+y := by positivity
  have h3 : 0 < x+y := by positivity
  field_simp [hr.ne', ht.ne', h1.ne', h2.ne', h3.ne'] <;> ring

private def harmonicFormQ {n : ℕ} (a : Fin n → ℕ) (N : ℕ) : MatQ n :=
  fun i j => (approxH N (a i) + approxH N (a j)) / (11 + (a i : ℚ) + (a j : ℚ))

private def incrementQ (N : ℕ) : ℚ :=
  1 / (((N : ℚ) + 1) * ((N : ℚ) + 1 + 1/2))

private theorem lower_step {n : ℕ} (a : Fin n → ℕ) (v : Fin n → ℚ) (N : ℕ) :
    form (harmonicFormQ a N) v +
      incrementQ N * form (fun i j => 1 / (11 + (a i : ℚ) + (a j : ℚ))) v ≤
      form (harmonicFormQ a (N+1)) v := by
  let r : ℚ := (N : ℚ) + 1
  let t : ℚ := r + 1/2
  let x (i : Fin n) : ℚ := 11/2 + (a i : ℚ)
  let w (i : Fin n) : ℚ := v i / (t + x i)
  let z (i : Fin n) : ℚ := w i * x i
  let K (i j : Fin n) : ℚ := 1 / (11 + (a i : ℚ) + (a j : ℚ))
  have hr : 0 < r := by unfold r; positivity
  have ht : 0 < t := by unfold t; positivity
  have hx (i : Fin n) : 0 < x i := by unfold x; positivity
  have hc : incrementQ N = 2*(t-r)/(r*t) := by
    change 1 / (r*t) = _
    rw [show 2*(t-r) = 1 by unfold t; ring]
  have hsq : (∑ i, w i)^2 = ∑ i, ∑ j, w i * w j := by
    rw [pow_two, Finset.sum_mul]
    simp only [Finset.mul_sum]
  have hsplit : form (harmonicFormQ a (N+1)) v =
      form (harmonicFormQ a N) v + incrementQ N * form K v +
      (∑ i, w i)^2 + (2/t) * form K z := by
    unfold form
    rw [hc]
    simp only [hsq, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    refine Finset.sum_congr rfl fun j _ => ?_
    have he : 11 + (a i : ℚ) + (a j : ℚ) = x i + x j := by
      unfold x
      ring
    dsimp only [harmonicFormQ, K, z, w]
    rw [approxH_succ N (a i), approxH_succ N (a j), he]
    exact lower_entry r t (x i) (x j) (approxH N (a i)) (approxH N (a j))
      (v i) (v j) hr ht (hx i) (hx j)
  rw [hsplit]
  exact le_trans (le_add_of_nonneg_right (sq_nonneg (∑ i, w i)))
    (le_add_of_nonneg_right (mul_nonneg (by positivity : 0 ≤ 2/t) (cauchy_psd a z)))

theorem harmonic_lower {n : ℕ} (a : Fin n → ℕ) (v : Fin n → ℚ) (N : ℕ) (hn : 1 ≤ N) :
    (2/3 : ℚ) * form (fun i j => 1 / (11 + (a i : ℚ) + (a j : ℚ))) v ≤
      form (fun i j => (approxH N (a i) + approxH N (a j)) /
        (11 + (a i : ℚ) + (a j : ℚ))) v := by
  change _ ≤ form (harmonicFormQ a N) v
  induction N, hn using Nat.le_induction with
  | base =>
    have h0 : 0 ≤ form (harmonicFormQ a 0) v := approxH_psd a v 0
    have hc : incrementQ 0 = 2/3 := by norm_num [incrementQ]
    rw [← hc]
    exact (le_add_of_nonneg_left h0).trans (lower_step a v 0)
  | succ N _ ih =>
    have hc : 0 ≤ incrementQ N := by unfold incrementQ; positivity
    exact ih.trans ((le_add_of_nonneg_right (mul_nonneg hc (cauchy_psd a v))).trans
      (lower_step a v N))

end URHConditional.Pivot

#print axioms URHConditional.Pivot.harmonic_lower
