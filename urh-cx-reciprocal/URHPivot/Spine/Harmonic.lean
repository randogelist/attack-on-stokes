import URHPivot.Spine.Cauchy

/-! Finite rational approximations to the harmonic part of the Pick grid. -/
set_option autoImplicit false
namespace URHConditional.Pivot

def approxH (N i : ℕ) : ℚ :=
  URHConditional.harmonic (6+i) -
    (URHConditional.harmonic (N+(6+i)) - URHConditional.harmonic N)

private theorem harmonic_succ_q (k : ℕ) :
    URHConditional.harmonic (k + 1) =
      1 / ((k : ℚ) + 1) + URHConditional.harmonic k := by
  have h : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
    ext t
    simp only [Finset.mem_insert, Finset.mem_Icc]
    omega
  have hn : k + 1 ∉ Finset.Icc 1 k := by
    simp only [Finset.mem_Icc]
    omega
  unfold URHConditional.harmonic
  rw [h, Finset.sum_insert hn, Nat.cast_add, Nat.cast_one]

private theorem harmonic_tail_q (N k : ℕ) (hN : 0 < N) :
    |URHConditional.harmonic (N+k) - URHConditional.harmonic N| ≤
      (k : ℚ) / (N : ℚ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hn : (0 : ℚ) < N := by exact_mod_cast hN
    have hd : (N : ℚ) ≤ ((N + k : ℕ) : ℚ) + 1 := by
      rw [Nat.cast_add]
      have hk : 0 ≤ (k : ℚ) := by positivity
      linarith only [hk]
    have he : |1 / (((N + k : ℕ) : ℚ) + 1)| ≤ 1 / (N : ℚ) := by
      rw [abs_of_nonneg (by positivity)]
      exact div_le_div_of_nonneg_left (by norm_num) hn hd
    rw [Nat.add_succ, harmonic_succ_q (N + k), add_sub_assoc]
    refine (abs_add_le _ _).trans ((add_le_add he ih).trans_eq ?_)
    rw [Nat.cast_succ, add_div, add_comm]

theorem approxH_err (N i : ℕ) (hN : 0 < N) :
    |URHConditional.harmonic (6+i) - approxH N i| ≤ (6 + (i : ℚ)) / (N : ℚ) := by
  unfold approxH
  rw [sub_sub_cancel]
  simpa only [Nat.cast_add, Nat.cast_ofNat] using harmonic_tail_q N (6+i) hN

private theorem approxH_succ (N i : ℕ) :
    approxH (N+1) i = approxH N i +
      (1 / ((N : ℚ) + 1) - 1 / (((N : ℚ) + 1 + 1/2) + (11/2 + (i : ℚ)))) := by
  have hc : ((N + (6+i) : ℕ) : ℚ) + 1 =
      ((N : ℚ) + 1 + 1/2) + (11/2 + (i : ℚ)) := by
    push_cast
    ring
  unfold approxH
  rw [show N + 1 + (6+i) = N + (6+i) + 1 by omega,
    harmonic_succ_q (N + (6+i)), harmonic_succ_q N, hc]
  ring

/-- Each increment is a square and two rescaled Cauchy kernels. -/
private theorem harmonic_split_q (r t x y A B u v : ℚ)
    (hr : 0 < r) (ht : 0 < t) (hx : 0 < x) (hy : 0 < y) :
    u * ((A + (1/r - 1/(t+x)) + (B + (1/r - 1/(t+y)))) / (x+y)) * v =
      u * ((A+B) / (x+y)) * v +
      ((2*t-r)/r) * ((u / (t+x)) * (v / (t+y))) +
      (2*t*(t-r)/r) * ((u / (t+x)) * (1 / (x+y)) * (v / (t+y))) +
      (2/r) * ((u / (t+x) * x) * (1 / (x+y)) * (v / (t+y) * y)) := by
  have h1 : 0 < t+x := by positivity
  have h2 : 0 < t+y := by positivity
  have h3 : 0 < x+y := by positivity
  field_simp [hr.ne', h1.ne', h2.ne', h3.ne'] <;> ring

theorem approxH_psd {n : ℕ} (a : Fin n → ℕ) (v : Fin n → ℚ) (N : ℕ) :
    0 ≤ form (fun i j => (approxH N (a i) + approxH N (a j)) /
      (11 + (a i : ℚ) + (a j : ℚ))) v := by
  induction N with
  | zero =>
    have hz : URHConditional.harmonic 0 = 0 := by
      have he : Finset.Icc 1 (0 : ℕ) = ∅ := by decide
      simp [URHConditional.harmonic, he]
    simp [approxH, hz, form]
  | succ N ih =>
    let r : ℚ := (N : ℚ) + 1
    let t : ℚ := r + 1/2
    let x (i : Fin n) : ℚ := 11/2 + (a i : ℚ)
    let w (i : Fin n) : ℚ := v i / (t + x i)
    let z (i : Fin n) : ℚ := w i * x i
    let K (i j : Fin n) : ℚ := 1 / (11 + (a i : ℚ) + (a j : ℚ))
    let L (k : ℕ) (i j : Fin n) : ℚ :=
      (approxH k (a i) + approxH k (a j)) / (11 + (a i : ℚ) + (a j : ℚ))
    have hr : 0 < r := by unfold r; positivity
    have ht : 0 < t := by unfold t; positivity
    have hx (i : Fin n) : 0 < x i := by unfold x; positivity
    have hsq : (∑ i, w i)^2 = ∑ i, ∑ j, w i * w j := by
      rw [pow_two, Finset.sum_mul]
      simp only [Finset.mul_sum]
    have hsplit : form (L (N+1)) v = form (L N) v +
        ((2*t-r)/r) * (∑ i, w i)^2 +
        (2*t*(t-r)/r) * form K w + (2/r) * form K z := by
      unfold form
      simp only [hsq, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      refine Finset.sum_congr rfl fun j _ => ?_
      have he : 11 + (a i : ℚ) + (a j : ℚ) = x i + x j := by
        unfold x
        ring
      dsimp only [L, K, z, w]
      rw [approxH_succ N (a i), approxH_succ N (a j), he]
      exact harmonic_split_q r t (x i) (x j) (approxH N (a i)) (approxH N (a j))
        (v i) (v j) hr ht (hx i) (hx j)
    have ht1 : 0 < 2*t-r := by unfold t; linarith only [hr]
    have ht2 : 0 < t-r := by unfold t; linarith
    change 0 ≤ form (L (N+1)) v
    rw [hsplit]
    exact add_nonneg (add_nonneg (add_nonneg ih
      (mul_nonneg (by positivity) (sq_nonneg _)))
      (mul_nonneg (by positivity) (cauchy_psd a w)))
      (mul_nonneg (by positivity) (cauchy_psd a z))

end URHConditional.Pivot

#print axioms URHConditional.Pivot.approxH_psd
#print axioms URHConditional.Pivot.approxH_err
