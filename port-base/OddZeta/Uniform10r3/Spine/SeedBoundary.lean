import OddZeta.Uniform10r3.Spine.Reflections
import OddZeta.Uniform10r3.Spine.Decay

/-! At the seed the lower boundary has order exactly r - 1.
The upper boundary tends to zero by strict properness. -/
noncomputable section
namespace UniformOddZeta
open Filter Topology Polynomial

def seedT (r m : ℕ) (x : ℝ) : ℝ :=
  ((x - ((m : ℝ) + 1)) * (x + (m : ℝ))) ^ (r - 1) * (x + (m : ℝ)) / D m x

theorem seedT_smooth (r m n : ℕ) (x : ℝ) (hx : (m : ℝ) < x) :
    ContDiffAt ℝ n (seedT r m) x := by
  have hp : ContDiffAt ℝ n (fun y : ℝ =>
      ((y - ((m : ℝ) + 1)) * (y + (m : ℝ))) ^ (r - 1) * (y + (m : ℝ))) x := by
    fun_prop
  exact hp.div (smooth_D m n).contDiffAt (D_pos m x hx).ne'

private theorem seed_leading_deriv (n : ℕ) (b : ℝ) (g : ℝ → ℝ)
    (hg : ContDiffAt ℝ n g b) :
    iteratedDeriv n (fun x => (x - b) ^ n * g x) b = (n.factorial : ℝ) * g b := by
  have hf : ContDiffAt ℝ n (fun x : ℝ => (x - b) ^ n) b := by fun_prop
  rw [iteratedDeriv_fun_mul hf hg,
    Finset.sum_eq_single_of_mem n (Finset.mem_range.mpr (Nat.lt_succ_self n))]
  · rw [iteratedDeriv_comp_sub_const n (fun x : ℝ => x ^ n) b]
    simp only [sub_self, iteratedDeriv_fun_pow_zero, if_pos rfl, if_true, Nat.choose_self, Nat.cast_one,
      one_mul, Nat.sub_self, iteratedDeriv_zero]
  · intro i _ hi
    rw [iteratedDeriv_comp_sub_const i (fun x : ℝ => x ^ n) b]
    simp only [sub_self, iteratedDeriv_fun_pow_zero, if_neg hi, Nat.cast_zero, mul_zero, zero_mul]

theorem seedT_ne (r m : ℕ) (hr : 3 ≤ r) :
    iteratedDeriv (r - 1) (seedT r m) ((m : ℝ) + 1) ≠ 0 := by
  let b := (m : ℝ) + 1
  let n := r - 1
  let g := fun x : ℝ => (x + (m : ℝ)) ^ n * (x + (m : ℝ)) / D m x
  have hd := D_pos m b (by unfold b; linarith)
  have hp : ContDiffAt ℝ n (fun x : ℝ => (x + (m : ℝ)) ^ n * (x + (m : ℝ))) b := by
    fun_prop
  have hg : ContDiffAt ℝ n g b := hp.div (smooth_D m n).contDiffAt hd.ne'
  have he : seedT r m = fun x => (x - b) ^ n * g x := by
    funext x
    unfold seedT g b n
    rw [mul_pow, mul_assoc, mul_div_assoc]
  change iteratedDeriv n (seedT r m) b ≠ 0
  rw [he, seed_leading_deriv n b g hg]
  have hb : 0 < b + (m : ℝ) := by unfold b; positivity
  exact mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))
    (div_ne_zero (mul_ne_zero (pow_ne_zero n hb.ne') hb.ne') hd.ne')

theorem seedT_decay (r t : ℕ) (hm : r < M t) :
    Tendsto (fun j => iteratedDeriv (r - 1) (seedT r (M t)) (endpoint t j))
      atTop (𝓝 0) := by
  let A : Poly := X - Polynomial.C ((M t : ℝ) + 1)
  let B : Poly := X + Polynomial.C (M t : ℝ)
  let p : Poly := (A * B) ^ (r - 1) * B
  have ha : A.natDegree = 1 := natDegree_X_sub_C _
  have hb : B.natDegree = 1 := natDegree_X_add_C _
  have hab : (A * B).natDegree ≤ 2 := by
    refine natDegree_mul_le.trans ?_
    rw [ha, hb] <;> omega
  have hd : p.natDegree < (DPoly (M t)).natDegree := by
    have hp : p.natDegree ≤ (r - 1) * 2 + 1 :=
      natDegree_mul_le_of_le (natDegree_pow_le_of_le (r - 1) hab) hb.le
    rw [DPoly_degree]
    omega
  have hq : ∀ x : ℝ, (M t : ℝ) < x → (DPoly (M t)).eval x ≠ 0 := by
    intro x hx
    rw [DPoly_eval]
    exact (D_pos _ _ hx).ne'
  have he : seedT r (M t) = fun x => p.eval x / (DPoly (M t)).eval x := by
    funext x
    simp only [seedT, p, A, B, eval_mul, eval_pow, eval_sub, eval_add, eval_X, eval_C,
      DPoly_eval]
  rw [he]
  exact proper_deriv_decay t (r - 1) p (DPoly (M t)) hd hq

theorem seedT_difference (r m : ℕ) (hr : Odd r) (h3 : 3 ≤ r)
    (x : ℝ) (hx : (m : ℝ) < x) :
    ((seedB r m).eval (-x) - (seedB r m).eval x) / (x * D m x) =
      seedT r m x - seedT r m (x + 1) := by
  have hx0 : 0 < x := lt_of_le_of_lt (Nat.cast_nonneg _) hx
  have hd := D_pos m x hx
  have hd' := D_pos m (x + 1) (by linarith only [hx])
  have hpow (z : ℝ) : z ^ r = z ^ (r - 1) * z := by
    rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ r)]
  have beval (y : ℝ) : (seedB r m).eval y =
      y * (((y - (m : ℝ)) * (y + ((m : ℝ) + 1))) ^ (r - 1) * (y - (m : ℝ))) := by
    simp only [seedB, eval_mul, eval_pow, eval_sub, eval_add, eval_X, eval_C]
    rw [hpow (y - (m : ℝ)), mul_pow]
    ring
  have left : (seedB r m).eval (-x) =
      x * (((x - ((m : ℝ) + 1)) * (x + (m : ℝ))) ^ (r - 1) * (x + (m : ℝ))) := by
    rw [beval, show (-x - (m : ℝ)) * (-x + ((m : ℝ) + 1)) =
      (x - ((m : ℝ) + 1)) * (x + (m : ℝ)) by ring]
    ring
  have right : seedT r m (x + 1) =
      ((x - (m : ℝ)) * (x + ((m : ℝ) + 1))) ^ (r - 1) * (x - (m : ℝ)) / D m x := by
    rw [seedT, show x + 1 - ((m : ℝ) + 1) = x - (m : ℝ) by ring,
      show x + 1 + (m : ℝ) = x + ((m : ℝ) + 1) by ring,
      div_eq_div_iff hd'.ne' hd.ne']
    linear_combination -(((x - (m : ℝ)) * (x + ((m : ℝ) + 1))) ^ (r - 1)) * D_shift m x
  rw [left, beval x, right, seedT, sub_div, mul_div_mul_left _ _ hx0.ne',
    mul_div_mul_left _ _ hx0.ne']

end UniformOddZeta
