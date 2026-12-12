import OddZeta.Uniform10r3.Spine.Tuples

/-! Pearson shift and endpoint lowering for arbitrary endpoint multisets. -/
noncomputable section
namespace UniformOddZeta

def tupleG (r t : ℕ) (v : Multiset ℕ) (x : ℝ) : ℝ :=
  D (M t) x ^ r / (tupleDen v).eval x

theorem tupleDen_pos (v : Multiset ℕ) (m : ℕ) (hv : ∀ b ∈ v, b ≤ m)
    (x : ℝ) (hx : (m : ℝ) < x) : 0 < (tupleDen v).eval x := by
  revert hv
  refine Multiset.induction_on v ?_ ?_
  · intro _
    simp [tupleDen]
  · intro b w ih hv
    have hb : (b : ℝ) ≤ m := by exact_mod_cast hv b (Multiset.mem_cons_self _ _)
    rw [tupleDen_cons, Polynomial.eval_mul, DPoly_eval]
    exact mul_pos (D_pos b x (hb.trans_lt hx))
      (ih (fun c hc => hv c (Multiset.mem_cons_of_mem hc)))

theorem tupleG_smooth (r t : ℕ) (v : Multiset ℕ) (hv : ∀ b ∈ v, b ≤ M t)
    (x : ℝ) (hx : (M t : ℝ) < x) :
    ContDiffAt ℝ (↑(r - 1 : ℕ)) (tupleG r t v) x := by
  have hs : ContDiff ℝ (↑(r - 1 : ℕ)) (fun y => (tupleDen v).eval y) := by
    simpa only [Polynomial.coe_aeval_eq_eval] using
      ((tupleDen v).contDiff_aeval (𝕜 := ℝ) (↑(r - 1 : ℕ)))
  exact ((smooth_D (M t) (r - 1)).contDiffAt.pow r).div hs.contDiffAt
    (tupleDen_pos v (M t) hv x hx).ne'

/-- The cleared identity holds at all real arguments, without a parity requirement. -/
theorem tupleG_cross (r m : ℕ) (v : Multiset ℕ) (x : ℝ) :
    D m (x + 1) ^ r * (tupleA r m v).eval (-(x + 1)) * (tupleDen v).eval x =
      (-1 : ℝ) ^ (r + v.card) *
        (D m x ^ r * (tupleA r m v).eval x * (tupleDen v).eval (x + 1)) := by
  refine Multiset.induction_on v ?_ ?_
  · have hm := congrArg (fun y : ℝ => y ^ r) (D_shift m x)
    simp only [mul_pow] at hm
    simp only [tupleA_zero, tupleDen, Multiset.map_zero, Multiset.prod_zero,
      Multiset.card_zero, Nat.add_zero, Polynomial.eval_one, Polynomial.eval_pow,
      Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C, mul_one]
    rw [show -(x + 1) + ((m : ℝ) + 1) = (-1) * (x - (m : ℝ)) by ring,
      mul_pow, ← add_assoc x (m : ℝ) 1]
    linear_combination ((-1 : ℝ) ^ r) * hm
  · intro b w ih
    simp only [tupleA_cons, tupleDen_cons, Polynomial.eval_mul, Polynomial.eval_sub,
      Polynomial.eval_X, Polynomial.eval_C, DPoly_eval, Multiset.card_cons]
    rw [← Nat.add_assoc r w.card 1, pow_succ]
    calc
      _ = (D m (x + 1) ^ r * (tupleA r m w).eval (-(x + 1)) * (tupleDen w).eval x) *
          (-(D b x * (x + (b : ℝ) + 1))) := by ring
      _ = _ := by rw [ih, ← D_shift b x]; ring

theorem tupleG_shift (r t : ℕ) (v : Multiset ℕ) (hv : ∀ b ∈ v, b ≤ M t)
    (hc : v.card = cutoff r) (x : ℝ) (hx : (M t : ℝ) < x) :
    tupleG r t v (x + 1) * (tupleA r (M t) v).eval (-(x + 1)) =
      tupleG r t v x * (tupleA r (M t) v).eval x := by
  have h₀ := tupleDen_pos v (M t) hv x hx
  have h₁ := tupleDen_pos v (M t) hv (x + 1) (by linarith only [hx])
  have hs : (-1 : ℝ) ^ (r + v.card) = 1 := by
    rw [hc, show r + cutoff r = 2 * (r + width r + 1) by unfold cutoff; omega, pow_mul]
    norm_num
  unfold tupleG
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div]
  refine (div_eq_div_iff h₁.ne' h₀.ne').mpr ?_
  rw [tupleG_cross, hs, one_mul]

theorem tupleG_step (r t b : ℕ) (v : Multiset ℕ) (hb : b + 1 ≤ M t)
    (hv : ∀ j ∈ v, j ≤ M t) (x : ℝ) (hx : (M t : ℝ) < x) :
    tupleG r t ((b + 1) ::ₘ v) x * (sqFactor (↑(b + 1 : ℕ) : ℝ)).eval x =
      tupleG r t (b ::ₘ v) x := by
  have hp (c : ℕ) (hc : c ≤ M t) : (tupleDen (c ::ₘ v)).eval x ≠ 0 := by
    refine (tupleDen_pos (c ::ₘ v) (M t) ?_ x hx).ne'
    intro j hj
    rcases Multiset.mem_cons.mp hj with h | h
    · rw [h]; exact hc
    · exact hv j h
  unfold tupleG
  rw [div_mul_eq_mul_div]
  refine (div_eq_div_iff (hp _ hb) (hp b (by omega))).mpr ?_
  simp only [tupleDen_cons, Polynomial.eval_mul, DPoly_eval, sqFactor, Polynomial.eval_sub,
    Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C, D_succ b x]
  ring

end UniformOddZeta
