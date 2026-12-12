import OddZeta.Uniform10r3.Spine.TupleWeights

/-! Regularity and both endpoint estimates for the Pearson primitive
with an arbitrary multiset of endpoints. -/
noncomputable section
namespace UniformOddZeta
open Filter Topology

def tupleT (r t : ℕ) (v : Multiset ℕ) (x : ℝ) : ℝ :=
  tupleG r t v x * (tupleA r (M t) v).eval (-x)

private theorem tuple_neg_eval_smooth (P : Poly) (n : ℕ) (x : ℝ) :
    ContDiffAt ℝ n (fun y : ℝ => P.eval (-y)) x := by
  have hs : ContDiff ℝ n (fun y : ℝ => P.eval y) := by
    simpa only [Polynomial.coe_aeval_eq_eval] using
      (P.contDiff_aeval (𝕜 := ℝ) (↑n))
  exact ContDiffAt.fun_comp (g := fun y : ℝ => P.eval y) (f := fun y : ℝ => -y)
    x hs.contDiffAt (by fun_prop)

theorem tupleT_smooth (r t : ℕ) (v : Multiset ℕ) (hv : ∀ b ∈ v, b ≤ M t)
    (x : ℝ) (hx : (M t : ℝ) < x) :
    ContDiffAt ℝ (↑(r - 1 : ℕ)) (tupleT r t v) x := by
  exact (tupleG_smooth r t v hv x hx).mul
    (tuple_neg_eval_smooth (tupleA r (M t) v) (r - 1) x)

/-- The reflected leading factor of A has a zero of order r at M+1. -/
theorem tupleT_vanish (r t : ℕ) (v : Multiset ℕ) (hv : ∀ b ∈ v, b ≤ M t)
    (hr : 3 ≤ r) :
    iteratedDeriv (r - 1) (tupleT r t v) ((M t : ℝ) + 1) = 0 := by
  let b := (M t : ℝ) + 1
  let B : Poly := (v.map (fun j : ℕ => Polynomial.X - Polynomial.C (j : ℝ))).prod
  let g := fun y : ℝ => (-1 : ℝ) ^ r * tupleG r t v y * B.eval (-y)
  have he : tupleT r t v = fun y => (y - b) ^ r * g y := by
    funext y
    simp only [tupleT, tupleA, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C, g, B, b]
    rw [show -y + ((M t : ℝ) + 1) = (-1) * (y - ((M t : ℝ) + 1)) by ring, mul_pow]
    ring
  rw [he]
  apply endpoint_vanish b (r - 1) r (by omega) g
  have hc : ContDiffAt ℝ (↑(r - 1 : ℕ)) (fun _ : ℝ => (-1 : ℝ) ^ r) b :=
    contDiffAt_const
  have hg := tupleG_smooth r t v hv b (by unfold b; linarith)
  exact (hc.mul hg).mul (tuple_neg_eval_smooth B (r - 1) b)

/-- The numerator degree is at most 2rM+2r+card v. The two copies of
card v cancel in the comparison with the denominator. -/
theorem tupleT_decay (r t : ℕ) (v : Multiset ℕ) (hv : ∀ b ∈ v, b ≤ M t)
    (hb : r * M t + r < v.sum) :
    Tendsto (fun j => iteratedDeriv (r - 1) (tupleT r t v) (endpoint t j))
      atTop (𝓝 0) := by
  let p := DPoly (M t) ^ r * (tupleA r (M t) v).comp (-Polynomial.X)
  have hc : ((tupleA r (M t) v).comp (-Polynomial.X)).natDegree ≤ r + v.card := by
    refine Polynomial.natDegree_comp_le.trans ?_
    rw [Polynomial.natDegree_neg, Polynomial.natDegree_X, mul_one]
    simpa only [mul_one] using (tupleA_degree r (M t) v).le
  have hp : p.natDegree < (tupleDen v).natDegree := by
    unfold p
    refine lt_of_le_of_lt (Polynomial.natDegree_mul_le.trans (Nat.add_le_add le_rfl hc)) ?_
    rw [Polynomial.natDegree_pow, DPoly_degree, tupleDen_degree]
    nlinarith only [hb]
  have he : tupleT r t v = fun x => p.eval x / (tupleDen v).eval x := by
    funext x
    simp only [p, Polynomial.eval_mul, Polynomial.eval_pow, DPoly_eval,
      Polynomial.eval_comp, Polynomial.eval_neg, Polynomial.eval_X, tupleT, tupleG,
      div_mul_eq_mul_div]
  rw [he]
  exact proper_deriv_decay t (r - 1) p (tupleDen v) hp
    (fun x hx => (tupleDen_pos v (M t) hv x hx).ne')

end UniformOddZeta
