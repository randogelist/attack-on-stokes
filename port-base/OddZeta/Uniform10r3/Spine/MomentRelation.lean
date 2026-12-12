import OddZeta.Uniform10r3.Spine.Recurrence
import OddZeta.Uniform10r3.Spine.Decay
import OddZeta.Uniform10r3.Spine.PearsonPolynomial
import OddZeta.Uniform10r3.Spine.OddPart

/-! The tested Pearson relations in the truncated moment space. Both the
coefficient representation and the limit of the boundary are proved here. -/
noncomputable section
namespace UniformOddZeta
open Filter Topology

theorem primitive_decay (r t n : ℕ) (H : Polynomial ℝ) (hr : Odd r) (h3 : 3 ≤ r)
    (hd : H.natDegree + r < 2 * halfDegree r t) :
    Tendsto (primitiveTerm r t n (fun x => H.eval x)) atTop (𝓝 0) := by
  let p := DPoly (M t) ^ r * (pearsonPoly r t H).comp (-Polynomial.X)
  let q := DPoly (poleEnd t) ^ cutoff r
  have hc : ((pearsonPoly r t H).comp (-Polynomial.X)).natDegree ≤
      r + cutoff r + 2 * H.natDegree := by
    refine Polynomial.natDegree_comp_le.trans ?_
    rw [Polynomial.natDegree_neg, Polynomial.natDegree_X, mul_one]
    exact pearsonPoly_degree r t H
  have hpq : p.natDegree < q.natDegree := by
    unfold p q
    refine lt_of_le_of_lt (Polynomial.natDegree_mul_le.trans (Nat.add_le_add le_rfl hc)) ?_
    rw [Polynomial.natDegree_pow, Polynomial.natDegree_pow, DPoly_degree, DPoly_degree]
    nlinarith only [degree_identity r t hr h3, hd]
  have hq : ∀ x : ℝ, (M t : ℝ) < x → q.eval x ≠ 0 := by
    intro x hx
    have hle : (poleEnd t : ℝ) ≤ (M t : ℝ) := by
      exact_mod_cast (show poleEnd t ≤ M t by unfold M poleEnd; omega)
    unfold q
    rw [Polynomial.eval_pow, DPoly_eval]
    exact pow_ne_zero _ (D_pos _ _ (hle.trans_lt hx)).ne'
  have he : pearsonPrimitive r t (fun x => H.eval x) = fun x => p.eval x / q.eval x := by
    funext x
    simp only [p, q, Polynomial.eval_mul, Polynomial.eval_pow, DPoly_eval,
      Polynomial.eval_comp, Polynomial.eval_neg, Polynomial.eval_X, pearsonPoly_eval,
      pearsonPrimitive, pearsonG]
    rw [show (-x + 1 / 2) ^ 2 = (x - 1 / 2) ^ 2 by ring]
    ring
  unfold primitiveTerm
  rw [he]
  exact proper_deriv_decay t n p q hpq hq

theorem difference_expansion (r t : ℕ) (H : Polynomial ℝ)
    (hd : H.natDegree + r + width r ≤ 2 * halfDegree r t)
    (x : ℝ) (hx : x ≠ 0) :
    pearsonDifference r t (fun y => H.eval y) x =
      ∑ i ∈ Finset.range (2 * halfDegree r t + 1),
        (2 * (pearsonPoly r t H).coeff (2 * i + 1)) * (x ^ 2) ^ i := by
  have hp := pearsonPoly_degree r t H
  unfold cutoff at hp
  have he := odd_part_eval (pearsonPoly r t H) (2 * halfDegree r t + 1) (by omega) x hx
  have hz : (pearsonPoly r t H).coeff (2 * (2 * halfDegree r t + 1) + 1) = 0 :=
    Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  rw [Finset.sum_range_succ, hz, mul_zero, zero_mul, add_zero, pearsonPoly_eval,
    pearsonPoly_eval, show (-x + 1 / 2) ^ 2 = (x - 1 / 2) ^ 2 by ring] at he
  exact he

/-- All Pearson recurrences that fit in the actual Hankel matrix. -/
theorem moment_relation (r t : ℕ) (hr : Odd r) (h3 : 3 ≤ r) (H : Polynomial ℝ)
    (hd : H.natDegree + r + width r ≤ 2 * halfDegree r t) :
    ∑ i ∈ Finset.range (2 * halfDegree r t + 1),
      (2 * (pearsonPoly r t H).coeff (2 * i + 1)) * moment r t i = 0 := by
  have hs : ContDiff ℝ (↑(r - 1 : ℕ)) (fun x => H.eval x) := by
    simpa only [Polynomial.coe_aeval_eq_eval] using
      (H.contDiff_aeval (𝕜 := ℝ) (↑(r - 1 : ℕ)))
  obtain ⟨_, _, _, _, hw⟩ := cutoff_spec r hr h3
  exact pearson_relation r t hr h3 _ hs _ (fun i => 2 * (pearsonPoly r t H).coeff (2*i+1))
    (fun i hi => Nat.le_of_lt_succ (Finset.mem_range.mp hi))
    (fun x hx => difference_expansion r t H hd x
      (lt_of_le_of_lt (Nat.cast_nonneg _) hx).ne')
    (primitive_decay r t (r - 1) H hr h3 (by omega))

end UniformOddZeta
