import OddZeta.Uniform10r3.Spine.Telescope

/-! Strictly proper rational functions and all of their derivatives vanish
along the actual summation tail. No asymptotic derivatives are assumed. -/
noncomputable section
namespace UniformOddZeta
open Filter Topology Polynomial

theorem endpoint_gt (t j : ℕ) : (M t : ℝ) < endpoint t j := by
  unfold endpoint
  exact_mod_cast (show M t < M t + 1 + j by omega)

theorem endpoint_tendsto (t : ℕ) : Tendsto (endpoint t) atTop atTop := by
  refine tendsto_atTop_mono (f := fun j : ℕ => (j : ℝ)) ?_ tendsto_natCast_atTop_atTop
  intro j
  unfold endpoint
  exact_mod_cast (show j ≤ M t + 1 + j by omega)

theorem proper_deriv_decay (t n : ℕ) (p q : Polynomial ℝ)
    (hd : p.natDegree < q.natDegree)
    (hq : ∀ x : ℝ, (M t : ℝ) < x → q.eval x ≠ 0) :
    Tendsto (fun j => iteratedDeriv n (fun x => p.eval x / q.eval x) (endpoint t j))
      atTop (𝓝 0) := by
  induction n generalizing p q with
  | zero =>
    simp only [iteratedDeriv_zero]
    exact (p.div_tendsto_atTop_zero_of_degree_lt q (degree_lt_degree hd)).comp
      (endpoint_tendsto t)
  | succ n ih =>
    have hd' : (p.derivative * q - p * q.derivative).natDegree < (q ^ 2).natDegree := by
      have ha : (p.derivative * q).natDegree ≤ p.natDegree + q.natDegree :=
        natDegree_mul_le_of_le ((natDegree_derivative_le p).trans (Nat.sub_le _ _)) le_rfl
      have hb : (p * q.derivative).natDegree ≤ p.natDegree + q.natDegree :=
        natDegree_mul_le_of_le le_rfl ((natDegree_derivative_le q).trans (Nat.sub_le _ _))
      have hc := (natDegree_sub_le_iff_left hb).mpr ha
      rw [natDegree_pow]
      omega
    have hq' : ∀ x : ℝ, (M t : ℝ) < x → (q ^ 2).eval x ≠ 0 := by
      intro x hx
      rw [eval_pow]
      exact pow_ne_zero _ (hq x hx)
    apply (ih (p.derivative * q - p * q.derivative) (q ^ 2) hd' hq').congr'
    refine Eventually.of_forall fun j => ?_
    have he : deriv (fun y => p.eval y / q.eval y) =ᶠ[𝓝 (endpoint t j)]
        (fun y => (p.derivative * q - p * q.derivative).eval y / (q ^ 2).eval y) := by
      filter_upwards [eventually_gt_nhds (endpoint_gt t j)] with y hy
      rw [eval_sub, eval_mul, eval_mul, eval_pow]
      exact ((p.hasDerivAt y).fun_div (q.hasDerivAt y) (hq y hy)).deriv
    rw [iteratedDeriv_succ']
    exact (he.iteratedDeriv_eq n).symm

end UniformOddZeta
