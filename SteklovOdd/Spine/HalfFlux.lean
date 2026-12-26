import Spine.HalfHarmonic
import Spine.HalfBox

/-! The derivative of the finite boundary energy is bounded by the
energy along the ray. No division by the radius is needed. -/

namespace SteklovOdd

open OMA.S_disk_minimization_conjecture_odd_stecklov_neumann

noncomputable def halfFlux (p : TrigPoly) (a l : ℝ) (N : ℕ) (r : ℝ) : ℝ :=
  (2 / Real.pi) * ∑ i ∈ Finset.range N, ((i + 1 : ℕ) : ℝ) *
    (2 * cosMoment (fun x => polarTrace p r (a + l*x)) i *
      cosMoment (fun x => polarRadial p r (a + l*x)) i)

theorem halfFlux_bound (p : TrigPoly) (a : ℝ) {l r : ℝ} (hl : 0 ≤ l) (hr : 0 ≤ r)
    (N : ℕ) : halfFlux p a l N r ≤ l * r * (∫ x in (0 : ℝ)..Real.pi,
      (polarRadial p r (a + l*x))^2 + (polarTangent p r (a + l*x))^2) := by
  let f := fun x => polarRadial p r (a + l*x)
  let g := fun x => polarTangent p r (a + l*x)
  have hc : Continuous (fun x : ℝ => (r, a + l*x)) :=
    continuous_const.prodMk (continuous_const.add (continuous_const.mul continuous_id))
  have hf : Continuous f := by simpa only [f, Function.comp_def] using (continuous_polarRadial p).comp hc
  have hg : Continuous g := by simpa only [g, Function.comp_def] using (continuous_polarTangent p).comp hc
  have hb := mul_le_mul_of_nonneg_left
    (add_le_add (cosMoment_bessel hf N) (sinMoment_bessel hg N)) (mul_nonneg hl hr)
  rw [← intervalIntegral.integral_add (f := fun x => (f x)^2) (g := fun x => (g x)^2) ((hf.pow 2).intervalIntegrable _ _)
    ((hg.pow 2).intervalIntegrable _ _), ← mul_add, ← Finset.sum_add_distrib,
    mul_left_comm (l * r) (2 / Real.pi), Finset.mul_sum] at hb
  refine le_trans ?_ hb
  apply mul_le_mul_of_nonneg_left _ (div_nonneg zero_lt_two.le Real.pi_pos.le)
  refine Finset.sum_le_sum ?_
  intro i _
  exact half_square_pair hr hl (cosMoment_polar_tangent p a l r i)

private theorem halfMoment_cont {u : ℝ → ℝ → ℝ} (hu : Continuous (Function.uncurry u))
    (i : ℕ) : Continuous (fun r => cosMoment (u r) i) := by
  unfold cosMoment
  apply continuous_half_integral
  exact hu.mul (Real.continuous_cos.comp (continuous_const.mul continuous_snd))

theorem continuous_halfFlux (p : TrigPoly) (a l : ℝ) (N : ℕ) :
    Continuous (halfFlux p a l N) := by
  have hc : Continuous (fun z : ℝ × ℝ => (z.1, a + l * z.2)) :=
    continuous_fst.prodMk (continuous_const.add (continuous_const.mul continuous_snd))
  have hu : Continuous (Function.uncurry (fun r x => polarTrace p r (a + l*x))) :=
    by unfold Function.uncurry; simpa only [Function.comp_def] using (continuous_polarTrace p).comp hc
  have hv : Continuous (Function.uncurry (fun r x => polarRadial p r (a + l*x))) :=
    by unfold Function.uncurry; simpa only [Function.comp_def] using (continuous_polarRadial p).comp hc
  unfold halfFlux
  apply continuous_const.mul
  refine continuous_finsetSum _ ?_
  intro i _
  exact continuous_const.mul ((continuous_const.mul (halfMoment_cont hu i)).mul
    (halfMoment_cont hv i))

theorem halfFlux_integral (p : TrigPoly) (a l : ℝ) (N : ℕ) :
    (∫ r in (0 : ℝ)..1, halfFlux p a l N r) =
      (2 / Real.pi) * ∑ i ∈ Finset.range N, ((i + 1 : ℕ) : ℝ) *
        (cosMoment (fun x => trigEval p (a + l*x)) i)^2 := by
  let C := fun (i : ℕ) (r : ℝ) => cosMoment (fun x => polarTrace p r (a + l*x)) i
  let D := fun (i : ℕ) (r : ℝ) => cosMoment (fun x => polarRadial p r (a + l*x)) i
  let n := fun i : ℕ => ((i + 1 : ℕ) : ℝ)
  let H := fun r => (2 / Real.pi) * ∑ i ∈ Finset.range N, n i * (C i r)^2
  have hd (r : ℝ) : HasDerivAt H (halfFlux p a l N r) r := by
    refine HasDerivAt.const_mul _ (HasDerivAt.fun_sum (u := Finset.range N)
      (A := fun i s => n i * (C i s)^2) (A' := fun i => n i * (2 * C i r * D i r)) ?_)
    intro i _
    have hv : HasDerivAt (C i) (D i r) r := cosMoment_polar_deriv p a l r i
    simpa using (hv.pow 2).const_mul (n i)
  have hzero (i : ℕ) : C i 0 = 0 := by
    have h := cosMoment_polar_tangent p a l 0 i
    rw [zero_mul, zero_mul] at h
    exact (mul_eq_zero.mp h.symm).resolve_left (neg_ne_zero.mpr
      (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)))
  have he : H 0 = 0 := by simp [H, hzero]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := H) (fun r _ => hd r)
    ((continuous_halfFlux p a l N).intervalIntegrable _ _), he, sub_zero]
  simp only [H, C, n, polarTrace_one]

end SteklovOdd
