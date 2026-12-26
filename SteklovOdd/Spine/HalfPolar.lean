import Spine.AngularPositive
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-! Polynomial harmonic extension in polar coordinates. Both components
of the gradient are defined continuously even at radius zero. -/

namespace SteklovOdd

open OMA.S_disk_minimization_conjecture_odd_stecklov_neumann

noncomputable def polarTrace (p : TrigPoly) (r x : ℝ) : ℝ :=
  ∑ n ∈ angularSupport p, r ^ n * radialCoeff p x n

noncomputable def polarRadial (p : TrigPoly) (r x : ℝ) : ℝ :=
  radialComponent (angularSupport p) (radialCoeff p x) r

noncomputable def polarTangent (p : TrigPoly) (r x : ℝ) : ℝ :=
  radialComponent (angularSupport p) (tangentialCoeff p x) r

theorem polarTrace_one (p : TrigPoly) (x : ℝ) : polarTrace p 1 x = trigEval p x := by
  have hc : (∑ n ∈ angularSupport p, p.1 n * Real.cos (n * x)) =
      p.1.sum (fun n a => a * Real.cos ((n : ℝ) * x)) :=
    (Finsupp.sum_of_support_subset p.1
      (show p.1.support ⊆ angularSupport p from Finset.subset_union_left)
      (fun n a => a * Real.cos ((n : ℝ) * x)) (by simp)).symm
  have hs : (∑ n ∈ angularSupport p, sineCoeff p n * Real.sin (n * x)) =
      p.2.sum (fun n b => b * Real.sin (((n + 1 : ℕ) : ℝ) * x)) := by
    calc
      _ = ∑ n ∈ p.2.support.image Nat.succ, sineCoeff p n * Real.sin (n * x) := by
        symm
        refine Finset.sum_subset (show p.2.support.image Nat.succ ⊆ angularSupport p from
          Finset.subset_union_right) ?_
        intro n _ hn
        cases n with
        | zero => simp [sineCoeff]
        | succ j =>
          have hj : j ∉ p.2.support := fun h => hn (Finset.mem_image_of_mem Nat.succ h)
          simp [sineCoeff, Finsupp.notMem_support_iff.mp hj]
      _ = _ := by
        rw [Finset.sum_image (g := Nat.succ) (fun _ _ _ _ h => Nat.succ.inj h)]
        simp [Finsupp.sum, sineCoeff]
  simp only [polarTrace, one_pow, one_mul, radialCoeff, Finset.sum_add_distrib, hc, hs, trigEval]

theorem continuous_radialCoeff_angle (p : TrigPoly) (n : ℕ) :
    Continuous (fun x : ℝ => radialCoeff p x n) := by
  have h : Continuous (fun x : ℝ => (n : ℝ) * x) := continuous_const.mul continuous_id
  exact (continuous_const.mul (Real.continuous_cos.comp h)).add
    (continuous_const.mul (Real.continuous_sin.comp h))

theorem continuous_tangentialCoeff_angle (p : TrigPoly) (n : ℕ) :
    Continuous (fun x : ℝ => tangentialCoeff p x n) := by
  have h : Continuous (fun x : ℝ => (n : ℝ) * x) := continuous_const.mul continuous_id
  exact (continuous_const.mul (Real.continuous_cos.comp h)).sub
    (continuous_const.mul (Real.continuous_sin.comp h))

theorem continuous_polarTrace (p : TrigPoly) :
    Continuous (fun z : ℝ × ℝ => polarTrace p z.1 z.2) := by
  unfold polarTrace
  refine continuous_finsetSum _ ?_
  intro n _
  exact (continuous_fst.pow n).mul ((continuous_radialCoeff_angle p n).comp continuous_snd)

theorem continuous_polarRadial (p : TrigPoly) :
    Continuous (fun z : ℝ × ℝ => polarRadial p z.1 z.2) := by
  unfold polarRadial radialComponent radialMonomial
  refine continuous_finsetSum _ ?_
  intro n _
  exact (continuous_const.mul (continuous_fst.pow (n - 1))).mul
    ((continuous_radialCoeff_angle p n).comp continuous_snd)

theorem continuous_polarTangent (p : TrigPoly) :
    Continuous (fun z : ℝ × ℝ => polarTangent p z.1 z.2) := by
  unfold polarTangent radialComponent radialMonomial
  refine continuous_finsetSum _ ?_
  intro n _
  exact (continuous_const.mul (continuous_fst.pow (n - 1))).mul
    ((continuous_tangentialCoeff_angle p n).comp continuous_snd)

private theorem hasDerivAt_radialCoeff_angle (p : TrigPoly) (a l x : ℝ) (n : ℕ) :
    HasDerivAt (fun y => radialCoeff p (a + l * y) n)
      ((n : ℝ) * l * tangentialCoeff p (a + l * x) n) x := by
  have hd : HasDerivAt (fun y => (n : ℝ) * (a + l * y)) ((n : ℝ) * l) x := by
    simpa only [mul_one] using (((hasDerivAt_id' x).const_mul l).const_add a).const_mul (n : ℝ)
  have he : (n : ℝ) * l * tangentialCoeff p (a + l * x) n =
      p.1 n * (-Real.sin (n * (a + l * x)) * (n * l)) +
      sineCoeff p n * (Real.cos (n * (a + l * x)) * (n * l)) := by
    unfold tangentialCoeff
    ring
  rw [he]
  exact (hd.cos.const_mul (p.1 n)).add (hd.sin.const_mul (sineCoeff p n))

theorem hasDerivAt_polarTrace_angle (p : TrigPoly) (a l r x : ℝ) :
    HasDerivAt (fun y => polarTrace p r (a + l * y))
      (r * l * polarTangent p r (a + l * x)) x := by
  have he (n : ℕ) : r * l * (radialMonomial n r * tangentialCoeff p (a + l * x) n) =
      r ^ n * ((n : ℝ) * l * tangentialCoeff p (a + l * x) n) := by
    cases n with
    | zero => simp [radialMonomial]
    | succ n =>
      rw [radialMonomial, Nat.succ_sub_one, pow_succ]
      ring
  unfold polarTrace polarTangent radialComponent
  rw [Finset.mul_sum]
  simp only [he]
  exact HasDerivAt.fun_sum (u := angularSupport p)
    (A := fun n y => r ^ n * radialCoeff p (a + l * y) n)
    (fun n _ => (hasDerivAt_radialCoeff_angle p a l x n).const_mul (r ^ n))

end SteklovOdd
