import Spine.HalfPolar
import Spine.HalfBessel
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-! Radial differentiation and angular integration by parts for the
cosine moments of a harmonic polynomial on a rescaled sector. -/

namespace SteklovOdd

open MeasureTheory OMA.S_disk_minimization_conjecture_odd_stecklov_neumann

private theorem cosMoment_radial_sum (p : TrigPoly) (a l : ℝ) (i : ℕ) (w : ℕ → ℝ) :
    cosMoment (fun x => ∑ n ∈ angularSupport p, w n * radialCoeff p (a + l * x) n) i =
      ∑ n ∈ angularSupport p, w n * cosMoment (fun x => radialCoeff p (a + l * x) n) i := by
  let k := ((i + 1 : ℕ) : ℝ)
  have ha : Continuous (fun x : ℝ => a + l * x) :=
    continuous_const.add (continuous_const.mul continuous_id)
  have hk : Continuous (fun x : ℝ => Real.cos (k * x)) :=
    Real.continuous_cos.comp (continuous_const.mul continuous_id)
  have hc (n : ℕ) : Continuous (fun x : ℝ =>
      w n * (radialCoeff p (a + l * x) n * Real.cos (k * x))) :=
    continuous_const.mul (((continuous_radialCoeff_angle p n).comp ha).mul hk)
  simp only [cosMoment, Finset.sum_mul, mul_assoc]
  rw [intervalIntegral.integral_finsetSum (s := angularSupport p)
    (f := fun n x => w n * (radialCoeff p (a + l * x) n * Real.cos (k * x)))
    (fun n _ => (hc n).intervalIntegrable _ _)]
  simp only [intervalIntegral.integral_const_mul, k]

theorem cosMoment_polar_deriv (p : TrigPoly) (a l r : ℝ) (i : ℕ) :
    HasDerivAt (fun s => cosMoment (fun x => polarTrace p s (a + l * x)) i)
      (cosMoment (fun x => polarRadial p r (a + l * x)) i) r := by
  let b (n : ℕ) := cosMoment (fun x => radialCoeff p (a + l * x) n) i
  have ht : (fun s => cosMoment (fun x => polarTrace p s (a + l * x)) i) =
      fun s => ∑ n ∈ angularSupport p, s ^ n * b n := by
    funext s
    exact cosMoment_radial_sum p a l i (fun n => s ^ n)
  have hr : cosMoment (fun x => polarRadial p r (a + l * x)) i =
      ∑ n ∈ angularSupport p, radialMonomial n r * b n :=
    cosMoment_radial_sum p a l i (fun n => radialMonomial n r)
  rw [ht, hr]
  exact HasDerivAt.fun_sum (u := angularSupport p) (A := fun n s => s ^ n * b n)
    (A' := fun n => radialMonomial n r * b n)
    (fun n _ => (hasDerivAt_pow n r).mul_const (b n))

private theorem sinMoment_of_deriv {f g : ℝ → ℝ} (hd : ∀ x, HasDerivAt f (g x) x)
    (hg : Continuous g) (i : ℕ) :
    sinMoment g i = -((i + 1 : ℕ) : ℝ) * cosMoment f i := by
  let k := ((i + 1 : ℕ) : ℝ)
  have hs (x : ℝ) : HasDerivAt (fun y => Real.sin (k * y)) (k * Real.cos (k * x)) x := by
    rw [mul_comm k (Real.cos _)]
    simpa only [mul_one] using ((hasDerivAt_id' x).const_mul k).sin
  have hc : Continuous (fun x : ℝ => k * Real.cos (k * x)) :=
    continuous_const.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id))
  have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (a := (0 : ℝ)) (b := Real.pi) (u := fun x => Real.sin (k * x)) (v := f)
    (u' := fun x => k * Real.cos (k * x)) (v' := g)
    (fun x _ => hs x) (fun x _ => hd x)
    (hc.intervalIntegrable _ _) (hg.intervalIntegrable _ _)
  have hπ : Real.sin (k * Real.pi) = 0 := Real.sin_nat_mul_pi (i + 1)
  have hl (x : ℝ) : Real.sin (k * x) * g x = g x * Real.sin (k * x) := mul_comm _ _
  have hr (x : ℝ) : k * Real.cos (k * x) * f x = k * (f x * Real.cos (k * x)) := by ring
  simp only [hl, hr, hπ, mul_zero, Real.sin_zero, zero_mul, sub_zero, zero_sub,
    intervalIntegral.integral_const_mul] at h
  rw [neg_mul]
  exact h

theorem cosMoment_polar_tangent (p : TrigPoly) (a l r : ℝ) (i : ℕ) :
    r * l * sinMoment (fun x => polarTangent p r (a + l * x)) i =
      -((i + 1 : ℕ) : ℝ) * cosMoment (fun x => polarTrace p r (a + l * x)) i := by
  have ht : Continuous (fun x : ℝ => polarTangent p r (a + l * x)) := by
    have hc : Continuous (fun x : ℝ => (r, a + l * x)) :=
      continuous_const.prodMk (continuous_const.add (continuous_const.mul continuous_id))
    simpa only [Function.comp_def] using (continuous_polarTangent p).comp hc
  have hg : Continuous (fun x : ℝ => r * l * polarTangent p r (a + l * x)) :=
    continuous_const.mul ht
  rw [← sinMoment_of_deriv (f := fun x => polarTrace p r (a + l * x))
    (g := fun x => r * l * polarTangent p r (a + l * x))
    (hasDerivAt_polarTrace_angle p a l r) hg i]
  simp only [sinMoment, mul_assoc, intervalIntegral.integral_const_mul]

end SteklovOdd
