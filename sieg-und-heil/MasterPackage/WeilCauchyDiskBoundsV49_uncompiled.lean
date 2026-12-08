import MasterPackage.WeilContourSampleCertificateV48_uncompiled
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.MeanValue

set_option autoImplicit false
noncomputable section

open Metric Set Complex
open scoped BigOperators Topology

namespace MasterPackage.WeilCauchyDiskBoundsV49

open WeilContourCountV44
open WeilContourSampleCertificateV48

/-! UNCOMPILED. Literal Cauchy estimates for an entire complex
function, obtained from Mathlib's higher derivative circle formula.
A bound on the function on each required circle is the input, rather
than independent bounds on the first two derivatives. No numerical
Xi evaluator or explicit global Xi growth envelope is asserted. -/

theorem CAUCHY_ITERATED_DERIV_NORM_BOUND
    (f : ℂ → ℂ) (hf : Differentiable ℂ f)
    (z : ℂ) (r A : ℝ) (hr : 0 < r)
    (hA : ∀ w ∈ Metric.sphere z r, ‖f w‖ ≤ A)
    (k : ℕ) :
    ‖iteratedDeriv k f z‖ ≤ (k.factorial : ℝ)*A/r^k := by
  have hp (w : ℂ) (hw : w ∈ Metric.sphere z r) :
      ‖(1/(w-z)^(k+1)) • f w‖ ≤ A/r^(k+1) := by
    have hd : ‖w-z‖ = r := by
      simpa only [Metric.mem_sphere, dist_eq_norm] using hw
    rw [norm_smul,norm_div,norm_one,norm_pow,hd]
    calc
      _ ≤ (1/r^(k+1))*A :=
        mul_le_mul_of_nonneg_left (hA w hw) (by positivity)
      _ = _ := by ring
  have hc := DifferentiableOn.circleIntegral_one_div_sub_center_pow_smul
    (c := z) (f := f) hr k hf.differentiableOn
  have h := circleIntegral.norm_integral_le_of_norm_le_const
    (c := z) (R := r) (C := A/r^(k+1))
    (f := fun w : ℂ => (1/(w-z)^(k+1)) • f w) hr.le hp
  rw [hc,norm_smul] at h
  have hcoeff : ‖((2 : ℂ)*(Real.pi : ℂ)*Complex.I/(k.factorial : ℂ))‖ =
      2*Real.pi/(k.factorial : ℝ) := by
    simp [norm_div,norm_mul,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos Real.pi_pos]
  rw [hcoeff] at h
  have hfac : 0 < (k.factorial : ℝ) := by
    exact_mod_cast (Nat.factorial_pos k)
  have hpi : 0 < 2*Real.pi := by positivity
  calc
    ‖iteratedDeriv k f z‖ =
        ((k.factorial : ℝ)/(2*Real.pi))*
          ((2*Real.pi/(k.factorial : ℝ))*‖iteratedDeriv k f z‖) := by
            field_simp [hfac.ne',Real.pi_ne_zero] <;> ring
    _ ≤ ((k.factorial : ℝ)/(2*Real.pi))*
        (2*Real.pi*r*(A/r^(k+1))) :=
      mul_le_mul_of_nonneg_left h (div_nonneg hfac.le hpi.le)
    _ = _ := by
      rw [pow_succ]
      field_simp [Real.pi_ne_zero,hr.ne'] <;> ring

theorem CAUCHY_VALUE_NORM_BOUND
    (f : ℂ → ℂ) (hf : Differentiable ℂ f)
    (z : ℂ) (r A : ℝ) (hr : 0 < r)
    (hA : ∀ w ∈ Metric.sphere z r, ‖f w‖ ≤ A) :
    ‖f z‖ ≤ A := by
  simpa [iteratedDeriv_zero] using
    CAUCHY_ITERATED_DERIV_NORM_BOUND f hf z r A hr hA 0

theorem CAUCHY_FIRST_DERIV_NORM_BOUND
    (f : ℂ → ℂ) (hf : Differentiable ℂ f)
    (z : ℂ) (r A : ℝ) (hr : 0 < r)
    (hA : ∀ w ∈ Metric.sphere z r, ‖f w‖ ≤ A) :
    ‖deriv f z‖ ≤ A/r := by
  simpa [iteratedDeriv_one] using
    CAUCHY_ITERATED_DERIV_NORM_BOUND f hf z r A hr hA 1

theorem CAUCHY_SECOND_DERIV_NORM_BOUND
    (f : ℂ → ℂ) (hf : Differentiable ℂ f)
    (z : ℂ) (r A : ℝ) (hr : 0 < r)
    (hA : ∀ w ∈ Metric.sphere z r, ‖f w‖ ≤ A) :
    ‖deriv (deriv f) z‖ ≤ 2*A/r^2 := by
  have he : iteratedDeriv 2 f = deriv (deriv f) := by
    change iteratedDeriv (1+1) f = _
    rw [iteratedDeriv_succ,iteratedDeriv_one]
  have h := CAUCHY_ITERATED_DERIV_NORM_BOUND f hf z r A hr hA 2
  rw [he] at h
  simpa [Nat.factorial] using h

/-- Uniform error on the circle controls the derivative error at its
center. Pointwise approximations without a holomorphic approximant
do not suffice for this conclusion. -/
theorem CAUCHY_HOLOMORPHIC_APPROXIMATION_ERROR
    (f g : ℂ → ℂ) (hf : Differentiable ℂ f) (hg : Differentiable ℂ g)
    (z : ℂ) (r E : ℝ) (hr : 0 < r)
    (hE : ∀ w ∈ Metric.sphere z r, ‖g w-f w‖ ≤ E) :
    ‖g z-f z‖ ≤ E ∧
      ‖deriv g z-deriv f z‖ ≤ E/r := by
  have h0 := CAUCHY_VALUE_NORM_BOUND (g-f) (hg.sub hf) z r E hr hE
  have h1 := CAUCHY_FIRST_DERIV_NORM_BOUND (g-f) (hg.sub hf) z r E hr hE
  rw [deriv_sub (hg z) (hf z)] at h1
  exact ⟨h0,h1⟩

theorem contourSegment_mem_realSegment (a b : ℂ) (u : ℝ)
    (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    CountRectangle.segment a b u ∈ segment ℝ a b := by
  rw [segment_eq_image']
  exact ⟨u,hu,by simp [CountRectangle.segment,Complex.real_smul]⟩

theorem contourSegment_norm_sub (a b : ℂ) (u v : ℝ) :
    ‖CountRectangle.segment a b u-CountRectangle.segment a b v‖ =
      ‖b-a‖*|u-v| := by
  unfold CountRectangle.segment
  rw [show a+(u : ℂ)*(b-a)-(a+(v : ℂ)*(b-a)) =
      ((u-v : ℝ) : ℂ)*(b-a) by push_cast <;> ring]
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_comm]

/-- Apply the complex mean-value inequality on the actual convex
line segment. The path parameter contributes precisely its length. -/
theorem EDGE_VARIATION_OF_COMPLEX_DERIV_BOUND
    (f : ℂ → ℂ) (hf : Differentiable ℂ f)
    (a b : ℂ) (B : ℝ)
    (hB : ∀ u ∈ Set.Icc (0 : ℝ) 1,
      ‖deriv f (CountRectangle.segment a b u)‖ ≤ B)
    (u : ℝ) (hu : u ∈ Set.Icc (0 : ℝ) 1)
    (v : ℝ) (hv : v ∈ Set.Icc (0 : ℝ) 1) :
    ‖f (CountRectangle.segment a b u)-f (CountRectangle.segment a b v)‖ ≤
      (‖b-a‖*B)*|u-v| := by
  have hB' : ∀ z ∈ segment ℝ a b, ‖deriv f z‖ ≤ B := by
    intro z hz
    rw [segment_eq_image'] at hz
    obtain ⟨t,ht,rfl⟩ := hz
    simpa [CountRectangle.segment,Complex.real_smul] using hB t ht
  have h := Convex.norm_image_sub_le_of_norm_deriv_le
    (fun z (_ : z ∈ segment ℝ a b) => hf z) hB'
    (convex_segment ℝ a b)
    (contourSegment_mem_realSegment a b v hv)
    (contourSegment_mem_realSegment a b u hu)
  rw [contourSegment_norm_sub] at h
  exact h.trans_eq (by ring)

/-- One disk envelope supplies every analytic variation bound needed
by V48. Circles are centered along the full edge, including endpoints. -/
structure EdgeDiskEnvelope (a b : ℂ) where
  r : ℝ
  r_pos : 0 < r
  A : ℝ
  A_nonneg : 0 ≤ A
  bound : ∀ u ∈ Set.Icc (0 : ℝ) 1,
    ∀ w ∈ Metric.sphere (CountRectangle.segment a b u) r,
      ‖principalXi w‖ ≤ A

namespace EdgeDiskEnvelope
variable {a b : ℂ} (D : EdgeDiskEnvelope a b)

def B1 : ℝ := D.A/D.r
def B2 : ℝ := 2*D.A/D.r^2
def L0 : ℝ := ‖b-a‖*D.B1
def L1 : ℝ := ‖b-a‖*D.B2

theorem B1_nonneg : 0 ≤ D.B1 := div_nonneg D.A_nonneg D.r_pos.le

theorem B2_nonneg : 0 ≤ D.B2 :=
  div_nonneg (mul_nonneg (by norm_num) D.A_nonneg) (sq_nonneg _)

theorem L0_nonneg : 0 ≤ D.L0 := mul_nonneg (norm_nonneg _) D.B1_nonneg

theorem L1_nonneg : 0 ≤ D.L1 := mul_nonneg (norm_nonneg _) D.B2_nonneg

theorem DERIV_BOUND (u : ℝ) (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    ‖edgeDerivative a b u‖ ≤ D.B1 :=
  CAUCHY_FIRST_DERIV_NORM_BOUND principalXi principalXi_differentiable
    _ D.r D.A D.r_pos (D.bound u hu)

theorem SECOND_DERIV_BOUND (u : ℝ) (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    ‖deriv (deriv principalXi) (CountRectangle.segment a b u)‖ ≤ D.B2 :=
  CAUCHY_SECOND_DERIV_NORM_BOUND principalXi principalXi_differentiable
    _ D.r D.A D.r_pos (D.bound u hu)

theorem XI_VARIATION (u : ℝ) (hu : u ∈ Set.Icc (0 : ℝ) 1)
    (v : ℝ) (hv : v ∈ Set.Icc (0 : ℝ) 1) :
    ‖edgeXi a b u-edgeXi a b v‖ ≤ D.L0*|u-v| :=
  EDGE_VARIATION_OF_COMPLEX_DERIV_BOUND principalXi principalXi_differentiable
    a b D.B1 D.DERIV_BOUND u hu v hv

theorem DERIV_VARIATION (u : ℝ) (hu : u ∈ Set.Icc (0 : ℝ) 1)
    (v : ℝ) (hv : v ∈ Set.Icc (0 : ℝ) 1) :
    ‖edgeDerivative a b u-edgeDerivative a b v‖ ≤ D.L1*|u-v| :=
  EDGE_VARIATION_OF_COMPLEX_DERIV_BOUND (deriv principalXi)
    principalXi_differentiable.deriv a b D.B2 D.SECOND_DERIV_BOUND u hu v hv

end EdgeDiskEnvelope
end MasterPackage.WeilCauchyDiskBoundsV49
