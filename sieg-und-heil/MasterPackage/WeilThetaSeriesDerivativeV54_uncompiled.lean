import MasterPackage.WeilThetaMomentDerivativeV53_uncompiled
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.NumberTheory.ModularForms.JacobiTheta.TwoVariable

set_option autoImplicit false
noncomputable section

open Set
open scoped BigOperators Topology

namespace MasterPackage.WeilThetaSeriesDerivativeV54

open Complex
open WeilXiThetaSplitV50
open WeilXiThetaEnvelopeV50
open WeilXiThetaPolynomialV50
open WeilThetaMomentDerivativeV53

/-!
SOURCE ONLY — UNCOMPILED.

Derive an explicit uniform derivative envelope for the Jacobi-theta
remainder directly from Mathlib's native two-variable theta series.

The native Fréchet derivative is a sum of the differentiated Fourier
terms. Its termwise norm is bounded by
  3*pi*|n|^2*exp(-pi*t*n^2).
For t>=1 this is dominated by the fixed summable t=1 majorant.
The chain z -> (0, I*z), followed by restriction to the real axis,
gives the derivative of thetaRemainder(t)=jacobiTheta(I*t)-1.

The quotient rule then gives a uniform derivative bound for V50's
thetaPrefactor(t)=thetaRemainder(t)/(2*t). This removes the previously
abstract prefactor derivative envelope from the moment-density problem.

The logarithmic polynomial weight and its derivative are handled in
the next receiving layer. No numerical data or RH assumption is used.
-/

/-- Absolute Fourier majorant for the tau derivative of the theta series. -/
def thetaSeriesDerivativeTerm (t : ℝ) (n : ℤ) : ℝ :=
  (|n| ^ 2 : ℝ) * Real.exp (-Real.pi * (n : ℝ)^2 * t)

/-- The t=1 summable majorant, multiplied by the native factor 3*pi. -/
def thetaDerivativeMajorant : ℝ :=
  3*Real.pi * ∑' n : ℤ, thetaSeriesDerivativeTerm 1 n

theorem thetaSeriesDerivativeTerm_nonneg (t : ℝ) (n : ℤ) :
    0 ≤ thetaSeriesDerivativeTerm t n := by
  unfold thetaSeriesDerivativeTerm
  positivity

theorem summable_thetaSeriesDerivativeTerm (t : ℝ) (ht : 0<t) :
    Summable (thetaSeriesDerivativeTerm t) := by
  unfold thetaSeriesDerivativeTerm
  simpa [mul_assoc, mul_comm, mul_left_comm, Int.cast_abs] using
    (summable_pow_mul_jacobiTheta₂_term_bound (0:ℝ) ht 2)

theorem summable_thetaDerivativeMajorantTerm :
    Summable (thetaSeriesDerivativeTerm 1) :=
  summable_thetaSeriesDerivativeTerm 1 one_pos

theorem thetaSeriesDerivativeTerm_mono_time
    (t : ℝ) (ht : 1≤t) (n : ℤ) :
    thetaSeriesDerivativeTerm t n ≤ thetaSeriesDerivativeTerm 1 n := by
  unfold thetaSeriesDerivativeTerm
  apply mul_le_mul_of_nonneg_left
  · apply Real.exp_le_exp.mpr
    have hn : 0≤(n:ℝ)^2 := sq_nonneg _
    nlinarith [mul_nonneg (Real.pi_pos.le) (mul_nonneg hn (sub_nonneg.mpr ht))]
  · positivity

theorem thetaDerivativeMajorant_nonneg :
    0≤thetaDerivativeMajorant := by
  unfold thetaDerivativeMajorant
  have hs := summable_thetaDerivativeMajorantTerm
  exact mul_nonneg (by positivity) (tsum_nonneg fun n => thetaSeriesDerivativeTerm_nonneg 1 n)

theorem thetaSeriesDerivative_tsum_bound (t : ℝ) (ht : 1≤t) :
    (∑' n : ℤ, thetaSeriesDerivativeTerm t n) ≤
      (∑' n : ℤ, thetaSeriesDerivativeTerm 1 n) := by
  exact Summable.tsum_le_tsum
    (fun n => thetaSeriesDerivativeTerm_mono_time t ht n)
    (summable_thetaSeriesDerivativeTerm t (by linarith))
    summable_thetaDerivativeMajorantTerm

/-- The complex derivative of z |-> theta(I*z)-1, expressed through the
    native two-variable Fréchet derivative at (0,I*z). -/
def thetaRemainderComplex (z : ℂ) : ℂ :=
  jacobiTheta₂ 0 (Complex.I*z)-1

def thetaRemainderComplexDerivative (z : ℂ) : ℂ :=
  (jacobiTheta₂_fderiv 0 (Complex.I*z)) (0,Complex.I)

theorem thetaRemainderComplex_hasDerivAt
    (z : ℂ) (hz : 0<z.re) :
    HasDerivAt thetaRemainderComplex
      (thetaRemainderComplexDerivative z) z := by
  have hτ : 0<(Complex.I*z).im := by
    simpa using hz
  have hTheta := hasFDerivAt_jacobiTheta₂ 0 hτ
  have hPath :
      HasFDerivAt (fun w : ℂ => (0:ℂ,Complex.I*w)) _ z := by
    simpa using (hasFDerivAt_const (0:ℂ) z).prodMk
      (hasDerivAt_const_mul (x:=z) Complex.I).hasFDerivAt
  have hComp := hTheta.comp z hPath
  have hSub := hComp.hasDerivAt.sub_const (1:ℂ)
  simpa [thetaRemainderComplex,thetaRemainderComplexDerivative] using hSub

/-- Fixed majorant for the derivative of thetaRemainder on t>=1. -/
theorem thetaRemainderComplexDerivative_norm_bound
    (t : ℝ) (ht : 1≤t) :
    ‖thetaRemainderComplexDerivative (t:ℂ)‖≤thetaDerivativeMajorant := by
  have ht0 : 0<t := by linarith
  have hτ : 0<(Complex.I*(t:ℂ)).im := by simpa using ht0
  let f : ℤ → ℂ × ℂ →L[ℂ] ℂ :=
    fun n => jacobiTheta₂_term_fderiv n 0 (Complex.I*(t:ℂ))
  have hs : Summable f :=
    (summable_jacobiTheta₂_term_fderiv_iff 0 (Complex.I*(t:ℂ))).2 hτ
  have hnorm := norm_tsum_le_tsum_norm hs
  have hterm (n : ℤ) :
      ‖f n‖≤3*Real.pi*thetaSeriesDerivativeTerm t n := by
    have h0 := norm_jacobiTheta₂_term_fderiv_le n 0 (Complex.I*(t:ℂ))
    have h1 : ‖jacobiTheta₂_term n 0 (Complex.I*(t:ℂ))‖ ≤
        Real.exp (-Real.pi*((n:ℝ)^2)*t) := by
      have hh := norm_jacobiTheta₂_term_le
        (S:=0) (T:=t) ht0 (by simp) (by simp) n
      simpa [Complex.mul_re,Complex.I_re,Complex.I_im,
        mul_assoc,mul_comm,mul_left_comm] using hh
    calc
      _ ≤ 3*Real.pi*|n|^2*
          ‖jacobiTheta₂_term n 0 (Complex.I*(t:ℂ))‖ := h0
      _ ≤ 3*Real.pi*thetaSeriesDerivativeTerm t n := by
        unfold thetaSeriesDerivativeTerm
        gcongr
        exact h1
  have hmaj : Summable (fun n : ℤ =>
      3*Real.pi*thetaSeriesDerivativeTerm t n) :=
    (summable_thetaSeriesDerivativeTerm t ht0).mul_left (3*Real.pi)
  have hsum := Summable.tsum_le_tsum hterm hs.norm hmaj
  calc
    _ ≤ ‖jacobiTheta₂_fderiv 0 (Complex.I*(t:ℂ))‖ *
        ‖(0:ℂ,Complex.I)‖ := ContinuousLinearMap.le_opNorm _ _
    _ = ‖jacobiTheta₂_fderiv 0 (Complex.I*(t:ℂ))‖ := by norm_num
    _ ≤ ∑' n : ℤ, ‖f n‖ := by
      simpa [jacobiTheta₂_fderiv,f] using hnorm
    _ ≤ 3*Real.pi *
        (∑' n : ℤ,thetaSeriesDerivativeTerm t n) := by
      simpa [tsum_mul_left] using hsum
    _ ≤ thetaDerivativeMajorant := by
      unfold thetaDerivativeMajorant
      exact mul_le_mul_of_nonneg_left
        (thetaSeriesDerivative_tsum_bound t ht)
        (by positivity)

/-- Restrict the complex analytic derivative to the real parameter line. -/
theorem thetaRemainder_hasDerivAt
    (t : ℝ) (ht : 1≤t) :
    HasDerivAt thetaRemainder
      (thetaRemainderComplexDerivative (t:ℂ)) t := by
  have h := thetaRemainderComplex_hasDerivAt (t:ℂ) (by exact_mod_cast (show 0<t by linarith))
  have hreal := h.comp_ofReal
  have heq : (fun x : ℝ => thetaRemainderComplex (x:ℂ))=thetaRemainder := by
    funext x
    simp [thetaRemainderComplex,thetaRemainder,jacobiTheta_eq_jacobiTheta₂]
  rw [← heq]
  exact hreal

theorem thetaRemainderDerivative_norm_bound
    (t : ℝ) (ht : 1≤t) :
    ‖thetaRemainderComplexDerivative (t:ℂ)‖≤thetaDerivativeMajorant :=
  thetaRemainderComplexDerivative_norm_bound t ht

/-- Quotient-rule derivative of the V50 theta prefactor. -/
def thetaPrefactorDerivative (t : ℝ) : ℂ :=
  (thetaRemainderComplexDerivative (t:ℂ)*(2*(t:ℂ))-
    thetaRemainder t*2)/(2*(t:ℂ))^2

theorem thetaPrefactor_hasDerivAt
    (t : ℝ) (ht : 1≤t) :
    HasDerivAt thetaPrefactor (thetaPrefactorDerivative t) t := by
  have ht0 : t≠0 := by linarith
  have hR := thetaRemainder_hasDerivAt t ht
  have hden : HasDerivAt (fun x : ℝ => 2*(x:ℂ)) 2 t := by
    simpa using (ofRealCLM.hasDerivAt t).const_mul (2:ℂ)
  have hden0 : (2*(t:ℂ))≠0 := by
    exact mul_ne_zero (by norm_num) (by exact_mod_cast ht0)
  have h := hR.div hden hden0
  simpa [thetaPrefactor,thetaPrefactorDerivative] using h

/-- The V50 exponential envelope bounds the theta remainder by four. -/
theorem thetaRemainder_norm_le_four (t : ℝ) (ht : 1≤t) :
    ‖thetaRemainder t‖≤4 := by
  have h := THETA_REMAINDER_DECAY t ht
  have he : Real.exp (-t)≤1 :=
    Real.exp_le_one_iff.mpr (by linarith)
  calc
    _ ≤ 4*Real.exp (-t) := h
    _ ≤ 4 := mul_le_mul_of_nonneg_left he (by norm_num)

/-- Explicit derivative envelope for the prefactor on the entire moment
    integration range [1,T]. -/
def thetaPrefactorDerivativeBound : ℝ :=
  thetaDerivativeMajorant/2+2

theorem thetaPrefactorDerivativeBound_nonneg :
    0≤thetaPrefactorDerivativeBound := by
  unfold thetaPrefactorDerivativeBound
  exact add_nonneg
    (div_nonneg thetaDerivativeMajorant_nonneg (by norm_num))
    (by norm_num)

theorem thetaPrefactor_derivative_norm_bound
    (t : ℝ) (ht : 1≤t) :
    ‖thetaPrefactorDerivative t‖≤thetaPrefactorDerivativeBound := by
  have hR' := thetaRemainderDerivative_norm_bound t ht
  have hR := thetaRemainder_norm_le_four t ht
  have hden : ‖(2:ℂ)*(t:ℂ)‖=2*t := by
    simp [norm_mul,Complex.norm_ofReal,Real.norm_eq_abs,abs_of_nonneg (by linarith)]
  have hnum :
      ‖thetaRemainderComplexDerivative (t:ℂ)*(2*(t:ℂ))-
        thetaRemainder t*2‖ ≤
        thetaDerivativeMajorant*(2*t)+4*2 := by
    calc
      _ ≤ ‖thetaRemainderComplexDerivative (t:ℂ)*(2*(t:ℂ))‖+
        ‖thetaRemainder t*2‖ := norm_sub_le _ _
      _ = ‖thetaRemainderComplexDerivative (t:ℂ)‖*(2*t)+
        ‖thetaRemainder t‖*2 := by
          rw [norm_mul,norm_mul,hden]
          simp [Complex.norm_ofReal,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ)<2)]
      _ ≤ thetaDerivativeMajorant*(2*t)+4*2 := by
        have htime : 0≤2*t := by positivity
        have hder := mul_le_mul_of_nonneg_right hR' htime
        have hrem := mul_le_mul_of_nonneg_right hR (by norm_num : (0:ℝ)≤2)
        exact add_le_add hder hrem
  unfold thetaPrefactorDerivative thetaPrefactorDerivativeBound
  rw [norm_div]
  have hden2 : ‖(2*(t:ℂ))^2‖=(2*t)^2 := by rw [norm_pow,hden]
  rw [hden2]
  have hratio :
      (thetaDerivativeMajorant*(2*t)+8)/(2*t)^2 ≤
        thetaDerivativeMajorant/2+2 := by
    have htpos : 0<2*t := by positivity
    have h1 : thetaDerivativeMajorant*(2*t)/(2*t)^2 =
        thetaDerivativeMajorant/(2*t) := by field_simp
    have h2 : (8:ℝ)/(2*t)^2 ≤ 2 := by
      apply (div_le_iff₀ (by positivity : 0<(2*t)^2)).2
      nlinarith [sq_nonneg (t-1)]
    rw [add_div,h1]
    have h3 : thetaDerivativeMajorant/(2*t)≤thetaDerivativeMajorant/2 :=
      div_le_div_of_nonneg_left thetaDerivativeMajorant_nonneg
        (by norm_num : (0:ℝ)<2) (by linarith)
    linarith
  exact (div_le_div_of_nonneg_right hnum (by positivity)).trans hratio

/-- V53 can now receive a theoremically bounded prefactor derivative;
    the log-weight derivative remains the separate moment-index factor. -/
structure ThetaMomentPrefactorEnvelope (T : ℝ) where
  T_ge_one : 1≤T
  prefactor_bound : ∀ t, t∈Set.Icc (1:ℝ) T →
    ‖thetaPrefactor t‖≤2
  prefactor_derivative_bound : ∀ t, t∈Set.Icc (1:ℝ) T →
    ‖thetaPrefactorDerivative t‖≤thetaPrefactorDerivativeBound

def thetaMomentPrefactorEnvelope (T : ℝ) (hT : 1≤T) :
    ThetaMomentPrefactorEnvelope T where
  T_ge_one := hT
  prefactor_bound := by
    intro t ht
    exact THETA_PREFACTOR_LE_TWO t ht.1
  prefactor_derivative_bound := by
    intro t ht
    exact thetaPrefactor_derivative_norm_bound t ht.1

end MasterPackage.WeilThetaSeriesDerivativeV54

#print axioms MasterPackage.WeilThetaSeriesDerivativeV54.thetaRemainderComplex_hasDerivAt
#print axioms MasterPackage.WeilThetaSeriesDerivativeV54.thetaRemainderComplexDerivative_norm_bound
#print axioms MasterPackage.WeilThetaSeriesDerivativeV54.thetaPrefactor_hasDerivAt
#print axioms MasterPackage.WeilThetaSeriesDerivativeV54.thetaPrefactor_derivative_norm_bound
