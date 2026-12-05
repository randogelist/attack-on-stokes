import Spine.Bridges.QFAAdmissionSupercritical
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! # O1/M3: signed cascade and cutoff-independent temporal absorption

Let m=d-4>0, rho=2*pi*|xi|, and use the exact physical Fourier field.
The finite spectral cutoff energy of the high modes H_R, gradient
energy Z_R, and signed flux Phi_R satisfy on paper

    H_R' + 2 nu Z_R <= Phi_R,
    Phi_R = -2 integral (u tensor u) : grad P_{<=R} u.

Here the high inequality is the subtraction of the low-pass energy
inequality from the native strong energy inequality, not a purported
energy equality for an arbitrary weak path.

The low-pass equality has the following native analytic route.
A Schwartz test with compact frequency support away from zero and
with transverse spectrum f is the divergence of a Schwartz
antisymmetric tensor: its Fourier tensor has entries
  (xi_j f_i - xi_i f_j)/(2*pi*i*|xi|^2).
Compact spacetime cutoffs on that tensor preserve divergence-free
vector testing identically. Real parts give real test fields.
The same weighted Holder argument used in the planar residual
extends in finite dimension, so these tests obey the native momentum
equation. Such tests are dense in the L2 transverse Fourier band
(by restriction away from zero and boundary, approximation of
smooth compact spectra, and smooth Leray projection away from zero).
The derivative of the band-limited weak momentum pairing is bounded
by C(d,R)*(||a||_2^2+nu*||a||_2)*||test||_2, since band-limited first
derivatives are bounded in L-infinity and second derivatives in L2.
Thus the low-pass field is locally absolutely continuous as an L2
field. Its Hilbert energy chain rule gives the low-pass equality.
The preceding is an on-paper route, NOT a compiled native adapter.

Integrating the high inequality against m R^(m-1) on 0<R<L gives
  M_L' + 2 nu D_L <= F_L,
  M_L = integral min(rho,L)^m |uhat|^2,
  D_L = integral rho^2 min(rho,L)^m |uhat|^2,
  F_L = m integral_0^L R^(m-1) Phi_R dR.
All finite truncations use only the ordinary energy/dissipation
budget. In particular F_L is locally integrable, since
|Phi_R| <= C_d R^(1+d/2)||a||_2^3.
The layer-cake identities follow from Tonelli for nonnegative
energy quantities; F_L uses the signed, finite-scale integral.

Use w(t)=(t/T)^(m+1), w'(t)=(m+1)/T*(t/T)^m. The nonnegative
terminal moment may be discarded, and the zero initial weight
kills the initial truncated moment. Distributional time testing
can be justified by nonnegative compact time cutoffs approaching
this weight, dropping the negative terminal-cutoff derivative.
The lemma below gives the pointwise temporal absorption
  w' M_L <= nu*w D_L + B E(t),
where B=nu*kappa^(m+2), kappa=sqrt((m+1)/(nu*T)).
Thus
  nu integral_0^T w D_L <= integral_0^T w F_L + B*T*||a||_2^2.

If Q_{d,nu,T}(a)>eta then one original path has critical charge
>=eta almost everywhere. Monotone convergence in D_L gives
  liminf_{L->infty} (1/T) integral_0^T w F_L
    >= nu*eta/(m+2) - B*||a||_2^2.
The path is selected once, independently of L. Infinite critical
charge is retained in this limiting inequality.

This is a necessary nonlinear transfer budget, not an upper bound
on the flux and not a proof of supercritical admission. The native
low-pass identity, layer-cake/time integration and limit port still
require formal validation. The Lean declarations here concern the
exact finite-cutoff absorption and its scalar receiving estimate.
No local build or A-tier promotion is asserted.
-/

set_option autoImplicit false

namespace AttackOnStokes.Bridges.QFAAdmissionSignedCascade

open MeasureTheory Set Filter
open scoped ENNReal Topology
open D3_QFB.EnergyPath WeakQFDimensional
open QFAAdmissionO1 QFAAdmissionGradient

noncomputable section

/-- Elementary cutoff-uniform inequality. x is normalized time;
k is the viscosity-dependent wave number. -/
theorem normalized_absorption (m : ℕ) {x r L k : ℝ}
    (hx : 0 ≤ x) (hx1 : x ≤ 1) (hr : 0 ≤ r)
    (hL : 0 ≤ L) (hk : 0 ≤ k) :
    k^2*(x*min r L)^m ≤
      x*r^2*(x*min r L)^m+k^(m+2) := by
  have hw : 0 ≤ (x*min r L)^m :=
    pow_nonneg (mul_nonneg hx (le_min hr hL)) _
  by_cases h : k^2 ≤ x*r^2
  · exact (mul_le_mul_of_nonneg_right h hw).trans
      (le_add_of_nonneg_right (pow_nonneg hk _))
  · have hs : (x*r)^2 ≤ k^2 := by
      calc
        (x*r)^2 = x*(x*r^2) := by ring
        _ ≤ 1*(x*r^2) :=
          mul_le_mul_of_nonneg_right hx1 (mul_nonneg hx (sq_nonneg _))
        _ ≤ k^2 := by rw [one_mul]; exact le_of_lt (lt_of_not_ge h)
    have hxr : x*r ≤ k :=
      (sq_le_sq₀ (mul_nonneg hx hr) hk).mp hs
    have hc : x*min r L ≤ k :=
      (mul_le_mul_of_nonneg_left (min_le_left _ _) hx).trans hxr
    calc
      _ ≤ k^2*k^m := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (mul_nonneg hx (le_min hr hL)) hc m) (sq_nonneg _)
      _ = k^(m+2) := by rw [pow_add]; ring
      _ ≤ _ := le_add_of_nonneg_left (mul_nonneg (mul_nonneg hx (sq_nonneg _)) hw)

def clockWeight (m : ℕ) (T t : ℝ) : ℝ := (t/T)^(m+1)
def clockSlope (m : ℕ) (T t : ℝ) : ℝ := ((m+1:ℕ):ℝ)/T*(t/T)^m
def clockRadius (m : ℕ) (ν T : ℝ) : ℝ :=
  Real.sqrt (((m+1:ℕ):ℝ)/(ν*T))
def clockCost (m : ℕ) (ν T : ℝ) : ℝ :=
  ν*(clockRadius m ν T)^(m+2)

/-- The coefficient of the scalar absorption cost is independent of
the Fourier truncation. No singular time weight occurs. -/
theorem clock_absorption (m : ℕ) {ν T t r L : ℝ}
    (hν : 0 < ν) (hT : 0 < T) (ht : 0 ≤ t) (htT : t ≤ T)
    (hr : 0 ≤ r) (hL : 0 ≤ L) :
    clockSlope m T t*(min r L)^m ≤
      ν*clockWeight m T t*r^2*(min r L)^m+clockCost m ν T := by
  let k := clockRadius m ν T
  have hk : 0 ≤ k := Real.sqrt_nonneg _
  have hx : 0 ≤ t/T := div_nonneg ht hT.le
  have hx1 : t/T ≤ 1 := (div_le_iff₀ hT).mpr (by simpa using htT)
  have he : ν*k^2 = ((m+1:ℕ):ℝ)/T := by
    change ν*(Real.sqrt (((m+1:ℕ):ℝ)/(ν*T)))^2 = _
    rw [Real.sq_sqrt (by positivity)]
    field_simp [hν.ne',hT.ne'] <;> ring
  have h := mul_le_mul_of_nonneg_left
    (normalized_absorption m hx hx1 hr hL hk) hν.le
  calc
    _ = ν*(k^2*((t/T)*min r L)^m) := by
      unfold clockSlope
      rw [mul_pow,← he]
      ring
    _ ≤ ν*((t/T)*r^2*((t/T)*min r L)^m+k^(m+2)) := h
    _ = _ := by unfold clockWeight clockCost; rw [pow_succ,mul_pow]; ring

/-- Actual finite-order Fourier moment with bounded weight. -/
def cappedMoment (d m : ℕ) (a : Field (euclidean d)) (L : ℝ) : ℝ :=
  ∫ ξ : Vec d, (min (radius ξ) L)^m*‖wholeFourier d a ξ‖^2

/-- The dissipative companion of cappedMoment. At physical gradient
times its defining integrand is genuinely integrable. -/
def cappedDissipation (d m : ℕ) (a : Field (euclidean d)) (L : ℝ) : ℝ :=
  ∫ ξ : Vec d, radius ξ^2*(min (radius ξ) L)^m*‖wholeFourier d a ξ‖^2

theorem capped_absorption (d m : ℕ) (a : Field (euclidean d))
    {ν T t L : ℝ} (hν : 0 < ν) (hT : 0 < T)
    (ht : 0 ≤ t) (htT : t ≤ T) (hL : 0 ≤ L)
    (gradient : Integrable (fun ξ : Vec d =>
      radius ξ^2*‖wholeFourier d a ξ‖^2) volume) :
    clockSlope m T t*cappedMoment d m a L ≤
      ν*clockWeight m T t*cappedDissipation d m a L+
        clockCost m ν T*(∫ ξ : Vec d, ‖wholeFourier d a ξ‖^2) := by
  let f := wholeFourier d a
  let w (ξ : Vec d) := (min (radius ξ) L)^m
  have hr : Continuous (radius (d:=d)) := by unfold radius; fun_prop
  have hw : Continuous w := (hr.min continuous_const).pow _
  have hw0 (ξ : Vec d) : 0 ≤ w ξ := pow_nonneg (le_min (radius_nonneg ξ) hL) _
  have hwL (ξ : Vec d) : w ξ ≤ L^m :=
    pow_le_pow_left₀ (le_min (radius_nonneg ξ) hL) (min_le_right _ _) _
  have hf : Integrable (fun ξ : Vec d => ‖f ξ‖^2) volume :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable f)).mp (Lp.memLp f)
  have hm : Integrable (fun ξ : Vec d => w ξ*‖f ξ‖^2) volume := by
    apply (hf.const_mul (L^m)).mono'
      (hw.aestronglyMeasurable.mul hf.aestronglyMeasurable)
    exact .of_forall fun ξ => by
      change ‖w ξ * ‖f ξ‖^2‖ ≤ L^m * ‖f ξ‖^2
      rw [Real.norm_of_nonneg (mul_nonneg (hw0 ξ) (sq_nonneg _))]
      exact mul_le_mul_of_nonneg_right (hwL ξ) (sq_nonneg _)
  have hd : Integrable (fun ξ : Vec d => radius ξ^2*w ξ*‖f ξ‖^2) volume := by
    apply (gradient.const_mul (L^m)).mono'
      (((hr.pow 2).aestronglyMeasurable.mul hw.aestronglyMeasurable).mul hf.aestronglyMeasurable)
    exact .of_forall fun ξ => by
      change ‖radius ξ^2*w ξ*‖f ξ‖^2‖ ≤
        L^m * (radius ξ^2*‖f ξ‖^2)
      rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) (hw0 ξ)) (sq_nonneg _))]
      calc
        _ = w ξ*(radius ξ^2*‖f ξ‖^2) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (hwL ξ)
          (mul_nonneg (sq_nonneg _) (sq_nonneg _))
  have hi := integral_mono
    (hm.const_mul (clockSlope m T t))
    ((hd.const_mul (ν*clockWeight m T t)).add (hf.const_mul (clockCost m ν T)))
    (show (fun ξ : Vec d => clockSlope m T t*(w ξ*‖f ξ‖^2)) ≤
      (fun ξ : Vec d => (ν*clockWeight m T t)*(radius ξ^2*w ξ*‖f ξ‖^2)+
        clockCost m ν T*‖f ξ‖^2) from fun ξ => by
          have h := mul_le_mul_of_nonneg_right
            (clock_absorption m hν hT ht htT (radius_nonneg ξ) hL) (sq_nonneg ‖f ξ‖)
          dsimp [w]
          simpa only [add_mul, mul_assoc] using h)
  change
    (∫ ξ : Vec d, clockSlope m T t * (w ξ * ‖f ξ‖^2)) ≤
      (∫ ξ : Vec d,
        (ν*clockWeight m T t) * (radius ξ^2*w ξ*‖f ξ‖^2) +
          clockCost m ν T*‖f ξ‖^2) at hi
  rw [integral_add (hd.const_mul _) (hf.const_mul _),
    integral_const_mul,integral_const_mul,integral_const_mul] at hi
  exact hi

/-- Scalar receiving inequality for the signed time-integrated flux.
weightedBalance must come from the physical momentum/energy inequality.
absorption is supplied by the preceding spectral estimate, integrated
in time with the native kinetic cap. No sign premise is put on F. -/
theorem signed_cascade_budget {ν X Y F B E T : ℝ}
    (weightedBalance : 2*ν*X ≤ F+Y)
    (absorption : Y ≤ ν*X+B*E*T) :
    ν*X ≤ F+B*E*T := by
  linarith only [weightedBalance,absorption]

#check @normalized_absorption
#check @clock_absorption
#check @capped_absorption
#check @signed_cascade_budget

end
end AttackOnStokes.Bridges.QFAAdmissionSignedCascade