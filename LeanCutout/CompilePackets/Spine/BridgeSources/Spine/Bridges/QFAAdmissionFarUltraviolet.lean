import Spine.Bridges.QFAAdmissionAllHighObstruction
import Spine.Bridges.ProjectedTensor
import Mathlib.MeasureTheory.Group.Integral

/-! # O1/M3: far-ultraviolet transfer suppression

The convolution is the actual ProjectedTensor kernel, in the same
wave-number normalization as wholeFourier. For output rho(z)<=L,
an input above R>L forces BOTH inputs above R-L. The two high input
factors therefore cost at most the ordinary gradient energy divided
by (R-L)^2. This estimate uses no critical Sobolev membership.

The theorem is spatial and applies to arbitrary complex L2 spectra,
including the high-pass component of a real solenoidal field.
On the original energy paths, its time integral is paid by the native
physical gradient budget. The weak-equation identification of the
full signed capped work remains a separate port.

On paper: a_L(rho)=(1+L)^m-min((1+rho)^m,(1+L)^m), m=d-4.
For the all-high spectrum h=1_{rho>K} wholeFourier d u,
the contribution of the far input mask to the signed complement
work is 2 Re integral a_L(rho(z)) <farForce(h)(z),h(z)> dz.
Its absolute value is bounded by

  2*(1+L)^m*L*sqrt(volume{rho<=L})
       *||u||_2*||grad u||_2^2/(R-L)^2.

This follows from the pointwise estimate, support of a_L, and
Cauchy--Schwarz on the output disk. On a window where the kinetic
energy is bounded by e, and the total dissipation by e/(2 nu),
the integrated error is at most

  (1+L)^m*L*sqrt(volume{rho<=L})*e^(3/2)/(nu*(R-L)^2).

The finite-volume disk factor scales as L^(d/2). On any finite
window the initial kinetic cap and full dissipation budget also
give this estimate with e=||a||_2^2. In particular at fixed L the
error vanishes as R tends to infinity, uniformly over native paths.
R can be chosen polynomially in L to make the error small along
unbounded caps, but this does not remove the remaining annular
all-high interactions. No bound uniform in L at R proportional
to L is asserted.

The Lean scope below is the spatial projected convolution bound and
its time-integrated native gradient receiver. The outer signed-work
and late-window estimates above are on-paper consequences, not
compiled declarations. No O1 closure or native work pass is claimed.
-/

set_option autoImplicit false
set_option maxHeartbeats 600000

namespace AttackOnStokes.Bridges.QFAAdmissionFarUltraviolet

open MeasureTheory Set Filter
open scoped ENNReal InnerProductSpace Topology
open D3_QFB.EnergyPath WeakQFDimensional DimensionalGGHMMSM
open QFAAdmissionO1 QFAAdmissionGradient

noncomputable section

def waveVector {d : ℕ} (z : Vec d) : CVec d :=
  complexify d ((2*Real.pi : ℝ) • z)

theorem waveVector_norm {d : ℕ} (z : Vec d) :
    ‖waveVector z‖ = radius z := by
  unfold waveVector radius
  rw [complexify_norm,norm_smul,Real.norm_of_nonneg (by positivity)]

theorem radius_add_le {d : ℕ} (x y : Vec d) :
    radius (x+y) ≤ radius x+radius y := by
  unfold radius
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (norm_add_le x y) (by positivity)

theorem radius_neg {d : ℕ} (x : Vec d) : radius (-x)=radius x := by
  simp [radius]

/-- If the output is low and either input is far away, both inputs
are separated from zero by R-L. No assumption on their directions. -/
theorem far_inputs {d : ℕ} (z x : Vec d) {L R : ℝ}
    (hz : radius z ≤ L) (far : R < radius x ∨ R < radius (z-x)) :
    R-L ≤ radius x ∧ R-L ≤ radius (z-x) := by
  have hx : radius x ≤ radius z+radius (z-x) := by
    have e : x=z+(-(z-x)) := by abel
    calc
      radius x = radius (z+(-(z-x))) := congrArg radius e
      _ ≤ radius z+radius (-(z-x)) := radius_add_le _ _
      _ = _ := by rw [radius_neg]
  have hy : radius (z-x) ≤ radius z+radius x := by
    rw [sub_eq_add_neg]
    exact (radius_add_le z (-x)).trans_eq (by rw [radius_neg])
  rcases far with h | h
  · constructor <;> linarith
  · constructor <;> linarith

def farMask {d : ℕ} (R : ℝ) (z : Vec d) : Set (Vec d) :=
  {x | R < radius x ∨ R < radius (z-x)}

theorem measurable_farMask {d : ℕ} (R : ℝ) (z : Vec d) :
    MeasurableSet (farMask R z) := by
  have hr : Continuous (radius (d:=d)) := by unfold radius; fun_prop
  exact (measurableSet_lt measurable_const hr.measurable).union
    (measurableSet_lt measurable_const (hr.comp
      (continuous_const.sub continuous_id)).measurable)

def gradientDensity {d : ℕ} (b : CL2 d) (x : Vec d) : ℝ :=
  radius x^2*‖b x‖^2

theorem gradientDensity_nonneg {d : ℕ} (b : CL2 d) (x : Vec d) :
    0 ≤ gradientDensity b x :=
  mul_nonneg (sq_nonneg _) (sq_nonneg _)

def farIntegrand {d : ℕ} (b : CL2 d) (R : ℝ) (z : Vec d) (x : Vec d) : CVec d :=
  (farMask R z).indicator
    (fun x => ProjectedTensor.flux (waveVector z) (b x) (b (z-x))) x

def farForce {d : ℕ} (b : CL2 d) (R : ℝ) (z : Vec d) : CVec d :=
  ∫ x : Vec d, farIntegrand b R z x

/-- At every finite output the masked convolution is a genuine
Bochner integral. This uses the existing L2-L2 convolution theorem,
not a high-order bound on the solution. -/
theorem farIntegrand_integrable {d : ℕ} (b : CL2 d) (R : ℝ) (z : Vec d) :
    Integrable (farIntegrand b R z) volume := by
  unfold farIntegrand
  exact (ProjectedTensor.integrable_flux (volume : Measure (Vec d))
    (Lp.memLp b) (Lp.memLp b) (waveVector z) z).indicator
    (measurable_farMask R z)

/-- The inverse-square gain is purely geometric plus the two-factor
quadratic inequality. It is valid before integrating in either slot. -/
theorem farIntegrand_bound {d : ℕ} (b : CL2 d) (z x : Vec d)
    {L R : ℝ} (hz : radius z ≤ L) (hRL : L < R) :
    ‖farIntegrand b R z x‖ ≤
      (radius z/(2*(R-L)^2))*(gradientDensity b x+gradientDensity b (z-x)) := by
  have hc : 0 < R-L := sub_pos.mpr hRL
  have hden : 0 < (R-L)^2 := sq_pos_of_pos hc
  by_cases hm : x ∈ farMask R z
  · rw [farIntegrand,indicator_of_mem hm]
    obtain ⟨hx,hy⟩ := far_inputs z x hz hm
    have h1 := mul_le_mul_of_nonneg_right hx (norm_nonneg (b x))
    have h2 := mul_le_mul_of_nonneg_right hy (norm_nonneg (b (z-x)))
    have hp : (R-L)^2*(‖b x‖*‖b (z-x)‖) ≤
        (gradientDensity b x+gradientDensity b (z-x))/2 := by
      calc
        _ = ((R-L)*‖b x‖)*((R-L)*‖b (z-x)‖) := by ring
        _ ≤ (radius x*‖b x‖)*(radius (z-x)*‖b (z-x)‖) :=
          mul_le_mul h1 h2 (by positivity) (by positivity)
        _ ≤ _ := by
          unfold gradientDensity
          nlinarith only [sq_nonneg
            (radius x*‖b x‖-radius (z-x)*‖b (z-x)‖)]
    have hprod : ‖b x‖*‖b (z-x)‖ ≤
        ((gradientDensity b x+gradientDensity b (z-x))/2)/(R-L)^2 :=
      (le_div_iff₀ hden).mpr (by simpa only [mul_comm] using hp)
    calc
      _ ≤ ‖waveVector z‖*‖b x‖*‖b (z-x)‖ := ProjectedTensor.norm_flux _ _ _
      _ = radius z*(‖b x‖*‖b (z-x)‖) := by rw [waveVector_norm]; ring
      _ ≤ radius z*(((gradientDensity b x+gradientDensity b (z-x))/2)/(R-L)^2) :=
        mul_le_mul_of_nonneg_left hprod (radius_nonneg z)
      _ = _ := by ring
  · rw [farIntegrand,indicator_of_notMem hm,norm_zero]
    exact mul_nonneg (div_nonneg (radius_nonneg z) (by positivity))
      (add_nonneg (gradientDensity_nonneg b _) (gradientDensity_nonneg b _))

/-- The actual far-input part of the projected convection is bounded
by the first-derivative moment alone. The reflected translation
x -> z-x preserves Euclidean volume. -/
theorem farForce_bound {d : ℕ} (b : CL2 d) (z : Vec d)
    {L R : ℝ} (hz : radius z ≤ L) (hRL : L < R)
    (hg : Integrable (gradientDensity b) volume) :
    ‖farForce b R z‖ ≤
      (radius z/(R-L)^2)*(∫ x : Vec d, gradientDensity b x) := by
  let c : ℝ := radius z/(2*(R-L)^2)
  have hg' : Integrable (fun x : Vec d => gradientDensity b (z-x)) volume :=
    hg.comp_sub_left z
  have hi : Integrable (fun x : Vec d =>
      c*(gradientDensity b x+gradientDensity b (z-x))) volume :=
    (hg.add hg').const_mul c
  unfold farForce
  calc
    _ ≤ ∫ x : Vec d, c*(gradientDensity b x+gradientDensity b (z-x)) :=
      norm_integral_le_of_norm_le hi
        (.of_forall fun x => farIntegrand_bound b z x hz hRL)
    _ = _ := by
      rw [integral_const_mul,integral_add hg hg',
        integral_sub_left_eq_self (gradientDensity b) volume z]
      dsimp [c]
      ring

/-- Recover genuine integrability, rather than totalizing a divergent
real integral, from the extended native squared-gradient moment. -/
theorem physicalGradient_integrable {d : ℕ} (u : Field (euclidean d))
    (h : wholeSq d 2 u < ⊤) :
    Integrable (gradientDensity (wholeFourier d u)) volume := by
  let b := wholeFourier d u
  have hr : Continuous (radius (d:=d)) := by unfold radius; fun_prop
  have hm : AEStronglyMeasurable (gradientDensity b) volume :=
    (hr.pow 2).aestronglyMeasurable.mul
      ((Lp.aestronglyMeasurable b).norm.pow 2)
  refine ⟨hm,?_⟩
  rw [hasFiniteIntegral_iff_norm]
  calc
    _ = wholeSq d 2 u := by
      unfold wholeSq
      apply lintegral_congr
      intro x
      rw [Real.norm_of_nonneg (gradientDensity_nonneg b x)]
      rfl
    _ < ⊤ := h

theorem physicalGradient_charge {d : ℕ} (u : Field (euclidean d))
    (h : wholeSq d 2 u < ⊤) :
    ENNReal.ofReal (∫ x : Vec d, gradientDensity (wholeFourier d u) x) =
      wholeSq d 2 u := by
  unfold wholeSq
  exact ofReal_integral_eq_lintegral_ofReal
    (physicalGradient_integrable u h)
    (.of_forall fun x => gradientDensity_nonneg _ x)

/-- A time-integrated bound at each fixed low output of the literal
Fourier field on every native path. The extended integral is used
so no extra time measurability premise on the nonlinear coefficient
is introduced in this receiving estimate. -/
theorem farForce_time_budget {d : ℕ} {ν T : ℝ} {a : Field (euclidean d)}
    (hν : 0 < ν) (hT : 0 < T) (p : LHPath (euclidean d) ν a)
    (z : Vec d) {L R : ℝ} (hz : radius z ≤ L) (hRL : L < R) :
    (∫⁻ t in Ioo (0:ℝ) T,
      ENNReal.ofReal ‖farForce (wholeFourier d (p.1 t)) R z‖) ≤
      ENNReal.ofReal
        ((radius z/(R-L)^2)*(‖a‖^2/(2*ν))) := by
  let c := radius z/(R-L)^2
  have hc : 0 ≤ c := div_nonneg (radius_nonneg z) (sq_nonneg _)
  have cal := (gradientCalibration d ν a p).filter_mono
    (ae_mono (Measure.restrict_mono
      (show Ioo (0:ℝ) T ⊆ Ici 0 from fun _ ht => ht.1.le) le_rfl))
  calc
    _ ≤ ∫⁻ t in Ioo (0:ℝ) T,
        ENNReal.ofReal c*ENNReal.ofReal (dissip (euclidean d) p.2.grad t) := by
      apply lintegral_mono_ae
      filter_upwards [cal] with t ht
      have hf : wholeSq d 2 (p.1 t) < ⊤ := ht.trans_lt ENNReal.ofReal_lt_top
      have h := farForce_bound (wholeFourier d (p.1 t)) z hz hRL
        (physicalGradient_integrable (p.1 t) hf)
      calc
        _ ≤ ENNReal.ofReal
            (c*(∫ x : Vec d, gradientDensity (wholeFourier d (p.1 t)) x)) :=
          ENNReal.ofReal_le_ofReal h
        _ = ENNReal.ofReal c*wholeSq d 2 (p.1 t) := by
          rw [ENNReal.ofReal_mul hc,physicalGradient_charge (p.1 t) hf]
        _ ≤ _ := mul_le_mul_left' ht _
    _ = ENNReal.ofReal c*(∫⁻ t in Ioo (0:ℝ) T,
        ENNReal.ofReal (dissip (euclidean d) p.2.grad t)) :=
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal c*ENNReal.ofReal (‖a‖^2/(2*ν)) :=
      mul_le_mul_left' (gradient_lintegral_budget (euclidean d) hν hT p) _
    _ = _ := (ENNReal.ofReal_mul hc).symm

#check @far_inputs
#check @farIntegrand_integrable
#check @farForce_bound
#check @farForce_time_budget

end
end AttackOnStokes.Bridges.QFAAdmissionFarUltraviolet
