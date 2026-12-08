import MasterPackage.UniversalHVRArithmeticExponent_uncompiled
import LanglandsAssembly.AHVRPNTSharpCutoffDuality
import LanglandsAssembly.AHVRPNTMovingAbelClosure
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.MeasureTheory.Integral.Bochner.Set

set_option autoImplicit false
noncomputable section

open Filter Set MeasureTheory
open scoped BigOperators Topology

namespace MasterPackage.UniversalHVRRealBoundaryLift

open LanglandsAssembly
open LanglandsAssembly.AHVRPNTSharpCutoff
open MasterPackage.UniversalAHVRPNTAbelBoundary
open MasterPackage.UniversalHVRArithmeticExponent

/-!
# Real boundary L1 to complex single-height cancellation

Source-only candidate. The finite packet argument separates positive
frequencies from their conjugate negative frequencies. It does not infer a
pointwise bound from arbitrary L1 functions.

The concrete Gaussian window is defined below. Its Fourier identity,
integrability and quantitative window bounds are an explicit remaining
formal realization (GaussianWindowCertificate). On paper these follow from
fourierIntegral_gaussian, Fubini, and Gaussian tails; see the derivation
beside the certificate. No new axiom or universal arithmetic supply is
declared. The AHVRPNT use below is characterwise, with SharpReconstruction
as an explicit hypothesis, not a proof of a uniform growing-conductor lift.
-/

def scale (m : ℕ) : ℝ := ((m + 2 : ℕ) : ℝ)

theorem scale_pos (m : ℕ) : 0 < scale m := by unfold scale; positivity

theorem scale_one_le (m : ℕ) : 1 ≤ scale m := by unfold scale; positivity

def tone (ξ t : ℝ) : ℂ :=
  Complex.exp (Complex.I * ((-ξ * t : ℝ) : ℂ))

theorem tone_norm (ξ t : ℝ) : ‖tone ξ t‖ = 1 :=
  Complex.norm_exp_I_mul_ofReal _

theorem tone_continuous (ξ : ℝ) : Continuous (tone ξ) := by
  unfold tone
  fun_prop

theorem star_tone (ξ t : ℝ) : star (tone ξ t) = tone (-ξ) t := by
  unfold tone
  rw [Complex.star_def, ← Complex.exp_conj]
  congr 1
  simp only [map_mul, Complex.conj_I, Complex.conj_ofReal, neg_neg]
  push_cast
  ring

def signal (a : ℕ → ℂ) (ξ : ℕ → ℝ) (m : ℕ) (t : ℝ) : ℂ :=
  ∑ j ∈ Finset.range m, a j * tone (ξ j) t

def mass (a : ℕ → ℂ) (m : ℕ) : ℝ :=
  ∑ j ∈ Finset.range m, ‖a j‖

def lowMass (a : ℕ → ℂ) (ξ : ℕ → ℝ) (m : ℕ) (u : ℝ) : ℝ :=
  ∑ j ∈ Finset.range m, if ξ j ≤ u then ‖a j‖ else 0

def projection (a : ℕ → ℂ) (ξ : ℕ → ℝ) (m : ℕ) (W : ℝ → ℝ) : ℂ :=
  ∑ j ∈ Finset.range m,
    (a j * (W (ξ j) : ℂ) + star (a j) * (W (-ξ j) : ℂ))

theorem signal_norm_le_mass (a : ℕ → ℂ) (ξ : ℕ → ℝ) (m : ℕ) (t : ℝ) :
    ‖signal a ξ m t‖ ≤ mass a m := by
  unfold signal mass
  calc
    _ ≤ ∑ j ∈ Finset.range m, ‖a j * tone (ξ j) t‖ := norm_sum_le _ _
    _ = _ := by simp only [norm_mul, tone_norm, mul_one]

theorem signal_zero (a : ℕ → ℂ) (ξ : ℕ → ℝ) (m : ℕ) :
    signal a ξ m 0 = ∑ j ∈ Finset.range m, a j := by
  simp [signal, tone]

theorem signal_continuous (a : ℕ → ℂ) (ξ : ℕ → ℝ) (m : ℕ) :
    Continuous (signal a ξ m) := by
  unfold signal
  exact continuous_finsetSum _ (fun j _ => continuous_const.mul (tone_continuous _))

/-- The finite-frequency projection loses at most twice the low-frequency
mass and twice the high-frequency multiplier error times the total mass. -/
theorem POSITIVE_FREQUENCY_PROJECTION_ERROR
    (a : ℕ → ℂ) (ξ : ℕ → ℝ) (m : ℕ) (u e : ℝ)
    (W : ℝ → ℝ) (he : 0 ≤ e)
    (hW : ∀ v, 0 ≤ W v ∧ W v ≤ 1)
    (hhigh : ∀ j ∈ Finset.range m, u < ξ j →
      1 - W (ξ j) ≤ e ∧ W (-ξ j) ≤ e) :
    ‖signal a ξ m 0 - projection a ξ m W‖ ≤
      2 * lowMass a ξ m u + 2 * e * mass a m := by
  rw [signal_zero]
  unfold projection lowMass mass
  rw [← Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro j hj
  have heq : a j - (a j * (W (ξ j) : ℂ) +
        star (a j) * (W (-ξ j) : ℂ)) =
      a j * ((1 - W (ξ j) : ℝ) : ℂ) -
        star (a j) * (W (-ξ j) : ℂ) := by push_cast; ring
  have hb : ‖a j - (a j * (W (ξ j) : ℂ) +
        star (a j) * (W (-ξ j) : ℂ))‖ ≤
      ‖a j‖ * (1 - W (ξ j) + W (-ξ j)) := by
    rw [heq]
    calc
      _ ≤ ‖a j * ((1 - W (ξ j) : ℝ) : ℂ)‖ +
          ‖star (a j) * (W (-ξ j) : ℂ)‖ := norm_sub_le _ _
      _ = _ := by
        rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
          Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_nonneg (sub_nonneg.mpr (hW _).2),
          abs_of_nonneg (hW _).1, Complex.star_def, Complex.norm_conj]
        ring
  by_cases h : ξ j ≤ u
  · rw [if_pos h]
    have h₂ : 1 - W (ξ j) + W (-ξ j) ≤ 2 := by
      linarith [(hW (ξ j)).1, (hW (-ξ j)).2]
    exact hb.trans ((mul_le_mul_of_nonneg_left h₂ (norm_nonneg _)).trans (by
      nlinarith only [mul_nonneg he (norm_nonneg (a j))]))
  · rw [if_neg h]
    have hh := hhigh j hj (lt_of_not_ge h)
    exact hb.trans (by
      calc
        _ ≤ ‖a j‖ * (2 * e) :=
          mul_le_mul_of_nonneg_left (by linarith [hh.1, hh.2]) (norm_nonneg _)
        _ = _ := by ring)

private theorem integrable_kernel_tone
    (K : ℝ → ℂ) (hK : Integrable K) (v : ℝ) :
    Integrable (fun t => K t * tone v t) := by
  apply hK.norm.mono'
  · exact hK.aestronglyMeasurable.mul (tone_continuous v).aestronglyMeasurable
  · exact Eventually.of_forall (fun t => by rw [norm_mul, tone_norm, mul_one])

/-- Exact finite Fourier identity for a real boundary readout. -/
theorem REAL_SIGNAL_WINDOW_IDENTITY
    (a : ℕ → ℂ) (ξ : ℕ → ℝ) (m : ℕ)
    (K : ℝ → ℂ) (W : ℝ → ℝ) (hK : Integrable K)
    (hW : ∀ v : ℝ, (∫ t : ℝ, K t * tone v t) = (W v : ℂ)) :
    (∫ t : ℝ, K t * ((2 * (signal a ξ m t).re : ℝ) : ℂ)) =
      projection a ξ m W := by
  have he : (fun t : ℝ => K t * ((2 * (signal a ξ m t).re : ℝ) : ℂ)) =
      fun t => ∑ j ∈ Finset.range m,
        (a j * (K t * tone (ξ j) t) +
          star (a j) * (K t * tone (-ξ j) t)) := by
    funext t
    rw [← Complex.add_conj]
    change K t * (signal a ξ m t + star (signal a ξ m t)) = _
    unfold signal
    rw [show star (∑ j ∈ Finset.range m, a j * tone (ξ j) t) =
        ∑ j ∈ Finset.range m, star (a j * tone (ξ j) t) from
          map_sum (starRingEnd ℂ) _ _]
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [star_mul, star_tone]
    ring
  rw [he, integral_finsetSum]
  · unfold projection
    apply Finset.sum_congr rfl
    intro j _
    rw [integral_add, integral_const_mul, integral_const_mul, hW, hW]
    · exact (integrable_kernel_tone K hK _).const_mul _
    · exact (integrable_kernel_tone K hK _).const_mul _
  · intro j _
    exact ((integrable_kernel_tone K hK _).const_mul _).add
      ((integrable_kernel_tone K hK _).const_mul _)

/-- Local real L1 mass plus a global kernel tail bounds the reconstructed
complex packet. The global signal bound is just finite absolute mass. -/
theorem WINDOW_PROJECTION_NORM_LE
    (a : ℕ → ℂ) (ξ : ℕ → ℝ) (m : ℕ)
    (K : ℝ → ℂ) (W : ℝ → ℝ) (T P J : ℝ)
    (hK : Integrable K)
    (hW : ∀ v : ℝ, (∫ t : ℝ, K t * tone v t) = (W v : ℂ))
    (hpeak : ∀ t ∈ Icc (-T) T, ‖K t‖ ≤ P)
    (htail : (∫ t in (Icc (-T) T)ᶜ, ‖K t‖) ≤ J) :
    ‖projection a ξ m W‖ ≤
      2 * P * localL1 (fun t => (signal a ξ m t).re) T +
        2 * mass a m * J := by
  let R : ℝ → ℝ := fun t => (signal a ξ m t).re
  let f : ℝ → ℂ := fun t => K t * ((2 * R t : ℝ) : ℂ)
  let S : Set ℝ := Icc (-T) T
  have hS : MeasurableSet S := measurableSet_Icc
  have hM : 0 ≤ mass a m := Finset.sum_nonneg (fun _ _ => norm_nonneg _)
  have hR : Continuous R := Complex.continuous_re.comp (signal_continuous a ξ m)
  have hr (t : ℝ) : |R t| ≤ mass a m :=
    (Complex.abs_re_le_norm _).trans (signal_norm_le_mass a ξ m t)
  have hf_norm (t : ℝ) : ‖f t‖ = 2 * ‖K t‖ * |R t| := by
    simp only [f, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    ring
  have hf : Integrable f := by
    apply (hK.norm.const_mul (2 * mass a m)).mono'
    · exact hK.aestronglyMeasurable.mul
        (Complex.continuous_ofReal.comp (continuous_const.mul hR)).aestronglyMeasurable
    · exact Eventually.of_forall (fun t => by
        rw [hf_norm]
        calc
          _ ≤ 2 * ‖K t‖ * mass a m :=
            mul_le_mul_of_nonneg_left (hr t) (by positivity)
          _ = _ := by ring)
  have hlocal : IntegrableOn (fun t => 2 * P * |R t|) S :=
    (continuous_const.mul hR.abs).continuousOn.integrableOn_Icc
  have houtside : IntegrableOn (fun t => 2 * mass a m * ‖K t‖) Sᶜ :=
    (hK.norm.const_mul (2 * mass a m)).integrableOn
  have h1 : ‖∫ t in S, f t‖ ≤ 2 * P * localL1 R T := by
    calc
      _ ≤ ∫ t in S, ‖f t‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ t in S, 2 * P * |R t| := by
        apply setIntegral_mono_on hf.norm.integrableOn hlocal hS
        intro t ht
        rw [hf_norm]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (hpeak t ht) (by norm_num)) (abs_nonneg _)
      _ = _ := by rw [integral_const_mul]; rfl
  have h2 : ‖∫ t in Sᶜ, f t‖ ≤ 2 * mass a m * J := by
    calc
      _ ≤ ∫ t in Sᶜ, ‖f t‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ t in Sᶜ, 2 * mass a m * ‖K t‖ := by
        apply setIntegral_mono_on hf.norm.integrableOn houtside hS.compl
        intro t _
        rw [hf_norm]
        calc
          _ ≤ 2 * ‖K t‖ * mass a m :=
            mul_le_mul_of_nonneg_left (hr t) (by positivity)
          _ = _ := by ring
      _ = 2 * mass a m * (∫ t in Sᶜ, ‖K t‖) := by rw [integral_const_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_left htail (by positivity)
  have hread := REAL_SIGNAL_WINDOW_IDENTITY a ξ m K W hK hW
  change (∫ t, f t) = projection a ξ m W at hread
  rw [← hread, ← integral_add_compl hS hf]
  exact (norm_add_le _ _).trans (add_le_add h1 h2)

theorem COMPLEX_BOUNDARY_FROM_REAL_WINDOW
    (a : ℕ → ℂ) (ξ : ℕ → ℝ) (m : ℕ) (u e : ℝ)
    (K : ℝ → ℂ) (W : ℝ → ℝ) (T P J : ℝ)
    (he : 0 ≤ e) (hK : Integrable K)
    (hresponse : ∀ v : ℝ, (∫ t : ℝ, K t * tone v t) = (W v : ℂ))
    (hW : ∀ v, 0 ≤ W v ∧ W v ≤ 1)
    (hhigh : ∀ j ∈ Finset.range m, u < ξ j →
      1 - W (ξ j) ≤ e ∧ W (-ξ j) ≤ e)
    (hpeak : ∀ t ∈ Icc (-T) T, ‖K t‖ ≤ P)
    (htail : (∫ t in (Icc (-T) T)ᶜ, ‖K t‖) ≤ J) :
    ‖signal a ξ m 0‖ ≤
      2 * lowMass a ξ m u + 2 * e * mass a m +
      (2 * P * localL1 (fun t => (signal a ξ m t).re) T +
        2 * mass a m * J) :=
  (norm_le_norm_sub_add _ _).trans (add_le_add
    (POSITIVE_FREQUENCY_PROJECTION_ERROR a ξ m u e W he hW hhigh)
    (WINDOW_PROJECTION_NORM_LE a ξ m K W T P J hK hresponse hpeak htail))

/-- Actual Gaussian band window, not a freely chosen multiplier. -/
def variance (B η L : ℝ) : ℝ := η ^ 2 * L / (4 * (B + 2))

def gaussianKernel (B η L t : ℝ) : ℂ :=
  ((Real.exp (-variance B η L * t ^ 2 / 2) / (2 * Real.pi) : ℝ) : ℂ) *
    ∫ u in Icc (η * L) ((1 + η) * L),
      Complex.exp (Complex.I * ((u * t : ℝ) : ℂ))

def gaussianResponse (B η L v : ℝ) : ℝ :=
  ∫ u in Icc (η * L) ((1 + η) * L),
    Real.exp (-(u - v) ^ 2 / (2 * variance B η L)) /
      Real.sqrt (2 * Real.pi * variance B η L)

/-!
On-paper realization of the following certificate:
put L=log X, V=eta^2 L/(4(B+2)).
The Fourier transform of K is the normal Gaussian mass in
[eta L,(1+eta)L] centered at v, by the Gaussian integral and Fubini.
For 2 eta L < v <= L, the two missed tails of W(v), and W(-v),
are at distance at least eta L. Splitting the Gaussian exponent in
half bounds their masses by 2 sqrt(2) exp(-(B+2)L).
The peak of K is at most L/(2 pi). Off [-T,T] its L1 norm is at most
L/(2 pi) * 2 sqrt(pi/V) * exp(-V T^2/4).
Take T=4(B+2)/eta. Since X=m+2>=2, this is O((1+L) X^(-B-2)).
Choose eta>0 with 2B eta<=eps and eta<1/2. Absorb 1+log X into
X^(eps/2) for the peak, and into X for the tail. Constants may depend
on B and eps, never on m. The formal certificate is not yet constructed.
-/

structure GaussianWindowCertificate (B ε : ℝ) where
  eta : ℝ
  eta_pos : 0 < eta
  eta_small : eta < 1 / 2
  eta_budget : 2 * B * eta ≤ ε
  T : ℝ
  T_pos : 0 < T
  C : ℝ
  C_nonneg : 0 ≤ C
  integrable : ∀ m : ℕ,
    Integrable (gaussianKernel B eta (Real.log (scale m)))
  response : ∀ m : ℕ, ∀ v : ℝ,
    (∫ t : ℝ, gaussianKernel B eta (Real.log (scale m)) t * tone v t) =
      (gaussianResponse B eta (Real.log (scale m)) v : ℂ)
  range : ∀ m : ℕ, ∀ v : ℝ,
    0 ≤ gaussianResponse B eta (Real.log (scale m)) v ∧
      gaussianResponse B eta (Real.log (scale m)) v ≤ 1
  high : ∀ m : ℕ, ∀ v : ℝ, 2 * eta * Real.log (scale m) < v →
    v ≤ Real.log (scale m) →
      1 - gaussianResponse B eta (Real.log (scale m)) v ≤ C * scale m ^ (-B - 1) ∧
      gaussianResponse B eta (Real.log (scale m)) (-v) ≤ C * scale m ^ (-B - 1)
  peak : ∀ m : ℕ, ∀ t ∈ Icc (-T) T,
    ‖gaussianKernel B eta (Real.log (scale m)) t‖ ≤ C * scale m ^ (ε / 2)
  tail : ∀ m : ℕ,
    (∫ t in (Icc (-T) T)ᶜ, ‖gaussianKernel B eta (Real.log (scale m)) t‖) ≤
      C * scale m ^ (-B - 1)

def GaussianWindowSupply : Prop :=
  ∀ B ε : ℝ, 0 < B → 0 < ε → Nonempty (GaussianWindowCertificate B ε)

/-- Polynomial absolute mass up to any frequency threshold. For the
actual log(n) frequencies this is the usual polynomial absolute
coefficient-prefix bound, uniformly in the outer cutoff. -/
def PolynomialFrequencyMass (a : ℕ → ℂ) (ξ : ℕ → ℝ) : Prop :=
  ∃ B C : ℝ, 0 < B ∧ 0 ≤ C ∧
    ∀ m : ℕ, ∀ u : ℝ, 0 ≤ u → lowMass a ξ m u ≤ C * Real.exp (B * u)

def RealBoundaryL1Subpoly (a : ℕ → ℂ) (ξ : ℕ → ℝ) : Prop :=
  ∀ T ε : ℝ, 0 < T → 0 < ε →
    ∃ C : ℝ, 0 ≤ C ∧ ∀ m : ℕ,
      localL1 (fun t => (signal a ξ m t).re) T ≤ C * scale m ^ ε

theorem mass_eq_lowMass_of_frequency_bound
    (a : ℕ → ℂ) (ξ : ℕ → ℝ) (m : ℕ) (u : ℝ)
    (h : ∀ j ∈ Finset.range m, ξ j ≤ u) :
    mass a m = lowMass a ξ m u := by
  unfold mass lowMass
  exact Finset.sum_congr rfl (fun j hj => by rw [if_pos (h j hj)])

/-- All power losses are now explicit. The Gaussian supply has no
dependence on the arithmetic coefficient sequence. -/
theorem SINGLE_HEIGHT_SUBPOLY_OF_REAL_L1
    (a : ℕ → ℂ) (ξ : ℕ → ℝ)
    (hfreq : ∀ m, ∀ j ∈ Finset.range m, ξ j ≤ Real.log (scale m))
    (hMass : PolynomialFrequencyMass a ξ)
    (hL1 : RealBoundaryL1Subpoly a ξ) (W : GaussianWindowSupply) :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 ≤ C ∧
      ∀ m : ℕ, ‖signal a ξ m 0‖ ≤ C * scale m ^ ε := by
  obtain ⟨B, A, hB, hA, hmass⟩ := hMass
  intro ε hε
  obtain ⟨G⟩ := W B ε hB hε
  have hG : 0 ≤ G.C := G.C_nonneg
  have hEta : 0 < G.eta := G.eta_pos
  obtain ⟨D, hD, hL⟩ := hL1 G.T (ε / 2) G.T_pos (by linarith)
  refine ⟨2 * A + 4 * G.C * A + 2 * G.C * D, by positivity, ?_⟩
  intro m
  let x := scale m
  have hx : 0 < x := scale_pos m
  have hx1 : 1 ≤ x := scale_one_le m
  have hlog : 0 ≤ Real.log x := Real.log_nonneg hx1
  have htotal : mass a m ≤ A * x ^ B := by
    rw [mass_eq_lowMass_of_frequency_bound a ξ m (Real.log x) (hfreq m)]
    simpa only [Real.rpow_def_of_pos hx, mul_comm B (Real.log x)] using
      hmass m (Real.log x) hlog
  have hlow : lowMass a ξ m (2 * G.eta * Real.log x) ≤ A * x ^ ε := by
    apply (hmass m _ (by positivity)).trans
    apply mul_le_mul_of_nonneg_left _ hA
    rw [Real.rpow_def_of_pos hx]
    apply Real.exp_le_exp.mpr
    have hh := mul_le_mul_of_nonneg_right G.eta_budget hlog
    nlinarith only [hh]
  have hdecay : x ^ (-B - 1) * x ^ B ≤ x ^ ε := by
    rw [← Real.rpow_add hx]
    apply Real.rpow_le_rpow_of_exponent_le hx1
    linarith
  have hhalf : x ^ (ε / 2) * x ^ (ε / 2) = x ^ ε := by
    rw [← Real.rpow_add hx]
    congr 1
    ring
  have hread := COMPLEX_BOUNDARY_FROM_REAL_WINDOW a ξ m
    (2 * G.eta * Real.log x) (G.C * x ^ (-B - 1))
    (gaussianKernel B G.eta (Real.log x))
    (gaussianResponse B G.eta (Real.log x)) G.T
    (G.C * x ^ (ε / 2)) (G.C * x ^ (-B - 1))
    (by positivity) (G.integrable m) (G.response m) (G.range m)
    (fun j hj h => G.high m (ξ j) h (hfreq m j hj))
    (G.peak m) (G.tail m)
  have heM : (G.C * x ^ (-B - 1)) * mass a m ≤ G.C * A * x ^ ε := by
    calc
      _ ≤ (G.C * x ^ (-B - 1)) * (A * x ^ B) :=
        mul_le_mul_of_nonneg_left htotal (by positivity)
      _ = G.C * A * (x ^ (-B - 1) * x ^ B) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hdecay (mul_nonneg G.C_nonneg hA)
  have heL : (G.C * x ^ (ε / 2)) *
      localL1 (fun t => (signal a ξ m t).re) G.T ≤ G.C * D * x ^ ε := by
    calc
      _ ≤ (G.C * x ^ (ε / 2)) * (D * x ^ (ε / 2)) :=
        mul_le_mul_of_nonneg_left (hL m) (by positivity)
      _ = _ := by rw [← hhalf]; ring
  change ‖signal a ξ m 0‖ ≤ (2 * A + 4 * G.C * A + 2 * G.C * D) * x ^ ε
  nlinarith only [hread, hlow, heM, heL]

/-- Literal Dirichlet packet readout. -/
def boundaryAmplitude (c : ℕ → ℂ) (j : ℕ) : ℂ :=
  c (j + 2) * dirichletKernel j (criticalPoint 0)

def boundaryFrequency (j : ℕ) : ℝ := Real.log ((j + 2 : ℕ) : ℝ)

theorem BOUNDARY_SIGNAL_EQ (c : ℕ → ℂ) (m : ℕ) (t : ℝ) :
    signal (boundaryAmplitude c) boundaryFrequency m t = boundaryPrefix c m t := by
  unfold signal boundaryPrefix dirichletPrefix
  apply Finset.sum_congr rfl
  intro j _
  rw [boundary_kernel_phase]
  unfold boundaryAmplitude boundaryFrequency tone phase
  have he : -Real.log ((j + 2 : ℕ) : ℝ) * t =
      -t * Real.log ((j + 2 : ℕ) : ℝ) := by ring
  rw [he]
  ring

theorem boundaryFrequency_le_scale
    (m j : ℕ) (hj : j ∈ Finset.range m) :
    boundaryFrequency j ≤ Real.log (scale m) := by
  unfold boundaryFrequency scale
  apply Real.log_le_log (by positivity)
  exact_mod_cast Nat.add_le_add_right (Finset.mem_range.mp hj).le 2

theorem UNTWISTED_SUBPOLYNOMIAL_OF_REAL_BOUNDARY
    (c : ℕ → ℂ)
    (hMass : PolynomialFrequencyMass (boundaryAmplitude c) boundaryFrequency)
    (hL1 : RealBoundaryL1Subpoly (boundaryAmplitude c) boundaryFrequency)
    (W : GaussianWindowSupply) :
    ∀ ε : ℝ, 0 < ε → UntwistedPowerEnvelope c ε := by
  intro ε hε
  obtain ⟨C, hC, h⟩ := SINGLE_HEIGHT_SUBPOLY_OF_REAL_L1
    (boundaryAmplitude c) boundaryFrequency boundaryFrequency_le_scale hMass hL1 W ε hε
  exact ⟨C, hC, fun m => by simpa only [BOUNDARY_SIGNAL_EQ, scale] using h m⟩

/-- The existing sharp-cutoff machinery supplies the local real L1
envelope characterwise. The cutoff normalization, including principal
subtraction, must be matched to the discrete coefficient packet. -/
theorem AHVRPNT_TO_REAL_BOUNDARY_PACKET
    (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
    (hprim : χ.IsPrimitive) (hSharp : SharpReconstruction χ)
    (c : ℕ → ℂ)
    (hread : ∀ m t, (boundaryPrefix c m t).re = boundarySum χ (m + 1) t) :
    RealBoundaryL1Subpoly (boundaryAmplitude c) boundaryFrequency := by
  have hL1 := AHVRPNTSharpCutoffDuality.AHVRPNT_TO_LOCAL_L1_BOUNDEDNESS_NATIVE_DUALITY χ hSharp
  have hsub := MOVING_ABSCISSA_CANCELLATION_TRANSFER χ
    (AHVRPNTMovingAbelClosure.MOVING_ABEL_TARGET_NATIVE q χ hprim) hL1
  intro T ε hT hε
  obtain ⟨C, hC, h⟩ := hsub T hT ε hε
  refine ⟨C, hC, ?_⟩
  intro m
  have hm := h (m + 1)
  unfold scaledBoundaryNorm at hm
  have hp : 0 < Real.rpow (((m + 1) + 1 : ℕ) : ℝ) ε := by positivity
  have he := (div_le_iff₀ hp).mp hm
  simpa only [BOUNDARY_SIGNAL_EQ, hread, scale, Nat.add_assoc, Nat.reduceAdd] using he

/-- For nonprincipal moduli the literal finite prime sum is exactly the
positive-frequency packet (the terms at 0 and 1 vanish). -/
theorem NONPRINCIPAL_BOUNDARY_PACKET_READOUT
    (q : ℕ) (χ : DirichletCharacter ℂ q) (hq : q ≠ 1)
    (m : ℕ) (t : ℝ) :
    (boundaryPrefix (twistCoeff χ) m t).re = boundarySum χ (m + 1) t := by
  unfold boundarySum correctedPrimeSum
  rw [if_neg hq, sub_zero]
  congr 1
  unfold boundaryPrefix dirichletPrefix primeSum
  rw [show (m + 1) + 1 = 2 + m by omega, Finset.sum_range_add]
  have hsmall : (∑ j ∈ Finset.range 2,
      LSeries.term (twistCoeff χ) (criticalPoint t) j) = 0 := by
    norm_num [Finset.sum_range_succ, LSeries.term_zero, LSeries.term_of_ne_zero,
      twistCoeff]
  rw [hsmall, zero_add]
  apply Finset.sum_congr rfl
  intro j _
  rw [dirichletKernel_eq_cpow, LSeries.term_of_ne_zero (show 2 + j ≠ 0 by omega),
    Complex.cpow_neg, div_eq_mul_inv, Nat.add_comm 2 j]

/-- A bounded local L1 discrepancy suffices, rather than exact equality.
For the principal character this accommodates replacing the continuous
integral subtraction by the discrete coefficient subtraction c(n)=
vonMangoldt(n)-1. The error is a uniformly bounded sum-integral discrepancy
on a fixed compact height interval; that particular estimate is not
formalized here. -/
theorem AHVRPNT_TO_REAL_BOUNDARY_PACKET_OF_BOUNDED_READOUT
    (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
    (hprim : χ.IsPrimitive) (hSharp : SharpReconstruction χ)
    (c : ℕ → ℂ)
    (hread : ∀ T : ℝ, 0 < T → ∃ E : ℝ, 0 ≤ E ∧
      ∀ m : ℕ, localL1 (fun t => (boundaryPrefix c m t).re) T ≤
        localL1 (boundarySum χ (m + 1)) T + E) :
    RealBoundaryL1Subpoly (boundaryAmplitude c) boundaryFrequency := by
  have hL1 := AHVRPNTSharpCutoffDuality.AHVRPNT_TO_LOCAL_L1_BOUNDEDNESS_NATIVE_DUALITY χ hSharp
  have hsub := MOVING_ABSCISSA_CANCELLATION_TRANSFER χ
    (AHVRPNTMovingAbelClosure.MOVING_ABEL_TARGET_NATIVE q χ hprim) hL1
  intro T ε hT hε
  obtain ⟨C, hC, h⟩ := hsub T hT ε hε
  obtain ⟨E, hE, herror⟩ := hread T hT
  refine ⟨C + E, add_nonneg hC hE, ?_⟩
  intro m
  have hm := h (m + 1)
  unfold scaledBoundaryNorm at hm
  have hp : 0 < Real.rpow (((m + 1) + 1 : ℕ) : ℝ) ε := by positivity
  have he : localL1 (boundarySum χ (m + 1)) T ≤ C * scale m ^ ε := by
    simpa only [scale, Nat.add_assoc, Nat.reduceAdd] using (div_le_iff₀ hp).mp hm
  have hpow : 1 ≤ scale m ^ ε := Real.one_le_rpow (scale_one_le m) hε.le
  have hEt : E ≤ E * scale m ^ ε := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hpow hE
  simp_rw [BOUNDARY_SIGNAL_EQ]
  calc
    _ ≤ localL1 (boundarySum χ (m + 1)) T + E := herror m
    _ ≤ C * scale m ^ ε + E * scale m ^ ε := add_le_add he hEt
    _ = _ := by ring

/-- No moving-conductor assumption enters this receiving theorem. Actual
arithmetic mass, Euler normalization and the Gaussian realization remain
visible, as does the literal sharp reconstruction hypothesis. -/
theorem ZERO_EXCLUSION_OF_AHVRPNT_REAL_BOUNDARY_WINDOWS
    (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
    (hprim : χ.IsPrimitive) (hSharp : SharpReconstruction χ)
    (c : ℕ → ℂ)
    (hread : ∀ m t, (boundaryPrefix c m t).re = boundarySum χ (m + 1) t)
    (hMass : PolynomialFrequencyMass (boundaryAmplitude c) boundaryFrequency)
    (W : GaussianWindowSupply)
    (F correction : ℂ → ℂ) (hF : Differentiable ℂ F)
    (hanchor : ∀ b : ℝ, 0 ≤ b → F (2 + (b : ℂ)) ≠ 0)
    (hcorr : AnalyticOnNhd ℂ correction rightDomain)
    (heuler : ∀ s : ℂ, 1 < s.re →
      Tendsto (fun m => (correction s - dirichletPrefix c m s) * F s)
        atTop (𝓝 (deriv F s))) :
    ∀ z : ℂ, (1 / 2 : ℝ) < z.re → F z ≠ 0 := by
  have hb := UNTWISTED_SUBPOLYNOMIAL_OF_REAL_BOUNDARY c hMass
    (AHVRPNT_TO_REAL_BOUNDARY_PACKET q χ hprim hSharp c hread) W
  intro z hz
  let e : ℝ := (z.re - 1 / 2) / 2
  have he : 0 < e := by dsimp [e]; linarith
  exact ZERO_EXCLUSION_OF_UNTWISTED_EXPONENT F correction hF hanchor hcorr
    c e he.le (hb e he) heuler z (by dsimp [e]; linarith)

end MasterPackage.UniversalHVRRealBoundaryLift

#print axioms MasterPackage.UniversalHVRRealBoundaryLift.REAL_SIGNAL_WINDOW_IDENTITY
#print axioms MasterPackage.UniversalHVRRealBoundaryLift.COMPLEX_BOUNDARY_FROM_REAL_WINDOW
#print axioms MasterPackage.UniversalHVRRealBoundaryLift.SINGLE_HEIGHT_SUBPOLY_OF_REAL_L1
#print axioms MasterPackage.UniversalHVRRealBoundaryLift.AHVRPNT_TO_REAL_BOUNDARY_PACKET
#print axioms MasterPackage.UniversalHVRRealBoundaryLift.ZERO_EXCLUSION_OF_AHVRPNT_REAL_BOUNDARY_WINDOWS
#print axioms MasterPackage.UniversalHVRRealBoundaryLift.NONPRINCIPAL_BOUNDARY_PACKET_READOUT
#print axioms MasterPackage.UniversalHVRRealBoundaryLift.AHVRPNT_TO_REAL_BOUNDARY_PACKET_OF_BOUNDED_READOUT
