import Spine.Bridges.O6EuclideanDissipation
import Spine.Bridges.QFAAdmissionTransverse
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier

/-!
# O6: Euclidean converse Fourier weak-derivative and divergence readout

The Fourier identity is used on the actual complexified L² tempered
distributions. Fourier inversion converts the spectral multiplier
identity to the distributional derivative. Real compact smooth tests
are then inserted as real Schwartz tests; finite coordinate sums
recover the native vector weak-gradient equation.

For divergence, the same Fourier calculation is performed on arbitrary
complex Schwartz tests. Each frequency-weighted test is Schwartz,
so only the test needs rapid decay. No global L² derivative of the
velocity is assumed for weak divergence, including at the initial time.

This identifies the derivative classes of O6EuclideanDissipation with
the actual weak spatial derivatives. Joint spacetime representatives,
the momentum equation, cutoff realization and fixed-law tightness
remain separate. Source candidate only, not a compiler receipt.
-/

set_option autoImplicit false
set_option maxHeartbeats 1500000

namespace AttackOnStokes.Bridges.O6EuclideanWeakSpatial
open MeasureTheory Set Filter FourierTransform
open scoped ENNReal Topology ContDiff InnerProductSpace BigOperators
  ComplexConjugate FourierTransform SchwartzMap LineDeriv
open D3_QFB.EnergyPath WeakQFDimensional
open QFAAdmissionGradient (CVec CL2 lineDeriv_postcomp_ofReal)
open QFAAdmissionTransverse (CTest distribution_coord divFunctional divFunctional_eval)
noncomputable section

section Distribution

variable {d : ℕ}
local notation "X" => Vec d
local notation "E" => Field (euclidean d)
local notation "Dist" => 𝓢'(X,CVec d)

def axis (i : Fin d) : X := EuclideanSpace.single i 1

theorem axis_inner (i : Fin d) (ξ : X) :
    inner ℝ ξ (axis i)=ξ i := by
  simp [axis,EuclideanSpace.inner_single_right]

/-- Converse of the existing O1 Fourier derivative readout. The
unbounded multiplier is applied to the Schwartz test, not asserted
to be a bounded operator on the full physical L² space. -/
theorem derivative_distribution_of_fourier (u g : CL2 d) (e : X)
    (h : (fun ξ : X => (𝓕 g : CL2 d) ξ)=ᵐ[volume]
      (fun ξ : X => ((2*Real.pi*Complex.I)*(inner ℝ ξ e:ℂ)) •
        (𝓕 u : CL2 d) ξ)) :
    (g : Dist)=∂_{e} (u : Dist) := by
  have hm : (fun ξ : X => (inner ℝ ξ e:ℂ)).HasTemperateGrowth := by fun_prop
  have H : ((𝓕 g : CL2 d) : Dist)=
      (2*Real.pi*Complex.I) • TemperedDistribution.smulLeftCLM (CVec d)
        (fun ξ : X => (inner ℝ ξ e:ℂ)) ((𝓕 u : CL2 d) : Dist) := by
    ext1 φ
    change (((𝓕 g : CL2 d) : Dist) φ) =
      (2*Real.pi*Complex.I) •
        TemperedDistribution.smulLeftCLM (CVec d)
          (fun ξ : X => (inner ℝ ξ e:ℂ)) ((𝓕 u : CL2 d) : Dist) φ
    rw [TemperedDistribution.smulLeftCLM_apply_apply,
      Lp.toTemperedDistribution_apply,Lp.toTemperedDistribution_apply,← integral_smul]
    apply integral_congr_ae
    filter_upwards [h] with ξ hξ
    rw [hξ,SchwartzMap.smulLeftCLM_apply_apply hm,smul_eq_mul]
    simp only [smul_smul]
    congr 1
    ring
  have H' : (𝓕 (g : Dist))=𝓕 (∂_{e} (u : Dist)) := by
    rw [Lp.fourier_toTemperedDistribution_eq,TemperedDistribution.fourier_lineDerivOp_eq,
      Lp.fourier_toTemperedDistribution_eq]
    exact H
  exact (by simpa only [fourierInv_fourier_eq] using
    congrArg (fun T : Dist => 𝓕⁻ T) H')

/-- Real physical scalar pairing, using the existing vector
distribution-coordinate evaluation and literal complexification. -/
theorem real_pair (v : E) (ψ : 𝓢(X,ℝ)) (j : Fin d) :
    ((((complexify d).compLp v : CL2 d) : Dist)
      (ψ.postcompCLM Complex.ofRealCLM)) j =
      ((∫ y : X, ψ y*v y j) : ℂ) := by
  rw [distribution_coord]
  have hi : Integrable (fun y : X => ψ y*v y j) volume :=
    (ψ.memLp 2 volume).integrable_mul
      ((Lp.memLp v).continuousLinearMap_comp
        (EuclideanSpace.proj j : X →L[ℝ] ℝ))
  change (∫ y : X, (ψ y:ℂ)*((complexify d).compLp v y) j)=
    Complex.ofRealCLM (∫ y : X, ψ y*v y j)
  rw [← Complex.ofRealCLM.integral_comp_comm hi]
  apply integral_congr_ae
  filter_upwards [(complexify d).coeFn_compLp v] with y hy
  rw [hy]
  change (ψ y:ℂ)*(v y j:ℂ)=(↑(ψ y*v y j):ℂ)
  exact (Complex.ofReal_mul _ _).symm

/-- All real scalar Schwartz tests give the componentwise distributional
integration by parts, with the correct physical sign. -/
theorem component_weak_of_fourier (u g : E) (e : X)
    (h : (fun ξ : X => wholeFourier d g ξ)=ᵐ[volume]
      fun ξ => ((2*Real.pi*Complex.I)*(inner ℝ ξ e:ℂ)) • wholeFourier d u ξ)
    (ψ : 𝓢(X,ℝ)) (j : Fin d) :
    (∫ y : X, ψ y*g y j)=-(∫ y : X, (∂_{e} ψ) y*u y j) := by
  let c := (complexify d).compLp u
  let w := (complexify d).compLp g
  have eq : (w : Dist)=∂_{e} (c : Dist) :=
    derivative_distribution_of_fourier c w e h
  have H := congrArg (fun T : Dist =>
    T (ψ.postcompCLM Complex.ofRealCLM) j) eq
  rw [TemperedDistribution.lineDerivOp_apply_apply,map_neg,PiLp.neg_apply,
    lineDeriv_postcomp_ofReal] at H
  change (((((complexify d).compLp g : CL2 d) : Dist)
      (ψ.postcompCLM Complex.ofRealCLM)) j) =
    -(((((complexify d).compLp u : CL2 d) : Dist)
      ((∂_{e} ψ).postcompCLM Complex.ofRealCLM)) j) at H
  rw [real_pair g ψ j,real_pair u (∂_{e} ψ) j] at H
  exact Complex.ofReal_injective (by simpa only [Complex.ofReal_neg] using H)

section Divergence

/-- The frequency-weighted scalar Schwartz test is still Schwartz.
This keeps the Euclidean argument valid at every L² trace slice. -/
def weightedTest (i : Fin d) (ψ : CTest d) : CTest d :=
  SchwartzMap.smulLeftCLM ℂ (fun ξ : X => inner ℝ ξ (axis i)) ψ

theorem weightedTest_apply (i : Fin d) (ψ : CTest d) (ξ : X) :
    weightedTest i ψ ξ=(ξ i:ℂ)*ψ ξ := by
  unfold weightedTest
  rw [SchwartzMap.smulLeftCLM_apply_apply (by fun_prop),axis_inner]
  exact Complex.real_smul

/-- The entire divergence functional vanishes if the original
spectral velocity is transverse. No compact-support restriction is
placed on the frequency tests. -/
theorem divergence_distribution_of_transverse (c : CL2 d)
    (h : ∀ᵐ ξ : X ∂volume,
      ∑ i : Fin d,(ξ i:ℂ)*(𝓕 c : CL2 d) ξ i=0) :
    divFunctional c=0 := by
  let b : CL2 d := 𝓕 c
  let C : ℂ := -(2*Real.pi*Complex.I)
  -- The test is chosen by inverse Fourier transform, so the argument
  -- applies to every test of the distribution.
  ext1 φ
  let ψ : CTest d := 𝓕⁻ φ
  have hp : (𝓕 ψ : CTest d)=φ := fourier_fourierInv_eq φ
  rw [← hp,divFunctional_eval]
  have integrable (i : Fin d) : Integrable
      (fun ξ : X => ψ ξ*((ξ i:ℂ)*b ξ i)) volume := by
    have H := ((weightedTest i ψ).memLp 2 volume).integrable_mul
      ((Lp.memLp b).continuousLinearMap_comp (QFAAdmissionReality.coordinate i))
    apply H.congr
    exact .of_forall fun ξ => by
      rw [weightedTest_apply]
      change (ξ i:ℂ)*ψ ξ*b ξ i=_
      ring
  have read (i : Fin d) :
      ((c : Dist) (∂_{axis i} (𝓕 ψ))) i =
        C*(∫ ξ : X, ψ ξ*((ξ i:ℂ)*b ξ i)) := by
    rw [SchwartzMap.lineDerivOp_fourier_eq,← TemperedDistribution.fourier_apply,
      Lp.fourier_toTemperedDistribution_eq]
    change (((b : Dist) (C • weightedTest i ψ)) i)=_
    rw [map_smul,PiLp.smul_apply,smul_eq_mul,distribution_coord]
    congr 1
    apply integral_congr_ae
    exact .of_forall fun ξ => by rw [weightedTest_apply]; ring
  simp_rw [read,← Finset.mul_sum]
  rw [← integral_finsetSum Finset.univ (fun i _ => integrable i)]
  have hz : (∫ ξ : X,∑ i : Fin d, ψ ξ*((ξ i:ℂ)*b ξ i))=0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [h] with ξ hξ
    change (∑ i : Fin d, (ξ i:ℂ)*b ξ i)=0 at hξ
    rw [← Finset.mul_sum,hξ,mul_zero]
  rw [hz,mul_zero] <;> simp

end Divergence
end Distribution

section Physical

variable (d : ℕ)
local notation "X" => Vec d
local notation "E" => Field (euclidean d)
local notation "M" => D3_QFB.EnergyPath.euclidean d

/-- On the registered Euclidean domain the native translation-chart
tests are literal compact smooth functions. -/
theorem test_smooth {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : X → F) (hf : test M f) : ContDiff ℝ ∞ f := by
  simpa [D3_QFB.EnergyPath.euclidean] using hf.2 (0:X)

theorem dx_eq_fderiv {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : X → F) (hf : ContDiff ℝ ∞ f) (i : Fin d) (y : X) :
    dx M f i y=fderiv ℝ f y (axis i) := by
  have hl : HasDerivAt (fun r : ℝ => y+r • axis i) (axis i) 0 := by
    simpa only [zero_smul,add_zero] using
      ((hasDerivAt_id (0:ℝ)).smul_const (axis i)).const_add y
  have H := ((hf.differentiable (by simp) y).hasFDerivAt)
    .comp_hasDerivAt_of_eq hl (by simp)
  exact H.deriv

private def componentSchwartz (φ : X → X) (hφ : test M φ) (j : Fin d) :
    𝓢(X,ℝ) :=
  (hφ.1.comp_left (g:=EuclideanSpace.proj j : X →L[ℝ] ℝ) (map_zero _)).toSchwartzMap
    ((EuclideanSpace.proj j : X →L[ℝ] ℝ).contDiff.comp (test_smooth d φ hφ))

theorem componentSchwartz_apply (φ : X → X) (hφ : test M φ)
    (j : Fin d) (y : X) : componentSchwartz d φ hφ j y=φ y j := rfl

theorem componentSchwartz_dx (φ : X → X) (hφ : test M φ)
    (i j : Fin d) (y : X) :
    (∂_{axis i} (componentSchwartz d φ hφ j)) y=(dx M φ i y) j := by
  rw [SchwartzMap.lineDerivOp_apply_eq_fderiv,dx_eq_fderiv d φ (test_smooth d φ hφ)]
  have H := ((EuclideanSpace.proj j : X →L[ℝ] ℝ).hasFDerivAt.comp y
    ((test_smooth d φ hφ).differentiable (by simp) y).hasFDerivAt).fderiv
  change fderiv ℝ (fun z => φ z j) y (axis i)=_
  exact congrArg (fun L : X →L[ℝ] ℝ => L (axis i)) H

/-- Converse physical gradient readout for every smooth compact
vector test, using finite coordinate sums of the actual test. -/
theorem weakGradient_of_fourier (u : E) (g : Fin d → E)
    (h : ∀ i : Fin d, (fun ξ : X => wholeFourier d (g i) ξ)=ᵐ[volume]
      fun ξ => ((2*Real.pi*Complex.I)*(ξ i:ℂ)) • wholeFourier d u ξ) :
    weakGradient M (fun y => u y) (fun i y => g i y) := by
  intro i φ hφ
  let ψ := componentSchwartz d φ hφ
  have hi (j : Fin d) : Integrable (fun y : X => g i y j*φ y j) volume := by
    exact ((Lp.memLp (g i)).continuousLinearMap_comp
      (EuclideanSpace.proj j : X →L[ℝ] ℝ)).integrable_mul
        ((ψ j).memLp 2 volume)
  have hj (j : Fin d) : Integrable (fun y : X => u y j*(dx M φ i y) j) volume := by
    have H := ((Lp.memLp u).continuousLinearMap_comp
      (EuclideanSpace.proj j : X →L[ℝ] ℝ)).integrable_mul
        ((∂_{axis i} (ψ j)).memLp 2 volume)
    exact H.congr (.of_forall fun y => by
      change u y j*(∂_{axis i} (ψ j)) y=_
      rw [componentSchwartz_dx])
  have pair (j : Fin d) :
      (∫ y : X,g i y j*φ y j)=-(∫ y : X,u y j*(dx M φ i y) j) := by
    have H := component_weak_of_fourier u (g i) (axis i)
      (by simpa only [axis_inner] using h i) (ψ j) j
    simp_rw [componentSchwartz_apply,componentSchwartz_dx,mul_comm] at H
    exact H
  have inner (v w : X) : ⟪v,w⟫_ℝ=∑ j : Fin d,v j*w j := by
    simp [PiLp.inner_apply,RCLike.inner_apply,mul_comm]
  change (∫ y : X,⟪g i y,φ y⟫_ℝ)=-(∫ y : X,⟪u y,dx M φ i y⟫_ℝ)
  simp_rw [inner]
  rw [integral_finsetSum Finset.univ (fun j _ => hi j),
    integral_finsetSum Finset.univ (fun j _ => hj j),← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl (fun j _ => pair j)

/-- Converse weak-divergence readout on the original physical field,
without requiring a first-derivative class. -/
theorem weakDiv_of_fourier (u : E)
    (h : ∀ᵐ ξ : X ∂volume,∑ i : Fin d,(ξ i:ℂ)*wholeFourier d u ξ i=0) :
    weakDiv M (fun y => u y) := by
  intro φ hφ
  let ψ : 𝓢(X,ℝ) := hφ.1.toSchwartzMap (test_smooth d φ hφ)
  let c : CL2 d := (complexify d).compLp u
  have hz := divergence_distribution_of_transverse c h
  have H := congrArg (fun L : CTest d →L[ℂ] ℂ =>
    L (ψ.postcompCLM Complex.ofRealCLM)) hz
  rw [divFunctional_eval,ContinuousLinearMap.zero_apply] at H
  simp_rw [lineDeriv_postcomp_ofReal] at H
  have pair (i : Fin d) :
      ((c : 𝓢'(X,CVec d)) ((∂_{axis i} ψ).postcompCLM Complex.ofRealCLM)) i =
        ((∫ y : X, (dx M φ i y)*u y i):ℂ) := by
    rw [real_pair u (∂_{axis i} ψ) i]
    congr 1
    apply integral_congr
    intro y
    rw [SchwartzMap.lineDerivOp_apply_eq_fderiv,dx_eq_fderiv d φ (test_smooth d φ hφ)]
    rfl
  change (∑ i : Fin d,
    ((c : 𝓢'(X,CVec d)) ((∂_{axis i} ψ).postcompCLM Complex.ofRealCLM)) i)=0 at H
  simp_rw [pair] at H
  have hi (i : Fin d) : Integrable (fun y : X => u y i*dx M φ i y) volume := by
    have hI := ((Lp.memLp u).continuousLinearMap_comp
      (EuclideanSpace.proj i : X →L[ℝ] ℝ)).integrable_mul
        ((∂_{axis i} ψ).memLp 2 volume)
    exact hI.congr (.of_forall fun y => by
      change u y i*(∂_{axis i} ψ) y=_
      rw [SchwartzMap.lineDerivOp_apply_eq_fderiv,dx_eq_fderiv d φ (test_smooth d φ hφ)]
      rfl)
  change (∫ y : X,∑ i : Fin d,u y i*dx M φ i y)=0
  rw [integral_finsetSum Finset.univ (fun i _ => hi i)]
  have eq (i : Fin d) : (∫ y : X,u y i*dx M φ i y)=
      ∫ y : X,dx M φ i y*u y i := by
    apply integral_congr
    intro y
    exact mul_comm _ _
  simp_rw [eq]
  exact_mod_cast H

end Physical

section Graph

open FourierTrace StokesSpectrum
open O6EuclideanEnergyReadout O6EuclideanDissipation
variable (q : ℕ)
local notation "d" => (q+2)
local notation "G" => FourierTrace.euclidean d
local notation "M" => D3_QFB.EnergyPath.euclidean d
local notation "E" => Field M
local notation "s" => ((q:ℝ)/2)

/-- The reconstructed physical gradient classes are the actual
distributional derivatives of the same high-coordinate trace. -/
theorem matched_weakGradient (u : H G) (v : E)
    (h : Matches q s (J G u) v) :
    weakGradient M (fun y => v y) (fun i y => derivativeRead q i u y) := by
  apply weakGradient_of_fourier d v (fun i => derivativeRead q i u)
  intro i
  have he := derivativeRead_matches q i u v h
  filter_upwards [he] with ξ hξ
  rw [hξ]
  congr 1
  unfold angular
  push_cast
  ring

/-- The native solenoidal graph constraint implies physical weak
divergence at every trace coordinate. -/
theorem matched_weakDiv (r : ℝ) (u : H G) (v : E) (h : Matches q r u v) :
    weakDiv M (fun y => v y) := by
  apply weakDiv_of_fourier d v
  filter_upwards [h,u.property] with ξ he hu
  rw [he]
  simp only [coefficients,PiLp.smul_apply,Complex.real_smul]
  simp_rw [mul_left_comm (↑(ξ _) : ℂ) (↑(G.m ξ^(-r/2)) : ℂ)]
  rw [← Finset.mul_sum]
  change (G.m ξ^(-r/2):ℂ)*(∑ i : Fin d,(ξ i:ℂ)*u.val ξ i)=0
  have hz : ∑ i : Fin d,(ξ i:ℂ)*u.val ξ i=0 := hu.2
  rw [hz,mul_zero]

end Graph

#check @derivative_distribution_of_fourier
#check @divergence_distribution_of_transverse
#check @weakGradient_of_fourier
#check @weakDiv_of_fourier
#check @matched_weakGradient
#check @matched_weakDiv

end
end AttackOnStokes.Bridges.O6EuclideanWeakSpatial
