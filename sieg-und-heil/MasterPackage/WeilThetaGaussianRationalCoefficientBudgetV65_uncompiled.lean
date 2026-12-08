import MasterPackage.WeilThetaGaussianMajorantV64_uncompiled
import MasterPackage.WeilThetaGaussianCanonicalScalesV63_uncompiled
import MasterPackage.WeilThetaGaussianLogRationalV60_uncompiled
import MasterPackage.WeilThetaGaussianMomentNodesV56_uncompiled

set_option autoImplicit false
noncomputable section

namespace MasterPackage.WeilThetaGaussianRationalCoefficientBudgetV65

open MasterPackage.WeilThetaGaussianMajorantV64
open MasterPackage.WeilThetaGaussianCanonicalScalesV63
open MasterPackage.WeilThetaGaussianLogRationalV60
open MasterPackage.WeilThetaGaussianMomentNodesV56
open MasterPackage.WeilThetaMomentDensityV55
open MasterPackage.WeilThetaMomentDerivativeV53
open MasterPackage.WeilThetaMomentQuadratureV52
open MasterPackage.WeilThetaGaussianRationalNodesV57

/-!
SOURCE ONLY — UNCOMPILED.

V64 bounds the native Fourier derivative constant by a rational 48,
hence the theta-prefactor derivative by 26. V60 gives rational upper
bounds for the logarithmic weights. V56 gives a rational polynomial
majorant for the infinite Gaussian tail.

This module therefore replaces the remaining real analytic terms in
V63's coefficient error budget by rational endpoints. For rational
T>=1, the coefficient uncertainty becomes a rational number:

  (T-1)^2 * D_k^rat(T,Nlog)/J
    + (T-1) * 2/(1+(N+1)^2) * w_k^upper(T,Nlog)
    + node_rounding_radius.

The first term encloses the derivative quadrature error, the second
encloses the omitted infinite Gaussian tail, and the third is V63's
finite rational node-interval width. This is the first all-rational
upper bound on the V51/V52 theta-moment coefficient error budget.

All expressions are exact rationals. No floating point or untrusted
numeric output is introduced.
-/

/-- Rational upper bound for the k-th moment-density derivative. -/
def thetaMomentDensityDerivativeRationalBound
    (T : ℚ) (Nlog k : ℕ) : ℚ :=
  (26*(logHalfUpper T Nlog)^k+
    (k:ℚ)*(logHalfUpper T Nlog)^(k-1))/(k.factorial:ℚ)

/-- Rational upper bound for the affine unit-mesh derivative. -/
def thetaUnitMomentDerivativeRationalBound
    (T : ℚ) (Nlog k : ℕ) : ℚ :=
  (T-1)^2*thetaMomentDensityDerivativeRationalBound T Nlog k

/-- Rational upper bound for the derivative contribution L/J. -/
def thetaUnitMeshErrorRational
    (T : ℚ) (Nlog k J : ℕ) : ℚ :=
  thetaUnitMomentDerivativeRationalBound T Nlog k/(J:ℚ)

/-- Rational upper bound for the infinite Gaussian truncation error. -/
def gaussianMomentTailErrorRational
    (T : ℚ) (N Nlog k : ℕ) : ℚ :=
  (T-1)*(2/(1+((N:ℚ)+1)^2))*momentWeightUpper T Nlog k

/-- Combine all rationally certified pieces for one moment coefficient. -/
def gaussianMomentCoefficientErrorRational
    (T : ℚ) (N Nlog k J : ℕ) (roundingRadius : ℚ) : ℚ :=
  thetaUnitMeshErrorRational T Nlog k J+
    gaussianMomentTailErrorRational T N Nlog k+
      roundingRadius

theorem thetaMomentDensityDerivativeRationalBound_nonneg
    (T : ℚ) (Nlog k : ℕ) (hT : 1≤T) :
    0≤thetaMomentDensityDerivativeRationalBound T Nlog k := by
  unfold thetaMomentDensityDerivativeRationalBound
  have hlog := LOG_HALF_UPPER_NONNEG T hT Nlog
  positivity

/-- The rational derivative envelope dominates V55's analytic envelope. -/
theorem THETA_MOMENT_DERIVATIVE_RATIONAL_BOUND
    (T : ℚ) (Nlog k : ℕ) (hT : 1≤T) :
    thetaMomentDensityDerivativeBound (T:ℝ) k ≤
      (thetaMomentDensityDerivativeRationalBound T Nlog k:ℚ) := by
  have hlog := LOG_HALF_RATIONAL_ENCLOSURE T hT Nlog
  have hL0 : 0≤Real.log (T:ℝ)/2 :=
    le_trans (by exact_mod_cast (show 0≤logHalfPartial T Nlog by
      have h := LOG_HALF_UPPER_NONNEG T hT Nlog
      unfold logHalfUpper at h
      have ht := logHalfTailRadius_nonneg T hT Nlog
      linarith)) hlog.1
  have hU0 : 0≤(logHalfUpper T Nlog:ℝ) := by
    exact_mod_cast LOG_HALF_UPPER_NONNEG T hT Nlog
  have hLleU : Real.log (T:ℝ)/2≤(logHalfUpper T Nlog:ℝ) := hlog.2
  have hpref : thetaPrefactorDerivativeBound≤26 :=
    thetaPrefactorDerivativeBound_le_26
  have hpowK := pow_le_pow_left₀ hL0 hLleU k
  have hpowKm1 := pow_le_pow_left₀ hL0 hLleU (k-1)
  have hnum :
      thetaPrefactorDerivativeBound*(Real.log (T:ℝ)/2)^k+
        (k:ℝ)*(Real.log (T:ℝ)/2)^(k-1) ≤
      26*(logHalfUpper T Nlog:ℝ)^k+
        (k:ℝ)*(logHalfUpper T Nlog:ℝ)^(k-1) := by
    apply add_le_add
    · calc
        thetaPrefactorDerivativeBound*(Real.log (T:ℝ)/2)^k
            ≤ thetaPrefactorDerivativeBound*(logHalfUpper T Nlog:ℝ)^k :=
              mul_le_mul_of_nonneg_left hpowK (by positivity)
        _ ≤ 26*(logHalfUpper T Nlog:ℝ)^k :=
              mul_le_mul_of_nonneg_right hpref (pow_nonneg hU0 _)
    · exact mul_le_mul_of_nonneg_left hpowKm1 (by positivity)
  have hfac : 0<(k.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos k
  unfold thetaMomentDensityDerivativeBound
  rw [show ((thetaMomentDensityDerivativeRationalBound T Nlog k:ℚ):ℝ)=
    (26*(logHalfUpper T Nlog:ℝ)^k+
      (k:ℝ)*(logHalfUpper T Nlog:ℝ)^(k-1))/(k.factorial:ℝ) by
        simp [thetaMomentDensityDerivativeRationalBound]]
  exact div_le_div_of_nonneg_right hnum hfac.le

/-- The affine derivative error is bounded by a rational quantity. -/
theorem THETA_UNIT_MESH_RATIONAL_BOUND
    (T : ℚ) (Nlog k J : ℕ)
    (hT : 1≤T) (hJ : 0<J) :
    thetaUnitMomentDerivativeBound (T:ℝ) k/(J:ℝ) ≤
      (thetaUnitMeshErrorRational T Nlog k J:ℚ) := by
  have hder := THETA_MOMENT_DERIVATIVE_RATIONAL_BOUND T Nlog k hT
  have hscale : 0≤((T:ℝ)-1)^2 := sq_nonneg _
  have hscaled :
      ((T:ℝ)-1)^2*thetaMomentDensityDerivativeBound (T:ℝ) k ≤
        ((T:ℝ)-1)^2*
          (thetaMomentDensityDerivativeRationalBound T Nlog k:ℚ) :=
    mul_le_mul_of_nonneg_left hder hscale
  have hcast :
      ((T:ℝ)-1)^2*
        (thetaMomentDensityDerivativeRationalBound T Nlog k:ℚ) =
      (thetaUnitMomentDerivativeRationalBound T Nlog k:ℚ) := by
    simp [thetaUnitMomentDerivativeRationalBound]
  have hJreal : 0<(J:ℝ) := by exact_mod_cast hJ
  unfold thetaUnitMomentDerivativeBound thetaUnitMeshErrorRational
  rw [hcast]
  exact div_le_div_of_nonneg_right hscaled (by positivity)

theorem gaussianMomentTailErrorRational_nonneg
    (T : ℚ) (N Nlog k : ℕ) (hT : 1≤T) :
    0≤gaussianMomentTailErrorRational T N Nlog k := by
  unfold gaussianMomentTailErrorRational
  have hlog := LOG_HALF_UPPER_NONNEG T hT Nlog
  unfold momentWeightUpper
  have hfactorial : 0<(k.factorial:ℚ) := by positivity
  positivity

/-- V56's analytic Gaussian tail is bounded by the rational polynomial
    truncation error and V60's rational log-weight upper endpoint. -/
theorem GAUSSIAN_MOMENT_TAIL_RATIONAL_BOUND
    (T : ℚ) (N Nlog k : ℕ) (hT : 1≤T) :
    gaussianUnitMomentError (T:ℝ) N k ≤
      (gaussianMomentTailErrorRational T N Nlog k:ℚ) := by
  have hTreal : 1≤(T:ℝ) := by exact_mod_cast hT
  have htail := gaussianTailRadius_rational_le N
  have hlog := MOMENT_WEIGHT_RATIONAL_ENCLOSURE T hT Nlog k
  have hweight0 : 0≤momentWeight k (T:ℝ) :=
    momentWeight_nonneg k (T:ℝ) hTreal
  have hTminus : 0≤(T:ℝ)-1 := by linarith
  have hscale :
      ((T:ℝ)-1)*gaussianTailRadius N ≤
        ((T:ℝ)-1)*(2/(1+((N:ℝ)+1)^2)) :=
    mul_le_mul_of_nonneg_left htail hTminus
  have hmain :
      ((T:ℝ)-1)*gaussianTailRadius N*momentWeight k (T:ℝ) ≤
      ((T:ℝ)-1)*(2/(1+((N:ℝ)+1)^2))*
        (momentWeightUpper T Nlog k:ℚ) := by
    calc
      _ ≤ ((T:ℝ)-1)*(2/(1+((N:ℝ)+1)^2))*
            momentWeight k (T:ℝ) :=
        mul_le_mul_of_nonneg_right hscale hweight0
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left hlog.2.2
        positivity
  unfold gaussianUnitMomentError gaussianMomentTailErrorRational
  have hcast :
      ((T:ℝ)-1)*(2/(1+((N:ℝ)+1)^2))*
          (momentWeightUpper T Nlog k:ℚ) =
        ((gaussianMomentTailErrorRational T N Nlog k:ℚ):ℝ) := by
    simp [gaussianMomentTailErrorRational,div_eq_mul_inv]
    ring
  rw [hcast]
  exact hmain

/-- The full V63 coefficient budget now has a rational upper endpoint. -/
theorem AUTO_GAUSSIAN_COEFFICIENT_ERROR_RATIONAL
    (T : ℚ) (N K J p Nlog : ℕ)
    (hT : 1≤T) (hJ : 0<J) (k : ℕ) (hk : k<K) :
    ‖(autoGaussianThetaMomentTable T N K J p Nlog hT hJ).coefficient k-
      thetaMoment (T:ℝ) k‖ ≤
        (gaussianMomentCoefficientErrorRational T N Nlog k J
          ((autoGaussianThetaNodeIntervalTables T N K J p Nlog hT hJ)
            .moment k hk).roundingRadius:ℚ) := by
  have hbase := AUTO_GAUSSIAN_MOMENT_COEFFICIENT_ENCLOSURE
    T N K J p Nlog hT hJ k hk
  have hmesh := THETA_UNIT_MESH_RATIONAL_BOUND T Nlog k J hT hJ
  have htail := GAUSSIAN_MOMENT_TAIL_RATIONAL_BOUND T N Nlog k hT
  unfold gaussianMomentCoefficientErrorRational
  exact hbase.trans (add_le_add (add_le_add hmesh htail) le_rfl)

end MasterPackage.WeilThetaGaussianRationalCoefficientBudgetV65

#print axioms MasterPackage.WeilThetaGaussianRationalCoefficientBudgetV65.THETA_MOMENT_DERIVATIVE_RATIONAL_BOUND
#print axioms MasterPackage.WeilThetaGaussianRationalCoefficientBudgetV65.GAUSSIAN_MOMENT_TAIL_RATIONAL_BOUND
#print axioms MasterPackage.WeilThetaGaussianRationalCoefficientBudgetV65.AUTO_GAUSSIAN_COEFFICIENT_ERROR_RATIONAL
