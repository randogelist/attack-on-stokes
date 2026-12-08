import MasterPackage.WeilThetaGaussianNodeIntervalArithmeticV61_uncompiled
import MasterPackage.WeilThetaGaussianRationalNodesV57_uncompiled

set_option autoImplicit false
noncomputable section

namespace MasterPackage.WeilThetaGaussianAllMomentsV62

open MasterPackage.WeilThetaGaussianNodeIntervalArithmeticV61
open MasterPackage.WeilThetaGaussianRationalNodesV57
open MasterPackage.WeilThetaMomentDensityV55
open MasterPackage.WeilThetaMomentDerivativeV53
open MasterPackage.WeilThetaMomentQuadratureV52
open MasterPackage.WeilThetaContourBridgeV51

/-!
SOURCE ONLY — UNCOMPILED.

V61 constructs one rational Gaussian interval table for one moment
index. This module lifts that construction to the entire finite moment
range k<K and obtains V57's ThetaMomentTable directly.

The only finite arithmetic choices are:
  - a rational contour height T >= 1;
  - a Gaussian truncation N;
  - a unit-mesh size J;
  - a Leibniz pi precision p;
  - a logarithm-series precision Nlog;
  - dyadic exponential scales for every (moment, mesh-node, Gaussian
    summand) triple.

All interval endpoints are rational. Each endpoint enclosure is
generated from V58/V59/V60 and finite rational interval arithmetic;
the node interval table's common width is the finite sum of its
individual widths, so no additional interval-error oracle is needed.

This is still a source-level rational certificate constructor.
The scale witnesses are explicit proof inputs; no floating-point
evaluator and no Lean execution is silently invoked.
-/

/-- Build the complete V57 family of rational Gaussian node tables for
    all retained logarithmic moments k<K. -/
def generatedGaussianThetaNodeIntervalTables
    (T : ℚ) (N K J p Nlog : ℕ)
    (hT : 1≤T) (hJ : 0<J)
    (sLower sUpper : ℕ→ℕ→ℕ→ℕ)
    (hLowerScale : ∀ k, k<K → ∀ j, j<J → ∀ n,
      leibnizPiLower p*((n+1:ℚ)^2)*rationalUnitTime T J j
        ≤(2:ℚ)^(sLower k j n))
    (hUpperScale : ∀ k, k<K → ∀ j, j<J → ∀ n,
      leibnizPiUpper p*((n+1:ℚ)^2)*rationalUnitTime T J j
        ≤(2:ℚ)^(sUpper k j n)) :
    GaussianThetaNodeIntervalTables (T:ℝ) N K J where
  moment := fun k hk =>
    generatedGaussianNodeIntervalTable T N k J p Nlog hT hJ
      (fun j n => sLower k j n)
      (fun j hj n => hLowerScale k hk j hj n)
      (fun j n => sUpper k j n)
      (fun j hj n => hUpperScale k hk j hj n)

/-- The generated rational node intervals become V57's complete
    derivative-certified theta-moment table. -/
def generatedCertifiedThetaMomentTable
    (T : ℚ) (N K J p Nlog : ℕ)
    (hT : 1≤T) (hJ : 0<J)
    (sLower sUpper : ℕ→ℕ→ℕ→ℕ)
    (hLowerScale : ∀ k, k<K → ∀ j, j<J → ∀ n,
      leibnizPiLower p*((n+1:ℚ)^2)*rationalUnitTime T J j
        ≤(2:ℚ)^(sLower k j n))
    (hUpperScale : ∀ k, k<K → ∀ j, j<J → ∀ n,
      leibnizPiUpper p*((n+1:ℚ)^2)*rationalUnitTime T J j
        ≤(2:ℚ)^(sUpper k j n)) :
    CertifiedThetaMomentTable (T:ℝ) K :=
  (generatedGaussianThetaNodeIntervalTables T N K J p Nlog hT hJ
    sLower sUpper hLowerScale hUpperScale).toCertifiedThetaMomentTable
      (by exact_mod_cast hT) hJ

/-- Public coefficient table consumed by the V52 theta contour packet. -/
def generatedThetaMomentTable
    (T : ℚ) (N K J p Nlog : ℕ)
    (hT : 1≤T) (hJ : 0<J)
    (sLower sUpper : ℕ→ℕ→ℕ→ℕ)
    (hLowerScale : ∀ k, k<K → ∀ j, j<J → ∀ n,
      leibnizPiLower p*((n+1:ℚ)^2)*rationalUnitTime T J j
        ≤(2:ℚ)^(sLower k j n))
    (hUpperScale : ∀ k, k<K → ∀ j, j<J → ∀ n,
      leibnizPiUpper p*((n+1:ℚ)^2)*rationalUnitTime T J j
        ≤(2:ℚ)^(sUpper k j n)) :
    ThetaMomentTable (T:ℝ) K :=
  (generatedCertifiedThetaMomentTable T N K J p Nlog hT hJ
    sLower sUpper hLowerScale hUpperScale).toThetaMomentTable

/-- The coefficient error for any retained moment is the sum of:
    V55's analytic mesh derivative error, V56's Gaussian tail, and
    the rational interval rounding width generated in V61. -/
theorem GENERATED_MOMENT_COEFFICIENT_ENCLOSURE
    (T : ℚ) (N K J p Nlog : ℕ)
    (hT : 1≤T) (hJ : 0<J)
    (sLower sUpper : ℕ→ℕ→ℕ→ℕ)
    (hLowerScale : ∀ k, k<K → ∀ j, j<J → ∀ n,
      leibnizPiLower p*((n+1:ℚ)^2)*rationalUnitTime T J j
        ≤(2:ℚ)^(sLower k j n))
    (hUpperScale : ∀ k, k<K → ∀ j, j<J → ∀ n,
      leibnizPiUpper p*((n+1:ℚ)^2)*rationalUnitTime T J j
        ≤(2:ℚ)^(sUpper k j n))
    (k : ℕ) (hk : k<K) :
    ‖(generatedThetaMomentTable T N K J p Nlog hT hJ
        sLower sUpper hLowerScale hUpperScale).coefficient k-
      thetaMoment (T:ℝ) k‖ ≤
        thetaUnitMomentDerivativeBound (T:ℝ) k/(J:ℝ)+
          gaussianUnitMomentError (T:ℝ) N k+
            ((generatedGaussianThetaNodeIntervalTables T N K J p Nlog
              hT hJ sLower sUpper hLowerScale hUpperScale).moment k hk).roundingRadius := by
  exact (generatedGaussianThetaNodeIntervalTables T N K J p Nlog
    hT hJ sLower sUpper hLowerScale hUpperScale).COEFFICIENT_ENCLOSURE
      (by exact_mod_cast hT) hJ k hk

/-- All moment coefficients used by the contour polynomial are now
    generated from finite rational Gaussian certificates. -/
theorem GENERATED_ALL_MOMENT_COEFFICIENT_ENCLOSURES
    (T : ℚ) (N K J p Nlog : ℕ)
    (hT : 1≤T) (hJ : 0<J)
    (sLower sUpper : ℕ→ℕ→ℕ→ℕ)
    (hLowerScale : ∀ k, k<K → ∀ j, j<J → ∀ n,
      leibnizPiLower p*((n+1:ℚ)^2)*rationalUnitTime T J j
        ≤(2:ℚ)^(sLower k j n))
    (hUpperScale : ∀ k, k<K → ∀ j, j<J → ∀ n,
      leibnizPiUpper p*((n+1:ℚ)^2)*rationalUnitTime T J j
        ≤(2:ℚ)^(sUpper k j n)) :
    ∀ k, ∀ hk : k<K,
      ‖(generatedThetaMomentTable T N K J p Nlog hT hJ
          sLower sUpper hLowerScale hUpperScale).coefficient k-
        thetaMoment (T:ℝ) k‖ ≤
          thetaUnitMomentDerivativeBound (T:ℝ) k/(J:ℝ)+
            gaussianUnitMomentError (T:ℝ) N k+
              ((generatedGaussianThetaNodeIntervalTables T N K J p Nlog
                hT hJ sLower sUpper hLowerScale hUpperScale).moment k hk).roundingRadius := by
  intro k hk
  exact GENERATED_MOMENT_COEFFICIENT_ENCLOSURE T N K J p Nlog hT hJ
    sLower sUpper hLowerScale hUpperScale k hk

/-- Re-express a generated table at the exact real height of a
    registered contour edge. This transport changes no coefficient or
    interval endpoint; it only reconciles the rational T name with the
    edge region's real parameter. -/
def generatedThetaMomentTableOnRegion
    {a b : ℂ} (R : ThetaEdgeRegion a b)
    (T : ℚ) (N K J p Nlog : ℕ)
    (hT : 1≤T) (hJ : 0<J)
    (hTR : (T:ℝ)=R.T)
    (sLower sUpper : ℕ→ℕ→ℕ→ℕ)
    (hLowerScale : ∀ k, k<K → ∀ j, j<J → ∀ n,
      leibnizPiLower p*((n+1:ℚ)^2)*rationalUnitTime T J j
        ≤(2:ℚ)^(sLower k j n))
    (hUpperScale : ∀ k, k<K → ∀ j, j<J → ∀ n,
      leibnizPiUpper p*((n+1:ℚ)^2)*rationalUnitTime T J j
        ≤(2:ℚ)^(sUpper k j n)) :
    ThetaMomentTable R.T K := by
  rw [← hTR]
  exact generatedThetaMomentTable T N K J p Nlog hT hJ
    sLower sUpper hLowerScale hUpperScale

/-- Assemble the generated rational Gaussian moment table into an
    existing V52 contour-edge packet. Xi/derivative/quotient node
    certificates remain independent inputs. -/
def generatedThetaMomentEdgePacket
    {a b : ℂ} (R : ThetaEdgeRegion a b)
    (T : ℚ) (N J p Nlog : ℕ)
    (hT : 1≤T) (hJ : 0<J)
    (hTR : (T:ℝ)=R.T)
    (sLower sUpper : ℕ→ℕ→ℕ→ℕ)
    (hLowerScale : ∀ k, k<R.K → ∀ j, j<J → ∀ n,
      leibnizPiLower p*((n+1:ℚ)^2)*rationalUnitTime T J j
        ≤(2:ℚ)^(sLower k j n))
    (hUpperScale : ∀ k, k<R.K → ∀ j, j<J → ∀ n,
      leibnizPiUpper p*((n+1:ℚ)^2)*rationalUnitTime T J j
        ≤(2:ℚ)^(sUpper k j n))
    (nodes : R.EdgeNodePacket
      (thetaMomentPacketForEdge R
        (generatedThetaMomentTableOnRegion R T N R.K J p Nlog
          hT hJ hTR sLower sUpper hLowerScale hUpperScale) R.hT)) :
    ThetaMomentEdgePacket a b where
  region := R
  moments := generatedThetaMomentTableOnRegion R T N R.K J p Nlog
    hT hJ hTR sLower sUpper hLowerScale hUpperScale
  hT := R.hT
  nodes := nodes

end MasterPackage.WeilThetaGaussianAllMomentsV62

#print axioms MasterPackage.WeilThetaGaussianAllMomentsV62.generatedGaussianThetaNodeIntervalTables
#print axioms MasterPackage.WeilThetaGaussianAllMomentsV62.GENERATED_MOMENT_COEFFICIENT_ENCLOSURE
#print axioms MasterPackage.WeilThetaGaussianAllMomentsV62.GENERATED_ALL_MOMENT_COEFFICIENT_ENCLOSURES
