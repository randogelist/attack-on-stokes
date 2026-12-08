import MasterPackage.WeilThetaGaussianMomentNodesV56_uncompiled

set_option autoImplicit false
noncomputable section

open Set
open scoped BigOperators Topology

namespace MasterPackage.WeilThetaGaussianRationalNodesV57

open WeilContourMeshV48
open WeilXiThetaPolynomialV50
open WeilThetaMomentDerivativeV53
open WeilThetaMomentDensityV55
open WeilThetaGaussianMomentNodesV56
open WeilThetaMomentQuadratureV52
open WeilThetaContourBridgeV51

/-!
SOURCE ONLY — UNCOMPILED.

Replace the exact finite Real.exp expressions used at the V56 mesh nodes
by rational interval midpoints. Each interval certificate brackets the
exact finite Gaussian moment-node value. A uniform half-width is carried
for the finite mesh table.

The proof adds:
  (i) rational interval midpoint error;
  (ii) V56's analytic infinite Gaussian tail;
  (iii) V55's derivative-derived mesh Lipschitz bound.

The resulting V53 CertifiedMomentQuadrature contains only rational
node values, exact analytic error radii and a finite node interval table.
The rational interval inequalities are explicit certificate inputs;
an external interval evaluator may produce them, but no evaluator or
machine output is assumed by this source.
-/

/-- Real-valued finite Gaussian node, before coercion to ℂ. -/
def gaussianUnitMomentValueReal
    (T : ℝ) (N k J j : ℕ) : ℝ :=
  (T-1)*finiteMomentDensity N k
    (1+(T-1)*unitNode J j)

/-- Rational interval for one exact finite Gaussian moment node. -/
structure GaussianNodeRationalInterval
    (T : ℝ) (N k J j : ℕ) where
  lower : ℚ
  upper : ℚ
  ordered : lower≤upper
  lower_le_value : (lower:ℝ)≤gaussianUnitMomentValueReal T N k J j
  value_le_upper : gaussianUnitMomentValueReal T N k J j≤(upper:ℝ)

namespace GaussianNodeRationalInterval

variable {T : ℝ} {N k J j : ℕ}
variable (P : GaussianNodeRationalInterval T N k J j)

def midpoint : ℝ := (((P.lower+P.upper)/2:ℚ):ℝ)

def halfWidth : ℝ := (((P.upper-P.lower)/2:ℚ):ℝ)

theorem halfWidth_nonneg : 0≤P.halfWidth := by
  unfold halfWidth
  positivity

theorem MIDPOINT_ERROR :
    |P.midpoint-gaussianUnitMomentValueReal T N k J j|≤P.halfWidth := by
  have hlo : (P.lower:ℝ)≤P.midpoint := by
    unfold midpoint
    exact_mod_cast (show P.lower≤(P.lower+P.upper)/2 by linarith [P.ordered])
  have hhi : P.midpoint≤(P.upper:ℝ) := by
    unfold midpoint
    exact_mod_cast (show (P.lower+P.upper)/2≤P.upper by linarith [P.ordered])
  have hlow :
      P.midpoint-P.halfWidth≤gaussianUnitMomentValueReal T N k J j := by
    unfold midpoint halfWidth
    have := P.lower_le_value
    push_cast at *
    linarith
  have hhigh :
      gaussianUnitMomentValueReal T N k J j≤P.midpoint+P.halfWidth := by
    unfold midpoint halfWidth
    have := P.value_le_upper
    push_cast at *
    linarith
  exact abs_le.mpr ⟨by linarith,by linarith⟩

end GaussianNodeRationalInterval

/-- All rational mesh intervals for one fixed finite Gaussian moment. -/
structure GaussianNodeIntervalTable
    (T : ℝ) (N k J : ℕ) where
  node : ∀ j : ℕ, j<J → GaussianNodeRationalInterval T N k J j
  uniformHalfWidth : ℚ
  uniformHalfWidth_nonneg : 0≤uniformHalfWidth
  halfWidth_bound : ∀ j hj,
    (node j hj).halfWidth≤(uniformHalfWidth:ℝ)

namespace GaussianNodeIntervalTable

variable {T : ℝ} {N k J : ℕ}
variable (P : GaussianNodeIntervalTable T N k J)

def roundingRadius : ℝ := (P.uniformHalfWidth:ℝ)

theorem roundingRadius_nonneg : 0≤P.roundingRadius := by
  exact_mod_cast P.uniformHalfWidth_nonneg

def midpointValue (j : ℕ) (hj : j<J) : ℂ :=
  (P.node j hj).midpoint

theorem MIDPOINT_NODE_ERROR (j : ℕ) (hj : j<J) :
    ‖P.midpointValue j hj-gaussianUnitMomentValue T N k J j‖≤
      P.roundingRadius := by
  have h := (P.node j hj).MIDPOINT_ERROR
  have hwidth := P.halfWidth_bound j hj
  have hwidth' : (P.node j hj).halfWidth≤P.roundingRadius := by
    simpa [roundingRadius] using hwidth
  have hreal := h.trans hwidth'
  change ‖((P.node j hj).midpoint:ℂ)-
    gaussianUnitMomentValue T N k J j‖≤P.roundingRadius
  rw [show gaussianUnitMomentValue T N k J j =
    (gaussianUnitMomentValueReal T N k J j:ℂ) by
      simp [gaussianUnitMomentValue,gaussianUnitMomentValueReal]]
  simpa only [Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs] using hreal

/-- The uniform rational-rounding radius plus the analytic Gaussian tail. -/
def totalNodeError (T : ℝ) (N k : ℕ) : ℝ :=
  gaussianUnitMomentError T N k+P.roundingRadius

theorem totalNodeError_nonneg (hT : 1≤T) :
    0≤P.totalNodeError T N k :=
  add_nonneg (gaussianUnitMomentError_nonneg T N k hT)
    P.roundingRadius_nonneg

/-- Rational midpoint values are enclosed around the true unit moment
    integrand, not just the finite Gaussian approximation. -/
theorem TOTAL_NODE_ERROR (hT : 1≤T) (j : ℕ) (hj : j<J) :
    ‖P.midpointValue j hj-unitMomentIntegrand T k (unitNode J j)‖≤
      P.totalNodeError T N k := by
  have hr := P.MIDPOINT_NODE_ERROR j hj
  have ht := gaussianUnitMomentValue_error T N k J hT j hj
  rw [show P.midpointValue j hj-unitMomentIntegrand T k (unitNode J j) =
    (P.midpointValue j hj-gaussianUnitMomentValue T N k J j)+
      (gaussianUnitMomentValue T N k J j-
        unitMomentIntegrand T k (unitNode J j)) by ring]
  exact (norm_add_le _ _).trans (add_le_add hr ht)

/-- V53's derivative-certified quadrature with rational node midpoints. -/
def toCertifiedMomentQuadrature (hT : 1≤T) (hJ : 0<J) :
    CertifiedMomentQuadrature T k where
  derivative := thetaMomentUnitDerivativeBound T k hT
  J := J
  J_pos := hJ
  η := P.totalNodeError T N k
  η_nonneg := P.totalNodeError_nonneg hT
  value := fun j => if hj : j<J then P.midpointValue j hj else 0
  node_error := by
    intro j hj
    simpa [hj] using P.TOTAL_NODE_ERROR hT j hj

theorem RATIONAL_GAUSSIAN_COEFFICIENT_ENCLOSURE
    (hT : 1≤T) (hJ : 0<J) :
    ‖(P.toCertifiedMomentQuadrature hT hJ).toMomentEntry.coefficient-
      thetaMoment T k‖≤
        thetaUnitMomentDerivativeBound T k/(J:ℝ)+
          gaussianUnitMomentError T N k+P.roundingRadius := by
  simpa [totalNodeError, add_assoc] using
    (P.toCertifiedMomentQuadrature hT hJ).COEFFICIENT_ENCLOSURE hT

end GaussianNodeIntervalTable

/-- A finite family of rational node intervals for every retained moment. -/
structure GaussianThetaNodeIntervalTables
    (T : ℝ) (N K J : ℕ) where
  moment : ∀ k : ℕ, k<K → GaussianNodeIntervalTable T N k J

namespace GaussianThetaNodeIntervalTables

variable {T : ℝ} {N K J : ℕ}
variable (P : GaussianThetaNodeIntervalTables T N K J)

def toCertifiedThetaMomentTable (hT : 1≤T) (hJ : 0<J) :
    CertifiedThetaMomentTable T K where
  entry := fun k hk => (P.moment k hk).toCertifiedMomentQuadrature hT hJ

def toThetaMomentTable (hT : 1≤T) (hJ : 0<J) :
    ThetaMomentTable T K :=
  P.toCertifiedThetaMomentTable hT hJ |>.toThetaMomentTable

theorem COEFFICIENT_ENCLOSURE
    (hT : 1≤T) (hJ : 0<J) (k : ℕ) (hk : k<K) :
    ‖(P.toThetaMomentTable hT hJ).coefficient k-thetaMoment T k‖≤
      thetaUnitMomentDerivativeBound T k/(J:ℝ)+
        gaussianUnitMomentError T N k+
          (P.moment k hk).roundingRadius := by
  have h := (P.moment k hk).RATIONAL_GAUSSIAN_COEFFICIENT_ENCLOSURE hT hJ
  simpa [toThetaMomentTable,ThetaMomentTable.coefficient_error,
    CertifiedThetaMomentTable.toThetaMomentTable, add_assoc] using h

end GaussianThetaNodeIntervalTables

/-- Build an edge packet from rational Gaussian moment enclosures and
    a separate certified Xi/derivative/quotient contour node table. -/
def rationalGaussianMomentEdgePacket
    {a b : ℂ} (R : ThetaEdgeRegion a b)
    (N J : ℕ) (hJ : 0<J)
    (P : GaussianThetaNodeIntervalTables R.T N R.K J)
    (nodes : R.EdgeNodePacket
      (thetaMomentPacketForEdge R (P.toThetaMomentTable R.hT hJ) R.hT)) :
    ThetaMomentEdgePacket a b where
  region := R
  moments := P.toThetaMomentTable R.hT hJ
  hT := R.hT
  nodes := nodes

end MasterPackage.WeilThetaGaussianRationalNodesV57

#print axioms MasterPackage.WeilThetaGaussianRationalNodesV57.GaussianNodeRationalInterval.MIDPOINT_ERROR
#print axioms MasterPackage.WeilThetaGaussianRationalNodesV57.GaussianNodeIntervalTable.TOTAL_NODE_ERROR
#print axioms MasterPackage.WeilThetaGaussianRationalNodesV57.GaussianNodeIntervalTable.RATIONAL_GAUSSIAN_COEFFICIENT_ENCLOSURE
#print axioms MasterPackage.WeilThetaGaussianRationalNodesV57.GaussianThetaNodeIntervalTables.COEFFICIENT_ENCLOSURE
