import MasterPackage.WeilThetaGaussianRationalCoefficientBudgetV65_uncompiled
import MasterPackage.WeilThetaContourBridgeV51_uncompiled

set_option autoImplicit false
noncomputable section

namespace MasterPackage.WeilThetaExactPolynomialNodesV66

open MasterPackage.WeilThetaContourBridgeV51
open MasterPackage.WeilThetaMomentDensityV55
open MasterPackage.WeilThetaMomentQuadratureV52
open MasterPackage.WeilThetaGaussianCanonicalScalesV63
open MasterPackage.WeilThetaGaussianRationalCoefficientBudgetV65
open MasterPackage.WeilXiThetaPolynomialV50

/-!
SOURCE ONLY — UNCOMPILED.

The V51 EdgeNodePacket asks for three finite node functions:
  xiValue, derivativeValue, integrandValue.

These are values of the finite theta polynomial approximant, not direct
oracle evaluations of the completed Xi. Once the finite moment
coefficient table is fixed, the polynomial, its derivative and the
quotient sample are exact Lean expressions. We therefore define each
sample by the exact target expression itself and set
  eta0 = eta1 = etaRound = 0.

The only finite numerical obligation left at the edge node level is
the positive sample-gap inequality. This is the lower bound that keeps
the polynomial sample away from zero after accounting for the global
theta-to-Xi approximation and the V49 edge variation allowance.

For rational contour endpoints and the generated rational moment
table, each polynomial evaluation is an exact rational-complex
calculation; the sample-gap premise can be discharged by exact
rational arithmetic after squaring the modulus inequality.
-/

/-- Exact finite-polynomial node packet from a finite positive margin
    certificate. All three evaluation/rounding radii are zero. -/
def exactPolynomialNodePacket
    {a b : ℂ} (R : ThetaEdgeRegion a b)
    (m : R.MomentPacket)
    (J : ℕ) (hJ : 0<J)
    (μ : ℝ) (hμ : 0<μ)
    (hgap : ∀ j, j≤J,
      μ+xiApproxRadius R.B R.R R.T R.K m.error+
        (‖b-a‖*((1/2+R.R^2*thetaMassConstant R.B)/R.diskRadius))/(J:ℝ)
        ≤ ‖xiPolynomial R.K m.coefficient
          (CountRectangle.segment a b (unitNode J j))‖) :
    R.EdgeNodePacket m := by
  let polynomial : ℂ→ℂ := xiPolynomial R.K m.coefficient
  let nodePoint : ℕ→ℂ :=
    fun j => CountRectangle.segment a b (unitNode J j)
  let xiValue : ℕ→ℂ := fun j => polynomial (nodePoint j)
  let derivativeValue : ℕ→ℂ := fun j => deriv polynomial (nodePoint j)
  refine {
    J := J
    J_pos := hJ
    μ := μ
    μ_pos := hμ
    η0 := 0
    η0_nonneg := le_rfl
    η1 := 0
    η1_nonneg := le_rfl
    ηRound := 0
    ηRound_nonneg := le_rfl
    xiValue := xiValue
    derivativeValue := derivativeValue
    integrandValue := fun j => (derivativeValue j/xiValue j)*(b-a)
    xi_eval := ?_
    deriv_eval := ?_
    sample_gap := ?_
    integrand_round := ?_
  }
  · intro j hj
    simp [xiValue,polynomial,nodePoint]
  · intro j hj
    simp [derivativeValue,polynomial,nodePoint]
  · intro j hj
    simpa [xiValue,polynomial,nodePoint] using hgap j hj
  · intro j hj
    simp [derivativeValue,xiValue,polynomial,nodePoint]

/-- Rational Gaussian moment table plus exact polynomial evaluations
    yields the V51 edge packet. No Xi or derivative evaluation oracle is
    needed; the sole remaining finite certificate is the sample gap. -/
def generatedExactThetaMomentEdgePacket
    {a b : ℂ} (R : ThetaEdgeRegion a b)
    (T : ℚ) (N J p Nlog : ℕ)
    (hT : 1≤T) (hJ : 0<J) (hTR : (T:ℝ)=R.T)
    (μ : ℝ) (hμ : 0<μ)
    (hgap : ∀ j, j≤J,
      μ+xiApproxRadius R.B R.R R.T R.K
          ((thetaMomentPacketForEdge R
            (autoGaussianThetaMomentTableOnRegion R T N R.K J p Nlog
              hT hJ hTR) R.hT).error)+
        (‖b-a‖*((1/2+R.R^2*thetaMassConstant R.B)/R.diskRadius))/(J:ℝ)
        ≤ ‖xiPolynomial R.K
          (thetaMomentPacketForEdge R
            (autoGaussianThetaMomentTableOnRegion R T N R.K J p Nlog
              hT hJ hTR) R.hT).coefficient
          (CountRectangle.segment a b (unitNode J j))‖) :
    ThetaMomentEdgePacket a b := by
  let M := autoGaussianThetaMomentTableOnRegion R T N R.K J p Nlog
    hT hJ hTR
  let m := thetaMomentPacketForEdge R M R.hT
  let nodes := exactPolynomialNodePacket R m J hJ μ hμ (by
    simpa [m,M] using hgap)
  exact autoGaussianThetaMomentEdgePacket R T N J p Nlog hT hJ hTR nodes

/-- The remaining sample gap is a finite set of exact inequalities;
    every other node certificate is generated definitionally. -/
theorem EXACT_POLYNOMIAL_NODES_HAVE_ZERO_EVALUATION_RADIUS
    {a b : ℂ} (R : ThetaEdgeRegion a b)
    (m : R.MomentPacket)
    (J : ℕ) (hJ : 0<J)
    (μ : ℝ) (hμ : 0<μ)
    (hgap : ∀ j, j≤J,
      μ+xiApproxRadius R.B R.R R.T R.K m.error+
        (‖b-a‖*((1/2+R.R^2*thetaMassConstant R.B)/R.diskRadius))/(J:ℝ)
        ≤ ‖xiPolynomial R.K m.coefficient
          (CountRectangle.segment a b (unitNode J j))‖) :
    let P := exactPolynomialNodePacket R m J hJ μ hμ hgap
    P.η0=0 ∧ P.η1=0 ∧ P.ηRound=0 := by
  simp [exactPolynomialNodePacket]

end MasterPackage.WeilThetaExactPolynomialNodesV66

#print axioms MasterPackage.WeilThetaExactPolynomialNodesV66.exactPolynomialNodePacket
#print axioms MasterPackage.WeilThetaExactPolynomialNodesV66.generatedExactThetaMomentEdgePacket
#print axioms MasterPackage.WeilThetaExactPolynomialNodesV66.EXACT_POLYNOMIAL_NODES_HAVE_ZERO_EVALUATION_RADIUS
