import MasterPackage.WeilThetaExactPolynomialNodesV66_uncompiled
import Mathlib.Tactic

set_option autoImplicit false
noncomputable section

namespace MasterPackage.WeilThetaRationalPolynomialSampleGapV67

open MasterPackage.WeilThetaExactPolynomialNodesV66
open MasterPackage.WeilThetaContourBridgeV51
open MasterPackage.WeilXiThetaPolynomialV50
open MasterPackage.WeilThetaMomentQuadratureV52
open MasterPackage.WeilThetaGaussianCanonicalScalesV63

/-!
SOURCE ONLY — UNCOMPILED.

V66 reduced the edge-node obligation to the finite positive sample gap.
For rational contour endpoints and rational moment coefficients, every
finite theta-polynomial sample has rational real and imaginary parts.

V67 makes that exact readback an explicit finite certificate. It stores:
  - rational real and imaginary parts with exact equality to the sample;
  - a positive rational lower bound m_j;
  - the exact rational inequality m_j^2 <= re_j^2 + im_j^2.

The latter implies m_j <= |polynomial(sample_j)|. A separate rational
budget inequality checks that the desired edge margin plus the global
theta-to-Xi error and the disk-variation allowance fits below m_j.

The result is a V66 node packet with eta0=eta1=etaRound=0, derived from
a finite table of rational sample certificates. There is no floating
point, complex norm oracle, or unverified numerical comparison in the
remaining sample-gap interface.
-/

/-- Exact rational readback and positive lower-modulus certificate for
    one finite polynomial sample. -/
structure RationalPolynomialSampleCertificate (z : ℂ) where
  realPart : ℚ
  imagPart : ℚ
  realPart_exact : z.re=(realPart:ℝ)
  imagPart_exact : z.im=(imagPart:ℝ)
  lowerBound : ℚ
  lowerBound_pos : 0<lowerBound
  lowerBound_sq_le :
    lowerBound^2≤realPart^2+imagPart^2

namespace RationalPolynomialSampleCertificate

variable {z : ℂ} (P : RationalPolynomialSampleCertificate z)

/-- The rational squared-modulus inequality implies a lower bound for
    the exact complex modulus. -/
theorem lowerBound_le_norm : (P.lowerBound:ℝ)≤‖z‖ := by
  have hμ : 0<(P.lowerBound:ℝ) := by exact_mod_cast P.lowerBound_pos
  have hsqR :
      (P.lowerBound:ℝ)^2≤(P.realPart:ℝ)^2+(P.imagPart:ℝ)^2 := by
    exact_mod_cast P.lowerBound_sq_le
  have hnormSq : ‖z‖^2=(P.realPart:ℝ)^2+(P.imagPart:ℝ)^2 := by
    rw [← Complex.normSq_eq_norm_sq,Complex.normSq_apply]
    rw [P.realPart_exact,P.imagPart_exact]
  have hsq : (P.lowerBound:ℝ)^2≤‖z‖^2 := by
    rw [hnormSq]
    exact hsqR
  by_contra h
  have hlt : ‖z‖<(P.lowerBound:ℝ) := lt_of_not_ge h
  have hnorm : 0≤‖z‖ := norm_nonneg z
  have hdiff : 0<(P.lowerBound:ℝ)-‖z‖ := sub_pos.mpr hlt
  have hsum : 0<(P.lowerBound:ℝ)+‖z‖ :=
    add_pos hμ (lt_of_le_of_lt hnorm hlt)
  have hprod := mul_pos hdiff hsum
  nlinarith

end RationalPolynomialSampleCertificate

/-- Finite rational sample certificates for every endpoint-inclusive
    mesh node. The extra endpoint j=J is required by V51's sample gap. -/
structure RationalPolynomialSampleTable
    {a b : ℂ} (R : ThetaEdgeRegion a b)
    (m : R.MomentPacket) (J : ℕ) where
  sample : ∀ j : ℕ, j≤J →
    RationalPolynomialSampleCertificate
      (xiPolynomial R.K m.coefficient
        (CountRectangle.segment a b (unitNode J j)))

namespace RationalPolynomialSampleTable

variable {a b : ℂ} {R : ThetaEdgeRegion a b}
variable {m : R.MomentPacket} {J : ℕ}
variable (P : RationalPolynomialSampleTable R m J)

/-- Every exact polynomial mesh sample has the certified rational
    positive lower modulus. -/
theorem sample_lower_bound (j : ℕ) (hj : j≤J) :
    ((P.sample j hj).lowerBound:ℝ)≤
      ‖xiPolynomial R.K m.coefficient
        (CountRectangle.segment a b (unitNode J j))‖ :=
  (P.sample j hj).lowerBound_le_norm

/-- A common edge margin is valid when every node's rational lower
    bound dominates the global analytic and disk-variation budget. -/
theorem sample_gap_of_rational_budget
    (μ : ℝ) (hμ : 0<μ)
    (hbudget : ∀ j, ∀ hj : j≤J,
      μ+xiApproxRadius R.B R.R R.T R.K m.error+
        (‖b-a‖*((1/2+R.R^2*thetaMassConstant R.B)/R.diskRadius))/(J:ℝ)
        ≤ ((P.sample j hj).lowerBound:ℚ)) :
    ∀ j, j≤J,
      μ+xiApproxRadius R.B R.R R.T R.K m.error+
        (‖b-a‖*((1/2+R.R^2*thetaMassConstant R.B)/R.diskRadius))/(J:ℝ)
        ≤ ‖xiPolynomial R.K m.coefficient
          (CountRectangle.segment a b (unitNode J j))‖ := by
  intro j hj
  exact (hbudget j hj).trans (P.sample_lower_bound j hj)

/-- Rational sample table plus its rational budget generates the V66
    exact polynomial node packet. -/
def toExactPolynomialNodePacket
    (hJ : 0<J) (μ : ℝ) (hμ : 0<μ)
    (hbudget : ∀ j, ∀ hj : j≤J,
      μ+xiApproxRadius R.B R.R R.T R.K m.error+
        (‖b-a‖*((1/2+R.R^2*thetaMassConstant R.B)/R.diskRadius))/(J:ℝ)
        ≤ ((P.sample j hj).lowerBound:ℚ)) :
    R.EdgeNodePacket m :=
  exactPolynomialNodePacket R m J hJ μ hμ
    (P.sample_gap_of_rational_budget μ hμ hbudget)

end RationalPolynomialSampleTable

/-- The rational sample table can be kept alongside the generated
    all-rational moment packet. This is the final finite numerical
    artifact needed to instantiate a contour edge, apart from the
    independently chosen region geometry and margin budget. -/
structure RationalThetaEdgeCertificate
    {a b : ℂ} (R : ThetaEdgeRegion a b)
    (m : R.MomentPacket) (J : ℕ) where
  nodes : RationalPolynomialSampleTable R m J
  μ : ℚ
  μ_pos : 0<μ
  budget : ∀ j, ∀ hj : j≤J,
    (μ:ℝ)+xiApproxRadius R.B R.R R.T R.K m.error+
      (‖b-a‖*((1/2+R.R^2*thetaMassConstant R.B)/R.diskRadius))/(J:ℝ)
      ≤ ((nodes.sample j hj).lowerBound:ℚ)

namespace RationalThetaEdgeCertificate

variable {a b : ℂ} {R : ThetaEdgeRegion a b}
variable {m : R.MomentPacket} {J : ℕ}
variable (P : RationalThetaEdgeCertificate R m J)

def toExactPolynomialNodePacket (hJ : 0<J) :
    R.EdgeNodePacket m :=
  P.nodes.toExactPolynomialNodePacket hJ (P.μ:ℝ)
    (by exact_mod_cast P.μ_pos) P.budget

theorem ZERO_EVALUATION_RADII (hJ : 0<J) :
    (P.toExactPolynomialNodePacket hJ).η0=0 ∧
      (P.toExactPolynomialNodePacket hJ).η1=0 ∧
      (P.toExactPolynomialNodePacket hJ).ηRound=0 := by
  simp [toExactPolynomialNodePacket,
    RationalPolynomialSampleTable.toExactPolynomialNodePacket,
    exactPolynomialNodePacket]

end RationalThetaEdgeCertificate

/-- Exact rational endpoint data for an oriented contour side. -/
structure RationalContourEndpoint (z : ℂ) where
  realPart : ℚ
  imagPart : ℚ
  real_exact : z.re=(realPart:ℝ)
  imag_exact : z.im=(imagPart:ℝ)

/-- The rational contour node itself is obtained by the exact affine
    interpolation formula. -/
theorem rational_contour_node
    {a b : ℂ}
    (A : RationalContourEndpoint a)
    (B : RationalContourEndpoint b)
    (J j : ℕ) (hJ : 0<J) (hj : j≤J) :
    ∃ x y : ℚ,
      (CountRectangle.segment a b (unitNode J j)).re=(x:ℝ) ∧
      (CountRectangle.segment a b (unitNode J j)).im=(y:ℝ) := by
  let u : ℚ := (j:ℚ)/(J:ℚ)
  let x : ℚ := A.realPart+u*(B.realPart-A.realPart)
  let y : ℚ := A.imagPart+u*(B.imagPart-A.imagPart)
  refine ⟨x,y,?_,?_⟩
  · have hu : (unitNode J j)=(u:ℝ) := by
      unfold unitNode u
      push_cast
      ring
    simp [CountRectangle.segment,Complex.add_re,Complex.mul_re,
      Complex.sub_re,Complex.ofReal_re,hu,A.real_exact,B.real_exact,x]
    ring
  · have hu : (unitNode J j)=(u:ℝ) := by
      unfold unitNode u
      push_cast
      ring
    simp [CountRectangle.segment,Complex.add_im,Complex.mul_re,
      Complex.sub_im,Complex.ofReal_re,Complex.ofReal_im,hu,
      A.imag_exact,B.imag_exact,y]
    ring

/-- Fully generated Gaussian edge packet once a finite rational
    sample-gap table is supplied for the exact generated moment packet. -/
def generatedRationalSampleGapEdgePacket
    {a b : ℂ} (R : ThetaEdgeRegion a b)
    (T : ℚ) (N J p Nlog : ℕ)
    (hT : 1≤T) (hJ : 0<J) (hTR : (T:ℝ)=R.T)
    (S : RationalThetaEdgeCertificate R
      (thetaMomentPacketForEdge R
        (autoGaussianThetaMomentTableOnRegion R T N R.K J p Nlog
          hT hJ hTR) R.hT) J) :
    ThetaMomentEdgePacket a b := by
  let nodes := S.toExactPolynomialNodePacket hJ
  exact autoGaussianThetaMomentEdgePacket R T N J p Nlog hT hJ hTR nodes

end MasterPackage.WeilThetaRationalPolynomialSampleGapV67

#print axioms MasterPackage.WeilThetaRationalPolynomialSampleGapV67.RationalPolynomialSampleCertificate.lowerBound_le_norm
#print axioms MasterPackage.WeilThetaRationalPolynomialSampleGapV67.RationalPolynomialSampleTable.sample_gap_of_rational_budget
#print axioms MasterPackage.WeilThetaRationalPolynomialSampleGapV67.RationalThetaEdgeCertificate.ZERO_EVALUATION_RADII
#print axioms MasterPackage.WeilThetaRationalPolynomialSampleGapV67.rational_contour_node
