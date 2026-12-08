import MasterPackage.WeilHardySignChangesV45_uncompiled
import MasterPackage.WeilArchimedeanQuadratureV43_uncompiled

set_option autoImplicit false
noncomputable section

open MeasureTheory Set
open scoped BigOperators Topology Interval

namespace MasterPackage.WeilContourQuadratureV45

open WeilContourCountV44
open WeilHardySignChangesV45
open WeilArchimedeanQuadratureV43

/-!
SOURCE ONLY — UNCOMPILED.

Each side of the argument-principle rectangle is reparameterized onto
[-1,1]. Its imaginary logarithmic-derivative integrand is supplied with
a certified Lipschitz bound and interval-evaluated midpoint nodes.
V43's composite midpoint theorem supplies the segment error. Four
segment errors combine into a certified real argument-count error.

The exact reparameterization identity and the derivative lower/upper
bounds needed to produce the Lipschitz constants remain explicit
analytic obligations. This module does not manufacture zero-free
boundary margins or assert a contour count.
-/

/-- A single directed contour edge, parameterized on [-1,1]. -/
structure SegmentQuadrature (a b : ℂ) where
  integrand : ℝ → ℝ
  lipschitzBound : ℝ
  lipschitz_nonneg : 0 ≤ lipschitzBound
  continuous : Continuous integrand
  lipschitz : ∀ u ∈ Icc (-1 : ℝ) 1, ∀ v ∈ Icc (-1 : ℝ) 1,
    |integrand u-integrand v| ≤ lipschitzBound*|u-v|
  cells : ℕ
  cells_pos : 0 < cells
  nodeValue : ℕ → ℝ
  nodeError : ℝ
  nodeError_nonneg : 0 ≤ nodeError
  node_enclosure : ∀ j ∈ Finset.range cells,
    |nodeValue j-integrand (gridMidpoint 1 cells j)| ≤ nodeError
  reparameterized_integral :
    (∫ u in (-1 : ℝ)..1, integrand u) =
      (CountRectangle.segmentLogDerivIntegral a b).im

namespace SegmentQuadrature

variable {a b : ℂ} (S : SegmentQuadrature a b)

def midpointApproximation : ℝ :=
  midpointSum 1 S.cells S.nodeValue

def certifiedRadius : ℝ :=
  S.lipschitzBound/(S.cells : ℝ)+2*S.nodeError

theorem MIDPOINT_APPROXIMATION_ERROR :
    |S.midpointApproximation-
      (CountRectangle.segmentLogDerivIntegral a b).im| ≤ S.certifiedRadius := by
  have h := COMPOSITE_MIDPOINT_ERROR S.integrand S.continuous
    1 S.lipschitzBound S.nodeError (by norm_num) S.lipschitz_nonneg
    S.cells S.cells_pos S.nodeValue S.lipschitz S.node_enclosure
  have hJ : (S.cells : ℝ) ≠ 0 := by exact_mod_cast S.cells_pos.ne'
  have he : S.lipschitzBound*(1:ℝ)^2/(S.cells:ℝ)+2*1*S.nodeError =
      S.certifiedRadius := by
    unfold certifiedRadius
    norm_num
  rw [← S.reparameterized_integral]
  unfold midpointApproximation
  rw [abs_sub_comm]
  exact h.trans_eq he

end SegmentQuadrature

/-- All four directed sides use the same rectangle orientation as V44. -/
structure RectangleQuadrature (R : CountRectangle) where
  bottom : SegmentQuadrature R.lowerLeft R.lowerRight
  right : SegmentQuadrature R.lowerRight R.upperRight
  top : SegmentQuadrature R.upperRight R.upperLeft
  left : SegmentQuadrature R.upperLeft R.lowerLeft
  /-- Exact counterclockwise normalization; this is the orientation bridge
      between the complex logarithmic-derivative contour and its imaginary
      scalar segment integrals. -/
  argument_count_identity :
    R.argumentCount =
      ((bottom.reparameterized_integral+right.reparameterized_integral+
        top.reparameterized_integral+left.reparameterized_integral)/
          (2*Real.pi))

namespace RectangleQuadrature

variable {R : CountRectangle} (Q : RectangleQuadrature R)

def approximateCount : ℝ :=
  (Q.bottom.midpointApproximation+Q.right.midpointApproximation+
    Q.top.midpointApproximation+Q.left.midpointApproximation)/
      (2*Real.pi)

def countRadius : ℝ :=
  (Q.bottom.certifiedRadius+Q.right.certifiedRadius+
    Q.top.certifiedRadius+Q.left.certifiedRadius)/(2*Real.pi)

theorem countRadius_nonneg : 0 ≤ Q.countRadius := by
  unfold countRadius SegmentQuadrature.certifiedRadius
  positivity

/-- Exact normalization is carried by the checked rectangle packet. -/
theorem CONTOUR_ARGUMENT_COUNT_IDENTITY :
    R.argumentCount =
      ((Q.bottom.reparameterized_integral+Q.right.reparameterized_integral+
        Q.top.reparameterized_integral+Q.left.reparameterized_integral)/
          (2*Real.pi)) :=
  Q.argument_count_identity

theorem RECTANGLE_ARGUMENT_COUNT_ERROR :
    |Q.approximateCount-R.argumentCount| ≤ Q.countRadius := by
  have hb := Q.bottom.MIDPOINT_APPROXIMATION_ERROR
  have hr := Q.right.MIDPOINT_APPROXIMATION_ERROR
  have ht := Q.top.MIDPOINT_APPROXIMATION_ERROR
  have hl := Q.left.MIDPOINT_APPROXIMATION_ERROR
  rw [Q.CONTOUR_ARGUMENT_COUNT_IDENTITY]
  unfold approximateCount countRadius
  rw [show
    (Q.bottom.midpointApproximation+Q.right.midpointApproximation+
      Q.top.midpointApproximation+Q.left.midpointApproximation)/
      (2*Real.pi)-
    (Q.bottom.reparameterized_integral+Q.right.reparameterized_integral+
      Q.top.reparameterized_integral+Q.left.reparameterized_integral)/
      (2*Real.pi) =
    ((Q.bottom.midpointApproximation-Q.bottom.reparameterized_integral)+
      (Q.right.midpointApproximation-Q.right.reparameterized_integral)+
      (Q.top.midpointApproximation-Q.top.reparameterized_integral)+
      (Q.left.midpointApproximation-Q.left.reparameterized_integral))/
      (2*Real.pi) by ring]
  rw [abs_div,abs_of_pos (by positivity : 0 < 2*Real.pi)]
  have hs : |(Q.bottom.midpointApproximation-Q.bottom.reparameterized_integral)+
      (Q.right.midpointApproximation-Q.right.reparameterized_integral)+
      (Q.top.midpointApproximation-Q.top.reparameterized_integral)+
      (Q.left.midpointApproximation-Q.left.reparameterized_integral)| ≤
      Q.bottom.certifiedRadius+Q.right.certifiedRadius+
      Q.top.certifiedRadius+Q.left.certifiedRadius := by
    calc
      _ ≤ |(Q.bottom.midpointApproximation-Q.bottom.reparameterized_integral)+
          (Q.right.midpointApproximation-Q.right.reparameterized_integral)+
          (Q.top.midpointApproximation-Q.top.reparameterized_integral)|+
        |Q.left.midpointApproximation-Q.left.reparameterized_integral| :=
        abs_add _ _
      _ ≤ (|(Q.bottom.midpointApproximation-Q.bottom.reparameterized_integral)+
          (Q.right.midpointApproximation-Q.right.reparameterized_integral)|+
          |Q.top.midpointApproximation-Q.top.reparameterized_integral|)+
        |Q.left.midpointApproximation-Q.left.reparameterized_integral| :=
        add_le_add_right (abs_add _ _) _
      _ ≤ ((|Q.bottom.midpointApproximation-Q.bottom.reparameterized_integral|+
          |Q.right.midpointApproximation-Q.right.reparameterized_integral|)+
          |Q.top.midpointApproximation-Q.top.reparameterized_integral|)+
        |Q.left.midpointApproximation-Q.left.reparameterized_integral| :=
        add_le_add_right (add_le_add_right (abs_add _ _) _) _
      _ ≤ _ := by linarith [hb,hr,ht,hl]
  exact div_le_div_of_nonneg_right hs (by positivity)

theorem TO_RECTANGULAR_COUNT_CERTIFICATE
    (H : ℕ) (hCoverage : R.CoversWindow H) (hAP : R.ArgumentPrinciple)
    (Q : RectangleQuadrature R) :
    RectangularCountCertificate H where
  rectangle := R
  coverage := hCoverage
  argument_principle := hAP
  numericalCount := Q.approximateCount
  countRadius := Q.countRadius
  count_error := Q.RECTANGLE_ARGUMENT_COUNT_ERROR

end RectangleQuadrature

end MasterPackage.WeilContourQuadratureV45

#print axioms MasterPackage.WeilContourQuadratureV45.SegmentQuadrature.MIDPOINT_APPROXIMATION_ERROR
#print axioms MasterPackage.WeilContourQuadratureV45.RectangleQuadrature.RECTANGLE_ARGUMENT_COUNT_ERROR
#print axioms MasterPackage.WeilContourQuadratureV45.RectangleQuadrature.TO_RECTANGULAR_COUNT_CERTIFICATE
