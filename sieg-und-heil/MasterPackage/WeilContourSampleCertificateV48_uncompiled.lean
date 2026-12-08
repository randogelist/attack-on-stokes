import MasterPackage.WeilContourMeshV48_uncompiled

set_option autoImplicit false
noncomputable section

open Filter MeasureTheory Set
open scoped BigOperators Topology Interval

namespace MasterPackage.WeilContourSampleCertificateV48

open LanglandsAssembly.AHVRPNTSharpCutoff
open WeilContourCountV44
open WeilCellContourReceiptV47
open WeilClusterCountReceiptV46
open WeilContourMeshV48

/-! UNCOMPILED. Finite sample enclosure receiver for the literal
principal Xi contour. The boundary gap and the quadrature radius are
derived, not assumed as numerical output bounds. Actual sample
enclosures and derivative variation bounds remain inputs. -/

def edgeXi (a b : ℂ) (u : ℝ) : ℂ :=
  principalXi (CountRectangle.segment a b u)

def edgeDerivative (a b : ℂ) (u : ℝ) : ℂ :=
  deriv principalXi (CountRectangle.segment a b u)

def edgeIntegrand (a b : ℂ) (u : ℝ) : ℂ :=
  (edgeDerivative a b u/edgeXi a b u)*(b-a)

structure EdgeSamples (a b : ℂ) where
  J : ℕ
  J_pos : 0 < J
  μ : ℝ
  μ_pos : 0 < μ
  L0 : ℝ
  L0_nonneg : 0 ≤ L0
  L1 : ℝ
  L1_nonneg : 0 ≤ L1
  B1 : ℝ
  B1_nonneg : 0 ≤ B1
  e0 : ℝ
  e0_nonneg : 0 ≤ e0
  e1 : ℝ
  e1_nonneg : 0 ≤ e1
  eRound : ℝ
  eRound_nonneg : 0 ≤ eRound
  xiValue : ℕ → ℂ
  derivativeValue : ℕ → ℂ
  integrandValue : ℕ → ℂ
  xi_lip : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ v ∈ Set.Icc (0 : ℝ) 1,
    ‖edgeXi a b u-edgeXi a b v‖ ≤ L0*|u-v|
  deriv_lip : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ v ∈ Set.Icc (0 : ℝ) 1,
    ‖edgeDerivative a b u-edgeDerivative a b v‖ ≤ L1*|u-v|
  deriv_bound : ∀ u ∈ Set.Icc (0 : ℝ) 1, ‖edgeDerivative a b u‖ ≤ B1
  xi_error : ∀ j : ℕ, j ≤ J → ‖xiValue j-edgeXi a b (unitNode J j)‖ ≤ e0
  derivative_error : ∀ j : ℕ, j < J →
    ‖derivativeValue j-edgeDerivative a b (unitNode J j)‖ ≤ e1
  sample_gap : ∀ j : ℕ, j ≤ J → μ+e0+L0/(J : ℝ) ≤ ‖xiValue j‖
  integrand_round : ∀ j : ℕ, j < J →
    ‖integrandValue j-(derivativeValue j/xiValue j)*(b-a)‖ ≤ eRound

namespace EdgeSamples
variable {a b : ℂ} (P : EdgeSamples a b)

/-- A node margin certifies nonvanishing on the entire edge. -/
theorem BOUNDARY_GAP_FROM_SAMPLES (u : ℝ) (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    P.μ ≤ ‖edgeXi a b u‖ := by
  obtain ⟨j,hj,hd⟩ := UNIT_MESH_COVERS P.J P.J_pos u hu
  let v := unitNode P.J j
  have hv := unitNode_mem P.J j P.J_pos hj
  have hL : ‖edgeXi a b v-edgeXi a b u‖ ≤ P.L0/(P.J : ℝ) := by
    have h := P.xi_lip v hv u hu
    rw [abs_sub_comm v u] at h
    exact h.trans (by
      have hh := mul_le_mul_of_nonneg_left hd P.L0_nonneg
      simpa only [mul_one_div] using hh)
  have h1 : ‖P.xiValue j‖ ≤ P.e0+‖edgeXi a b v‖ := by
    rw [show P.xiValue j = (P.xiValue j-edgeXi a b v)+edgeXi a b v by ring]
    exact (norm_add_le _ _).trans (add_le_add_right (P.xi_error j hj) _)
  have h2 : ‖edgeXi a b v‖ ≤ P.L0/(P.J : ℝ)+‖edgeXi a b u‖ := by
    rw [show edgeXi a b v = (edgeXi a b v-edgeXi a b u)+edgeXi a b u by ring]
    exact (norm_add_le _ _).trans (add_le_add_right hL _)
  linarith only [P.sample_gap j hj,h1,h2]

theorem EDGE_NONZERO_FROM_SAMPLES (u : ℝ) (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    edgeXi a b u ≠ 0 :=
  norm_pos_iff.mp (P.μ_pos.trans_le (P.BOUNDARY_GAP_FROM_SAMPLES u hu))

def lipRadius : ℝ :=
  ‖b-a‖*(P.L1/P.μ+P.B1*P.L0/P.μ^2)

def nodeRadius : ℝ :=
  P.eRound+‖b-a‖*(P.e1/P.μ+P.B1*P.e0/P.μ^2)

theorem lipRadius_nonneg : 0 ≤ P.lipRadius := by
  unfold lipRadius
  have hμ := P.μ_pos
  have h0 := P.L0_nonneg
  have h1 := P.L1_nonneg
  have hB := P.B1_nonneg
  positivity

theorem EDGE_INTEGRAND_LIPSCHITZ
    (u : ℝ) (hu : u ∈ Set.Icc (0 : ℝ) 1)
    (v : ℝ) (hv : v ∈ Set.Icc (0 : ℝ) 1) :
    ‖edgeIntegrand a b u-edgeIntegrand a b v‖ ≤ P.lipRadius*|u-v| := by
  have h := COMPLEX_QUOTIENT_DIFFERENCE
    (edgeDerivative a b u) (edgeXi a b u)
    (edgeDerivative a b v) (edgeXi a b v)
    P.μ (P.L1*|u-v|) P.B1 (P.L0*|u-v|) P.μ_pos
    (P.BOUNDARY_GAP_FROM_SAMPLES u hu) (P.BOUNDARY_GAP_FROM_SAMPLES v hv)
    (P.deriv_lip u hu v hv) (P.deriv_bound v hv) (P.xi_lip u hu v hv)
  unfold edgeIntegrand lipRadius
  rw [← sub_mul,norm_mul]
  calc
    _ ≤ ((P.L1*|u-v|)/P.μ+P.B1*(P.L0*|u-v|)/P.μ^2)*‖b-a‖ :=
      mul_le_mul_of_nonneg_right h (norm_nonneg _)
    _ = _ := by ring

theorem EDGE_NODE_ERROR (j : ℕ) (hj : j < P.J) :
    ‖P.integrandValue j-edgeIntegrand a b (unitNode P.J j)‖ ≤ P.nodeRadius := by
  let u := unitNode P.J j
  have hu := unitNode_mem P.J j P.J_pos hj.le
  have hq : P.μ ≤ ‖P.xiValue j‖ := by
    have hL : 0 ≤ P.L0/(P.J : ℝ) := div_nonneg P.L0_nonneg (by positivity)
    linarith only [P.sample_gap j hj.le,P.e0_nonneg,hL]
  have h := COMPLEX_QUOTIENT_DIFFERENCE
    (P.derivativeValue j) (P.xiValue j)
    (edgeDerivative a b u) (edgeXi a b u)
    P.μ P.e1 P.B1 P.e0 P.μ_pos hq
    (P.BOUNDARY_GAP_FROM_SAMPLES u hu) (P.derivative_error j hj)
    (P.deriv_bound u hu) (P.xi_error j hj.le)
  unfold nodeRadius
  rw [show P.integrandValue j-edgeIntegrand a b u =
    (P.integrandValue j-(P.derivativeValue j/P.xiValue j)*(b-a))+
    ((P.derivativeValue j/P.xiValue j)*(b-a)-edgeIntegrand a b u) by ring]
  apply (norm_add_le _ _).trans
  apply add_le_add (P.integrand_round j hj)
  unfold edgeIntegrand
  rw [← sub_mul,norm_mul,mul_comm _ ‖b-a‖]
  exact mul_le_mul_of_nonneg_left h (norm_nonneg _)

def approximation : ℂ := unitQuadrature P.J P.integrandValue

def radius : ℝ := P.lipRadius/(P.J : ℝ)+P.nodeRadius

theorem EDGE_INTEGRAL_ERROR :
    ‖P.approximation-CountRectangle.segmentLogDerivIntegral a b‖ ≤ P.radius := by
  rw [norm_sub_rev]
  exact COMPLEX_UNIT_QUADRATURE_ERROR (edgeIntegrand a b)
    P.J P.J_pos P.lipRadius P.nodeRadius P.lipRadius_nonneg P.integrandValue
    (fun u hu v hv => P.EDGE_INTEGRAND_LIPSCHITZ u hu v hv) P.EDGE_NODE_ERROR

end EdgeSamples

structure RectangleSamples (R : CountRectangle) where
  bottom : EdgeSamples R.lowerLeft R.lowerRight
  right : EdgeSamples R.lowerRight R.upperRight
  top : EdgeSamples R.upperRight R.upperLeft
  left : EdgeSamples R.upperLeft R.lowerLeft

namespace RectangleSamples
variable {R : CountRectangle} (Q : RectangleSamples R)

theorem BOUNDARY_NONZERO : R.BoundaryNonzero := by
  intro u hu
  exact ⟨Q.bottom.EDGE_NONZERO_FROM_SAMPLES u hu,
    Q.right.EDGE_NONZERO_FROM_SAMPLES u hu,
    Q.top.EDGE_NONZERO_FROM_SAMPLES u hu,
    Q.left.EDGE_NONZERO_FROM_SAMPLES u hu⟩

def approximation : ℂ :=
  Q.bottom.approximation+Q.right.approximation+Q.top.approximation+Q.left.approximation

def radius : ℝ :=
  Q.bottom.radius+Q.right.radius+Q.top.radius+Q.left.radius

theorem RECTANGLE_INTEGRAL_ERROR :
    ‖Q.approximation-R.contourIntegral‖ ≤ Q.radius := by
  unfold approximation CountRectangle.contourIntegral radius
  rw [show
    Q.bottom.approximation+Q.right.approximation+Q.top.approximation+Q.left.approximation-
      (CountRectangle.segmentLogDerivIntegral R.lowerLeft R.lowerRight+
       CountRectangle.segmentLogDerivIntegral R.lowerRight R.upperRight+
       CountRectangle.segmentLogDerivIntegral R.upperRight R.upperLeft+
       CountRectangle.segmentLogDerivIntegral R.upperLeft R.lowerLeft) =
    ((Q.bottom.approximation-CountRectangle.segmentLogDerivIntegral R.lowerLeft R.lowerRight)+
     (Q.right.approximation-CountRectangle.segmentLogDerivIntegral R.lowerRight R.upperRight))+
    ((Q.top.approximation-CountRectangle.segmentLogDerivIntegral R.upperRight R.upperLeft)+
     (Q.left.approximation-CountRectangle.segmentLogDerivIntegral R.upperLeft R.lowerLeft))
      by ring]
  have h1 : ‖(Q.bottom.approximation-CountRectangle.segmentLogDerivIntegral R.lowerLeft R.lowerRight)+
      (Q.right.approximation-CountRectangle.segmentLogDerivIntegral R.lowerRight R.upperRight)‖ ≤
      Q.bottom.radius+Q.right.radius :=
    (norm_add_le _ _).trans (add_le_add Q.bottom.EDGE_INTEGRAL_ERROR Q.right.EDGE_INTEGRAL_ERROR)
  have h2 : ‖(Q.top.approximation-CountRectangle.segmentLogDerivIntegral R.upperRight R.upperLeft)+
      (Q.left.approximation-CountRectangle.segmentLogDerivIntegral R.upperLeft R.lowerLeft)‖ ≤
      Q.top.radius+Q.left.radius :=
    (norm_add_le _ _).trans (add_le_add Q.top.EDGE_INTEGRAL_ERROR Q.left.EDGE_INTEGRAL_ERROR)
  exact (norm_add_le _ _).trans ((add_le_add h1 h2).trans_eq (by ring))

def countApproximation : ℝ :=
  (Q.approximation/((2 : ℂ)*(Real.pi : ℂ)*Complex.I)).re

def countRadius : ℝ := Q.radius/(2*Real.pi)

theorem RECTANGLE_COUNT_ERROR :
    |Q.countApproximation-R.argumentCount| ≤ Q.countRadius := by
  let d : ℂ := (2 : ℂ)*(Real.pi : ℂ)*Complex.I
  have hd : ‖d‖ = 2*Real.pi := by
    dsimp [d]
    simp only [norm_mul,Complex.norm_I,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos Real.pi_pos,mul_one]
    norm_num
  change |(Q.approximation/d).re-(R.contourIntegral/d).re| ≤ _
  rw [← Complex.sub_re,← sub_div]
  calc
    _ ≤ ‖(Q.approximation-R.contourIntegral)/d‖ := Complex.abs_re_le_norm _
    _ = ‖Q.approximation-R.contourIntegral‖/(2*Real.pi) := by rw [norm_div,hd]
    _ ≤ _ := div_le_div_of_nonneg_right Q.RECTANGLE_INTEGRAL_ERROR
      (by positivity)

theorem ROUNDED_COUNT_ERROR (v η : ℝ) (hv : |v-Q.countApproximation| ≤ η) :
    |v-R.argumentCount| ≤ η+Q.countRadius := by
  rw [show v-R.argumentCount = (v-Q.countApproximation)+
    (Q.countApproximation-R.argumentCount) by ring]
  exact (abs_add_le _ _).trans (add_le_add hv Q.RECTANGLE_COUNT_ERROR)

/-- The classical count identity is still an explicit premise, now
conditioned on the boundary nonvanishing that the samples establish. -/
def toArgumentPrinciple (hh : R.left < R.right) (hv : R.bottom < R.top)
    (hCount : R.BoundaryNonzero → HasSum R.regionOrderWeight R.argumentCount) :
    R.ArgumentPrinciple :=
  ⟨hh,hv,Q.BOUNDARY_NONZERO,hCount Q.BOUNDARY_NONZERO⟩

def toCellCertificate (H : ℕ) (L : ClusterLayout) (i : ℕ)
    (G : CellGeometry H L i R) (hv : R.bottom < R.top)
    (hCount : R.BoundaryNonzero → HasSum R.regionOrderWeight R.argumentCount)
    (v η : ℝ) (he : |v-Q.countApproximation| ≤ η)
    (hSmall : η+Q.countRadius < 1/2) : CellContourCertificate H L i where
  rectangle := R
  geometry := G
  argument_principle := Q.toArgumentPrinciple (G.left_half.trans G.half_right) hv hCount
  numericalCount := v
  countRadius := η+Q.countRadius
  count_error := Q.ROUNDED_COUNT_ERROR v η he
  radius_lt_half := hSmall

def toEnclosingCertificate (H : ℕ) (G : R.CoversWindow H)
    (hh : R.left < R.right) (hv : R.bottom < R.top)
    (hCount : R.BoundaryNonzero → HasSum R.regionOrderWeight R.argumentCount)
    (v η : ℝ) (he : |v-Q.countApproximation| ≤ η) : RectangularCountCertificate H where
  rectangle := R
  coverage := G
  argument_principle := Q.toArgumentPrinciple hh hv hCount
  numericalCount := v
  countRadius := η+Q.countRadius
  count_error := Q.ROUNDED_COUNT_ERROR v η he

end RectangleSamples
end MasterPackage.WeilContourSampleCertificateV48
