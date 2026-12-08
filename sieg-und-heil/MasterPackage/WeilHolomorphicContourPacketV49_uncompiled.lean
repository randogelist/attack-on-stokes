import MasterPackage.WeilCauchyDiskBoundsV49_uncompiled

set_option autoImplicit false
noncomputable section

open Metric Set
open scoped BigOperators Topology

namespace MasterPackage.WeilHolomorphicContourPacketV49

open WeilContourCountV44
open WeilContourMeshV48
open WeilContourSampleCertificateV48
open WeilCauchyDiskBoundsV49

/-! UNCOMPILED. Replace the three separate V48 variation premises and
the independent Xi/derivative sample error estimates by a single
holomorphic circle approximation. Exact-real approximant evaluation
is not assumed: both node errors and final quotient rounding are
independently bounded. The circle bound and uniform approximation
must still be supplied for the literal principal Xi. -/

structure EdgeHolomorphicPacket (a b : ℂ) where
  disk : EdgeDiskEnvelope a b
  J : ℕ
  J_pos : 0 < J
  μ : ℝ
  μ_pos : 0 < μ
  approximant : ℂ → ℂ
  entire : Differentiable ℂ approximant
  E : ℝ
  E_nonneg : 0 ≤ E
  approx_error : ∀ u ∈ Set.Icc (0 : ℝ) 1,
    ∀ w ∈ Metric.sphere (CountRectangle.segment a b u) disk.r,
      ‖approximant w-principalXi w‖ ≤ E
  η0 : ℝ
  η0_nonneg : 0 ≤ η0
  η1 : ℝ
  η1_nonneg : 0 ≤ η1
  ηRound : ℝ
  ηRound_nonneg : 0 ≤ ηRound
  xiValue : ℕ → ℂ
  derivativeValue : ℕ → ℂ
  integrandValue : ℕ → ℂ
  xi_eval : ∀ j : ℕ, j ≤ J →
    ‖xiValue j-approximant (CountRectangle.segment a b (unitNode J j))‖ ≤ η0
  deriv_eval : ∀ j : ℕ, j < J →
    ‖derivativeValue j-deriv approximant
      (CountRectangle.segment a b (unitNode J j))‖ ≤ η1
  sample_gap : ∀ j : ℕ, j ≤ J →
    μ+(η0+E)+disk.L0/(J : ℝ) ≤ ‖xiValue j‖
  integrand_round : ∀ j : ℕ, j < J →
    ‖integrandValue j-(derivativeValue j/xiValue j)*(b-a)‖ ≤ ηRound

namespace EdgeHolomorphicPacket
variable {a b : ℂ} (P : EdgeHolomorphicPacket a b)

def e0 : ℝ := P.η0+P.E
def e1 : ℝ := P.η1+P.E/P.disk.r

theorem e0_nonneg : 0 ≤ P.e0 := add_nonneg P.η0_nonneg P.E_nonneg

theorem e1_nonneg : 0 ≤ P.e1 :=
  add_nonneg P.η1_nonneg (div_nonneg P.E_nonneg P.disk.r_pos.le)

theorem XI_NODE_ERROR (j : ℕ) (hj : j ≤ P.J) :
    ‖P.xiValue j-edgeXi a b (unitNode P.J j)‖ ≤ P.e0 := by
  let z := CountRectangle.segment a b (unitNode P.J j)
  have h := (CAUCHY_HOLOMORPHIC_APPROXIMATION_ERROR
    principalXi P.approximant principalXi_differentiable P.entire z
    P.disk.r P.E P.disk.r_pos
    (P.approx_error (unitNode P.J j) (unitNode_mem P.J j P.J_pos hj))).1
  change ‖P.xiValue j-principalXi z‖ ≤ _
  rw [show P.xiValue j-principalXi z =
    (P.xiValue j-P.approximant z)+(P.approximant z-principalXi z) by ring]
  exact (norm_add_le _ _).trans (add_le_add (P.xi_eval j hj) h)

theorem DERIV_NODE_ERROR (j : ℕ) (hj : j < P.J) :
    ‖P.derivativeValue j-edgeDerivative a b (unitNode P.J j)‖ ≤ P.e1 := by
  let z := CountRectangle.segment a b (unitNode P.J j)
  have h := (CAUCHY_HOLOMORPHIC_APPROXIMATION_ERROR
    principalXi P.approximant principalXi_differentiable P.entire z
    P.disk.r P.E P.disk.r_pos
    (P.approx_error (unitNode P.J j) (unitNode_mem P.J j P.J_pos hj.le))).2
  change ‖P.derivativeValue j-deriv principalXi z‖ ≤ _
  rw [show P.derivativeValue j-deriv principalXi z =
    (P.derivativeValue j-deriv P.approximant z)+
      (deriv P.approximant z-deriv principalXi z) by ring]
  exact (norm_add_le _ _).trans (add_le_add (P.deriv_eval j hj) h)

/-- The literal V48 receiver, with its previously separate analytic
and evaluation premises now derived from the holomorphic packet. -/
def toEdgeSamples : EdgeSamples a b where
  J := P.J
  J_pos := P.J_pos
  μ := P.μ
  μ_pos := P.μ_pos
  L0 := P.disk.L0
  L0_nonneg := P.disk.L0_nonneg
  L1 := P.disk.L1
  L1_nonneg := P.disk.L1_nonneg
  B1 := P.disk.B1
  B1_nonneg := P.disk.B1_nonneg
  e0 := P.e0
  e0_nonneg := P.e0_nonneg
  e1 := P.e1
  e1_nonneg := P.e1_nonneg
  eRound := P.ηRound
  eRound_nonneg := P.ηRound_nonneg
  xiValue := P.xiValue
  derivativeValue := P.derivativeValue
  integrandValue := P.integrandValue
  xi_lip := P.disk.XI_VARIATION
  deriv_lip := P.disk.DERIV_VARIATION
  deriv_bound := P.disk.DERIV_BOUND
  xi_error := P.XI_NODE_ERROR
  derivative_error := P.DERIV_NODE_ERROR
  sample_gap := P.sample_gap
  integrand_round := P.integrand_round

def edgeRadius : ℝ :=
  (‖b-a‖*(P.disk.L1/P.μ+P.disk.B1*P.disk.L0/P.μ^2))/(P.J : ℝ)+
    (P.ηRound+‖b-a‖*(P.e1/P.μ+P.disk.B1*P.e0/P.μ^2))

theorem EDGE_RADIUS_FORMULA : P.toEdgeSamples.radius = P.edgeRadius := rfl

theorem HOLOMORPHIC_PACKET_NONVANISHING
    (u : ℝ) (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    edgeXi a b u ≠ 0 :=
  P.toEdgeSamples.EDGE_NONZERO_FROM_SAMPLES u hu

theorem HOLOMORPHIC_PACKET_EDGE_ERROR :
    ‖unitQuadrature P.J P.integrandValue-
        CountRectangle.segmentLogDerivIntegral a b‖ ≤ P.edgeRadius :=
  P.toEdgeSamples.EDGE_INTEGRAL_ERROR

end EdgeHolomorphicPacket

structure RectangleHolomorphicPackets (R : CountRectangle) where
  bottom : EdgeHolomorphicPacket R.lowerLeft R.lowerRight
  right : EdgeHolomorphicPacket R.lowerRight R.upperRight
  top : EdgeHolomorphicPacket R.upperRight R.upperLeft
  left : EdgeHolomorphicPacket R.upperLeft R.lowerLeft

namespace RectangleHolomorphicPackets
variable {R : CountRectangle} (Q : RectangleHolomorphicPackets R)

def toRectangleSamples : RectangleSamples R :=
  ⟨Q.bottom.toEdgeSamples,Q.right.toEdgeSamples,
    Q.top.toEdgeSamples,Q.left.toEdgeSamples⟩

theorem HOLOMORPHIC_RECTANGLE_BOUNDARY_NONZERO : R.BoundaryNonzero :=
  Q.toRectangleSamples.BOUNDARY_NONZERO

theorem HOLOMORPHIC_RECTANGLE_COUNT_ERROR :
    |Q.toRectangleSamples.countApproximation-R.argumentCount| ≤
      (Q.bottom.edgeRadius+Q.right.edgeRadius+
        Q.top.edgeRadius+Q.left.edgeRadius)/(2*Real.pi) :=
  Q.toRectangleSamples.RECTANGLE_COUNT_ERROR

end RectangleHolomorphicPackets
end MasterPackage.WeilHolomorphicContourPacketV49
