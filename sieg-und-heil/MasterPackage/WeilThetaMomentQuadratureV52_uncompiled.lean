import MasterPackage.WeilThetaContourBridgeV51_uncompiled

set_option autoImplicit false
noncomputable section

open MeasureTheory Set
open scoped BigOperators Topology Interval

namespace MasterPackage.WeilThetaMomentQuadratureV52

open WeilContourMeshV48
open WeilXiThetaSplitV50
open WeilXiThetaPolynomialV50
open WeilThetaContourBridgeV51

/-!
SOURCE ONLY — UNCOMPILED.

Convert each finite theta moment into an explicit complex quadrature on
the fixed unit interval. The change of variables t=1+(T-1)u is proved
exactly. A supplied Lipschitz bound for the scaled moment density and
certified values at the left mesh nodes imply an explicit coefficient
radius L/J+eta by the V48 complex mesh theorem.

The remaining analytic/numerical data are the moment-density Lipschitz
constant and certified finite node values. They are not inferred from
mere continuity. This module turns them into actual coefficient
enclosures consumed by the V50 entire-polynomial Xi approximant.
-/

/-- The scaled unit-interval integrand after t=1+(T-1)u. -/
def unitMomentIntegrand (T : ℝ) (k : ℕ) (u : ℝ) : ℂ :=
  ((T-1 : ℝ) : ℂ) • momentDensity k (1+(T-1)*u)

theorem THETA_MOMENT_UNIT_REPARAMETERIZATION
    (T : ℝ) (hT : 1≤T) (k : ℕ) :
    (∫ u in (0 : ℝ)..1, unitMomentIntegrand T k u)=thetaMoment T k := by
  let c : ℝ := T-1
  have hc : 0≤c := by dsimp [c]; linarith
  have he : c+1=T := by dsimp [c]; ring
  have hscale :
      (∫ u in (0 : ℝ)..1, ((c : ℝ):ℂ) •
        momentDensity k (1+c*u)) =
        ((c : ℝ):ℂ) •
          (∫ u in (0 : ℝ)..1, momentDensity k (1+c*u)) := by
    rw [intervalIntegral.integral_smul]
  have hchange :
      ((c : ℝ):ℂ) •
        (∫ u in (0 : ℝ)..1, momentDensity k (1+c*u)) =
        (∫ t in (0 : ℝ)..c, momentDensity k (1+t)) := by
    rw [show (fun u : ℝ => momentDensity k (1+c*u)) =
      (fun u => momentDensity k (1+(c*u))) by rfl]
    rw [← intervalIntegral.smul_integral_comp_mul_left (f := fun t => momentDensity k (1+t)) c]
    simp
  have hshift :
      (∫ t in (0 : ℝ)..c, momentDensity k (1+t)) =
        (∫ t in (1 : ℝ)..T, momentDensity k t) := by
    rw [intervalIntegral.integral_comp_add_right (f := momentDensity k) 1]
    simp [he]
  change (∫ u in (0 : ℝ)..1,
      ((T-1 : ℝ):ℂ) • momentDensity k (1+(T-1)*u)) =
      (∫ t in (1 : ℝ)..T, momentDensity k t)
  simpa [c] using hscale.trans (hchange.trans hshift)

/-- One moment's complete finite numerical quadrature input. -/
structure MomentEntry (T : ℝ) (k : ℕ) where
  J : ℕ
  J_pos : 0 < J
  L : ℝ
  L_nonneg : 0≤L
  η : ℝ
  η_nonneg : 0≤η
  value : ℕ → ℂ
  lipschitz : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ v ∈ Set.Icc (0 : ℝ) 1,
    ‖unitMomentIntegrand T k u-unitMomentIntegrand T k v‖≤L*|u-v|
  node_error : ∀ j, j<J,
    ‖value j-unitMomentIntegrand T k (unitNode J j)‖≤η

namespace MomentEntry

variable {T : ℝ} {k : ℕ} (P : MomentEntry T k)

def coefficient : ℂ := unitQuadrature P.J P.value

def errorRadius : ℝ := P.L/(P.J : ℝ)+P.η

theorem errorRadius_nonneg : 0≤P.errorRadius := by
  unfold errorRadius
  exact add_nonneg (div_nonneg P.L_nonneg (by positivity)) P.η_nonneg

theorem COEFFICIENT_ENCLOSURE (hT : 1≤T) :
    ‖P.coefficient-thetaMoment T k‖≤P.errorRadius := by
  have h := COMPLEX_UNIT_QUADRATURE_ERROR
    (unitMomentIntegrand T k) P.J P.J_pos P.L P.η P.L_nonneg
    P.value P.lipschitz P.node_error
  rw [← THETA_MOMENT_UNIT_REPARAMETERIZATION T hT k]
  unfold coefficient errorRadius
  rw [norm_sub_rev]
  exact h

end MomentEntry

/-- A table of independently certified moment entries for all coefficients
    of a fixed truncation. Different moments may use different meshes. -/
structure ThetaMomentTable (T : ℝ) (K : ℕ) where
  entry : ∀ k : ℕ, k<K → MomentEntry T k

namespace ThetaMomentTable

variable {T : ℝ} {K : ℕ} (P : ThetaMomentTable T K)

def coefficient (k : ℕ) : ℂ :=
  if hk : k<K then (P.entry k hk).coefficient else 0

def error (k : ℕ) : ℝ :=
  if hk : k<K then (P.entry k hk).errorRadius else 0

theorem error_nonneg (k : ℕ) (hk : k<K) : 0≤P.error k := by
  simp [error,hk]
  exact (P.entry k hk).errorRadius_nonneg

theorem coefficient_error (hT : 1≤T) (k : ℕ) (hk : k<K) :
    ‖P.coefficient k-thetaMoment T k‖≤P.error k := by
  simp only [coefficient,error,hk]
  exact (P.entry k hk).COEFFICIENT_ENCLOSURE hT

/-- A moment table directly instantiates the V51 moment packet for a
    particular contour edge region. -/
def thetaMomentPacketForEdge
    {a b : ℂ} (R : ThetaEdgeRegion a b)
    (M : ThetaMomentTable R.T R.K) (hT : 1≤R.T) :
    R.MomentPacket :=
  ⟨M.coefficient,M.error,
    (fun k hk => M.error_nonneg k hk),
    (fun k hk => M.coefficient_error hT k hk)⟩

/-- All edge-local data required to turn an explicit moment table into
    one V49 holomorphic contour edge packet. -/
structure ThetaMomentEdgePacket (a b : ℂ) where
  region : ThetaEdgeRegion a b
  moments : ThetaMomentTable region.T region.K
  hT : 1≤region.T
  nodes : region.EdgeNodePacket
    (thetaMomentPacketForEdge region moments hT)

namespace ThetaMomentEdgePacket

variable {a b : ℂ} (P : ThetaMomentEdgePacket a b)

def toHolomorphicPacket : EdgeHolomorphicPacket a b :=
  P.region.toHolomorphicPacket
    (thetaMomentPacketForEdge P.region P.moments P.hT) P.nodes

end ThetaMomentEdgePacket

/-- Four edge-specific moment quadratures are assembled into the V51
    rectangle packet. They may use different truncations and meshes. -/
structure ThetaRectangleMomentPacket (R : CountRectangle) where
  bottom : ThetaMomentEdgePacket R.lowerLeft R.lowerRight
  right : ThetaMomentEdgePacket R.lowerRight R.upperRight
  top : ThetaMomentEdgePacket R.upperRight R.upperLeft
  left : ThetaMomentEdgePacket R.upperLeft R.lowerLeft

namespace ThetaRectangleMomentPacket

variable {R : CountRectangle} (P : ThetaRectangleMomentPacket R)

def toThetaRectanglePacket : ThetaRectanglePacket R where
  bottomRegion := P.bottom.region
  bottomMoments := thetaMomentPacketForEdge P.bottom.region
    P.bottom.moments P.bottom.hT
  bottomNodes := P.bottom.nodes
  rightRegion := P.right.region
  rightMoments := thetaMomentPacketForEdge P.right.region
    P.right.moments P.right.hT
  rightNodes := P.right.nodes
  topRegion := P.top.region
  topMoments := thetaMomentPacketForEdge P.top.region
    P.top.moments P.top.hT
  topNodes := P.top.nodes
  leftRegion := P.left.region
  leftMoments := thetaMomentPacketForEdge P.left.region
    P.left.moments P.left.hT
  leftNodes := P.left.nodes

def toHolomorphicPackets : RectangleHolomorphicPackets R :=
  P.toThetaRectanglePacket.toHolomorphicPackets

def toRectangleSamples : RectangleSamples R :=
  P.toHolomorphicPackets.toRectangleSamples

def toRectangularCountCertificate
    (H : ℕ) (hCover : R.CoversWindow H)
    (hh : R.left<R.right) (hv : R.bottom<R.top)
    (hCount : R.BoundaryNonzero →
      HasSum R.regionOrderWeight R.argumentCount)
    (v η : ℝ)
    (hRound : |v-P.toRectangleSamples.countApproximation|≤η) :
    RectangularCountCertificate H :=
  P.toRectangleSamples.toEnclosingCertificate H hCover hh hv
    hCount v η hRound

theorem THETA_MOMENT_CONTOUR_AND_HARDY_SIGNS_GIVE_COMPLETE_WINDOW
    (hS : ZeroKernelSummable) (M : ℕ) (D : HardyLineInterface)
    (S : HardySignChangePacket (M+1) D.hardyZ)
    (hCountBound : S.count≤M+1)
    (hCover : R.CoversWindow (M+1))
    (hh : R.left<R.right) (hv : R.bottom<R.top)
    (hCount : R.BoundaryNonzero →
      HasSum R.regionOrderWeight R.argumentCount)
    (v η : ℝ)
    (hRound : |v-P.toRectangleSamples.countApproximation|≤η)
    (hGap : v+η+P.toRectangleSamples.countRadius<(S.count:ℝ)+1) :
    CompleteZeroWindow M (S.rootValues D.continuous) :=
  P.toThetaRectanglePacket.THETA_POLYNOMIAL_CONTOUR_AND_HARDY_SIGNS_GIVE_COMPLETE_WINDOW
    hS M D S hCountBound hCover hh hv hCount v η hRound hGap

end ThetaRectangleMomentPacket

/-!
The final rectangle-level assembly deliberately remains a simple
conversion from the four independently checked edge packets. The
geometric equalities in ThetaRectangleMomentPacket are source-level
index coherence conditions; if a Lean elaboration rejects them because
of proof irrelevance or dependent structure projections, retain the
four edge-specific MomentPacket arguments instead of coercing unsafely.
-/

end MasterPackage.WeilThetaMomentQuadratureV52

#print axioms MasterPackage.WeilThetaMomentQuadratureV52.THETA_MOMENT_UNIT_REPARAMETERIZATION
#print axioms MasterPackage.WeilThetaMomentQuadratureV52.MomentEntry.COEFFICIENT_ENCLOSURE
#print axioms MasterPackage.WeilThetaMomentQuadratureV52.ThetaMomentTable.coefficient_error
#print axioms MasterPackage.WeilThetaMomentQuadratureV52.thetaMomentPacketForEdge
