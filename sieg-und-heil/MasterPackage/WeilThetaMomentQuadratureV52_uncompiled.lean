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

/-- Direct Lean structure consumed by the V51 Xi polynomial packet. -/
def toThetaMomentPacket (hT : 1≤T) :
    ∀ K' : ℕ, K'=K → ThetaEdgeRegion.MomentPacket
      (show ThetaEdgeRegion _ _ from ?_) := by
  intro K' hK
  subst K'
  exact ⟨P.coefficient,P.error,
    (fun k hk => P.error_nonneg k hk),
    (fun k hk => P.coefficient_error hT k hk)⟩

end ThetaMomentTable

/-- A non-dependent adapter: select the same (T,K) table for a concrete
    contour edge region. -/
def thetaMomentPacketForEdge
    {a b : ℂ} (R : ThetaEdgeRegion a b)
    (M : ThetaMomentTable R.T R.K) (hT : 1≤R.T) :
    R.MomentPacket :=
  ⟨M.coefficient,M.error,
    (fun k hk => M.error_nonneg k hk),
    (fun k hk => M.coefficient_error hT k hk)⟩

/-- Instantiating V51's edge receiver now requires only the moment table
    plus the finite Xi/derivative/quotient node packet. -/
def thetaEdgeHolomorphicPacket
    {a b : ℂ} (R : ThetaEdgeRegion a b)
    (M : ThetaMomentTable R.T R.K) (hT : 1≤R.T)
    (N : R.EdgeNodePacket (thetaMomentPacketForEdge R M hT)) :
    EdgeHolomorphicPacket a b :=
  R.toHolomorphicPacket (thetaMomentPacketForEdge R M hT) N

/-- Four independent edge regions share one finite moment table when their
    T and K parameters agree. The finite node packets remain edge-specific. -/
structure ThetaRectangleMomentPacket (R : CountRectangle) where
  B : ℕ
  radius : ℝ
  T : ℝ
  K : ℕ
  hRadius : 0≤radius
  hT : 1≤T
  hK : compactExpRadius radius T/((K+1 : ℕ) : ℝ)≤1/2
  moments : ThetaMomentTable T K
  bottomRegion : ThetaEdgeRegion R.lowerLeft R.lowerRight
  bottomMatches : bottomRegion.B=B ∧ bottomRegion.R=radius ∧
    bottomRegion.T=T ∧ bottomRegion.K=K
  bottomNodes : bottomRegion.EdgeNodePacket
    (thetaMomentPacketForEdge bottomRegion
      ⟨moments.entry⟩ hT)
  rightRegion : ThetaEdgeRegion R.lowerRight R.upperRight
  rightMatches : rightRegion.B=B ∧ rightRegion.R=radius ∧
    rightRegion.T=T ∧ rightRegion.K=K
  rightNodes : rightRegion.EdgeNodePacket
    (thetaMomentPacketForEdge rightRegion
      ⟨moments.entry⟩ hT)
  topRegion : ThetaEdgeRegion R.upperRight R.upperLeft
  topMatches : topRegion.B=B ∧ topRegion.R=radius ∧
    topRegion.T=T ∧ topRegion.K=K
  topNodes : topRegion.EdgeNodePacket
    (thetaMomentPacketForEdge topRegion
      ⟨moments.entry⟩ hT)
  leftRegion : ThetaEdgeRegion R.upperLeft R.lowerLeft
  leftMatches : leftRegion.B=B ∧ leftRegion.R=radius ∧
    leftRegion.T=T ∧ leftRegion.K=K
  leftNodes : leftRegion.EdgeNodePacket
    (thetaMomentPacketForEdge leftRegion
      ⟨moments.entry⟩ hT)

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
