import MasterPackage.WeilThetaMomentQuadratureV52_uncompiled
import Mathlib.Analysis.Calculus.MeanValue

set_option autoImplicit false
noncomputable section

open Set
open scoped BigOperators Topology

namespace MasterPackage.WeilThetaMomentDerivativeV53

open WeilContourMeshV48
open WeilXiThetaPolynomialV50
open WeilThetaMomentQuadratureV52

/-!
SOURCE ONLY — UNCOMPILED.

Replace the abstract Lipschitz field in each V52 moment entry by a
derivative function, a HasDerivWithinAt certificate on the unit interval,
and a uniform derivative norm bound. Convexity of [0,1] and the native
mean-value inequality derive the required complex Lipschitz estimate.

The derivative norm bound and finite node-value enclosures remain
certified numerical inputs. No unproved termwise theta differentiation
or interval-arithmetic implementation is assumed.
-/

/-- A certified derivative envelope for one scaled theta moment density. -/
structure MomentUnitDerivativeBound (T : ℝ) (k : ℕ) where
  L : ℝ
  L_nonneg : 0≤L
  derivative : ℝ → ℂ
  hasDerivWithin : ∀ u ∈ Set.Icc (0 : ℝ) 1,
    HasDerivWithinAt (unitMomentIntegrand T k) (derivative u)
      (Set.Icc (0 : ℝ) 1) u
  derivative_norm : ∀ u ∈ Set.Icc (0 : ℝ) 1,
    ‖derivative u‖≤L

namespace MomentUnitDerivativeBound

variable {T : ℝ} {k : ℕ} (D : MomentUnitDerivativeBound T k)

theorem LIPSCHITZ (u : ℝ) (hu : u ∈ Set.Icc (0 : ℝ) 1)
    (v : ℝ) (hv : v ∈ Set.Icc (0 : ℝ) 1) :
    ‖unitMomentIntegrand T k u-unitMomentIntegrand T k v‖≤
      D.L*|u-v| := by
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    D.hasDerivWithin D.derivative_norm (convex_Icc (0 : ℝ) 1) hu hv
  calc
    _ = ‖unitMomentIntegrand T k v-unitMomentIntegrand T k u‖ :=
      norm_sub_rev _ _
    _ ≤ D.L*‖v-u‖ := h
    _ = D.L*|u-v| := by rw [Real.norm_eq_abs,abs_sub_comm]

end MomentUnitDerivativeBound

/-- All finite data for one moment: derivative enclosure plus node
    evaluations. -/
structure CertifiedMomentQuadrature (T : ℝ) (k : ℕ) where
  derivative : MomentUnitDerivativeBound T k
  J : ℕ
  J_pos : 0<J
  η : ℝ
  η_nonneg : 0≤η
  value : ℕ → ℂ
  node_error : ∀ j, j<J,
    ‖value j-unitMomentIntegrand T k (unitNode J j)‖≤η

namespace CertifiedMomentQuadrature

variable {T : ℝ} {k : ℕ} (P : CertifiedMomentQuadrature T k)

def toMomentEntry : MomentEntry T k where
  J := P.J
  J_pos := P.J_pos
  L := P.derivative.L
  L_nonneg := P.derivative.L_nonneg
  η := P.η
  η_nonneg := P.η_nonneg
  value := P.value
  lipschitz := P.derivative.LIPSCHITZ
  node_error := P.node_error

theorem COEFFICIENT_ENCLOSURE (hT : 1≤T) :
    ‖P.toMomentEntry.coefficient-thetaMoment T k‖≤
      P.derivative.L/(P.J:ℝ)+P.η :=
  P.toMomentEntry.COEFFICIENT_ENCLOSURE hT

theorem COEFFICIENT_RADIUS_NONNEG :
    0≤P.toMomentEntry.errorRadius :=
  P.toMomentEntry.errorRadius_nonneg

end CertifiedMomentQuadrature

/-- A finite family of derivative-certified moment quadratures. -/
structure CertifiedThetaMomentTable (T : ℝ) (K : ℕ) where
  entry : ∀ k : ℕ, k<K → CertifiedMomentQuadrature T k

namespace CertifiedThetaMomentTable

variable {T : ℝ} {K : ℕ} (P : CertifiedThetaMomentTable T K)

def toThetaMomentTable : ThetaMomentTable T K where
  entry := fun k hk => (P.entry k hk).toMomentEntry

theorem MOMENT_TABLE_COEFFICIENT_ERROR (hT : 1≤T) (k : ℕ) (hk : k<K) :
    ‖P.toThetaMomentTable.coefficient k-thetaMoment T k‖≤
      P.toThetaMomentTable.error k :=
  P.toThetaMomentTable.coefficient_error hT k hk

theorem MOMENT_TABLE_RADIUS_NONNEG (k : ℕ) (hk : k<K) :
    0≤P.toThetaMomentTable.error k :=
  P.toThetaMomentTable.error_nonneg k hk

end CertifiedThetaMomentTable

/-- Convert a derivative-certified finite moment table directly into
    V51's edge-local moment packet. -/
def thetaEdgeMomentPacketOfDerivativeData
    {a b : ℂ} (R : ThetaEdgeRegion a b)
    (M : CertifiedThetaMomentTable R.T R.K) (hT : 1≤R.T)
    (N : R.EdgeNodePacket (thetaMomentPacketForEdge R M.toThetaMomentTable hT)) :
    ThetaMomentEdgePacket a b where
  region := R
  moments := M.toThetaMomentTable
  hT := hT
  nodes := N

/-- The only remaining moment arithmetic inputs are derivative norms
    and node enclosures, both indexed by finite k and j. -/
theorem derivative_packet_generates_V52_entry
    {T : ℝ} {k : ℕ} (P : CertifiedMomentQuadrature T k) :
    ∃ E : MomentEntry T k, E.L=P.derivative.L ∧
      E.η=P.η ∧ E.coefficient=unitQuadrature P.J P.value :=
  ⟨P.toMomentEntry,rfl,rfl,rfl⟩

end MasterPackage.WeilThetaMomentDerivativeV53

#print axioms MasterPackage.WeilThetaMomentDerivativeV53.MomentUnitDerivativeBound.LIPSCHITZ
#print axioms MasterPackage.WeilThetaMomentDerivativeV53.CertifiedMomentQuadrature.COEFFICIENT_ENCLOSURE
#print axioms MasterPackage.WeilThetaMomentDerivativeV53.CertifiedThetaMomentTable.MOMENT_TABLE_COEFFICIENT_ERROR
