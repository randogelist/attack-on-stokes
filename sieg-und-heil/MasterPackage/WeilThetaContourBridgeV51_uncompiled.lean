import MasterPackage.WeilHolomorphicContourPacketV49_uncompiled
import MasterPackage.WeilXiThetaPolynomialV50_uncompiled

set_option autoImplicit false
noncomputable section

open Set
open scoped BigOperators Topology

namespace MasterPackage.WeilThetaContourBridgeV51

open WeilContourCountV44
open WeilHardySignChangesV45
open WeilContourSampleCertificateV48
open WeilHolomorphicContourPacketV49
open WeilXiThetaSplitV50
open WeilXiThetaEnvelopeV50
open WeilXiThetaPolynomialV50
open WeilCertifiedTailV40
open WeilQuantitativeHeightV41

/-!
SOURCE ONLY — UNCOMPILED.

This is the V49/V50 join. A finite theta-moment polynomial approximates
the completed principal Xi uniformly on a region. The same polynomial
is holomorphic, so the Cauchy disk theorem supplies simultaneous value
and first-derivative enclosures. The Cauchy envelope supplies the
first/second derivative bounds needed for the quotient-integrand
Lipschitz constant. Four resulting edge packets feed V48's rectangle
count error and V44's zero-table completeness receiver.

Finite moments, moment errors, region bounds, node evaluations,
quotient rounding, and a certified numerical count rounding are
still explicit finite inputs. No moment values or contour data are
invented. The classical argument principle remains an explicit premise.
-/

/-- A compact region containing the Cauchy circle around every point
    on an edge, together with the real-part constraints for the theta
    exponential tail. -/
structure ThetaEdgeRegion (a b : ℂ) where
  B : ℕ
  R : ℝ
  T : ℝ
  K : ℕ
  hR : 0 ≤ R
  hT : 1 ≤ T
  hK : compactExpRadius R T/((K+1 : ℕ) : ℝ) ≤ 1/2
  diskRadius : ℝ
  diskRadius_pos : 0 < diskRadius
  region_bounds :
    ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ w ∈ Metric.sphere
      (CountRectangle.segment a b u) diskRadius,
        ‖w‖ ≤ R ∧ ‖1-w‖ ≤ R ∧
        w.re ≤ 2*(B : ℝ) ∧ (1-w).re ≤ 2*(B : ℝ)

theorem thetaCompactTaylorRadius_nonneg
    (R T : ℝ) (hR : 0 ≤ R) (hT : 1 ≤ T) (K : ℕ) :
    0 ≤ compactTaylorRadius R T K := by
  unfold compactTaylorRadius compactExpRadius
  have hfac : 0 < (K.factorial : ℝ) := by
    exact_mod_cast Nat.factorial_pos K
  have hT' : 0 ≤ T-1 := by linarith
  positivity

theorem thetaCoefficientRadius_nonneg
    (R : ℝ) (hR : 0 ≤ R) (K : ℕ) (e : ℕ → ℝ)
    (he : ∀ k, k < K → 0 ≤ e k) :
    0 ≤ coefficientRadius R K e := by
  unfold coefficientRadius
  apply Finset.sum_nonneg
  intro k hk
  have hk' : k < K := Finset.mem_range.mp hk
  exact mul_nonneg (mul_nonneg (by norm_num) (he k hk'))
    (pow_nonneg hR _)

theorem xiApproxRadius_nonneg
    (B : ℕ) (R T : ℝ) (hR : 0 ≤ R) (hT : 1 ≤ T)
    (K : ℕ) (e : ℕ → ℝ) (he : ∀ k, k < K → 0 ≤ e k) :
    0 ≤ xiApproxRadius B R T K e := by
  unfold xiApproxRadius
  apply mul_nonneg
  · positivity
  · have htail : 0 ≤ 2*thetaMassConstant B*Real.exp (-T/2) := by
      exact mul_nonneg (mul_nonneg (by norm_num) (thetaMassConstant_nonneg B))
        (Real.exp_nonneg _)
    have hcompact := thetaCompactTaylorRadius_nonneg R T hR hT K
    have hcoeff := thetaCoefficientRadius_nonneg R hR K e he
    linarith

namespace ThetaEdgeRegion

variable {a b : ℂ} (P : ThetaEdgeRegion a b)

def momentCoefficients : ℕ → ℂ := fun _ => 0

/-- Finite theta moments and their certified absolute enclosure radii. -/
structure MomentPacket where
  coefficient : ℕ → ℂ
  error : ℕ → ℝ
  error_nonneg : ∀ k, k < P.K → 0 ≤ error k
  error_bound : ∀ k, k < P.K,
    ‖coefficient k-thetaMoment P.T k‖ ≤ error k

/-- Finite node values for Xi, its first derivative, and the final
    logarithmic-derivative integrand. These are the only remaining
    node-level numerical computations. -/
structure EdgeNodePacket (m : MomentPacket P) where
  J : ℕ
  J_pos : 0 < J
  μ : ℝ
  μ_pos : 0 < μ
  η0 : ℝ
  η0_nonneg : 0 ≤ η0
  η1 : ℝ
  η1_nonneg : 0 ≤ η1
  ηRound : ℝ
  ηRound_nonneg : 0 ≤ ηRound
  xiValue : ℕ → ℂ
  derivativeValue : ℕ → ℂ
  integrandValue : ℕ → ℂ
  xi_eval : ∀ j, j ≤ J,
    ‖xiValue j-xiPolynomial P.K m.coefficient
      (CountRectangle.segment a b (unitNode J j))‖ ≤ η0
  deriv_eval : ∀ j, j < J,
    ‖derivativeValue j-deriv (xiPolynomial P.K m.coefficient)
      (CountRectangle.segment a b (unitNode J j))‖ ≤ η1
  sample_gap : ∀ j, j ≤ J,
    μ+(η0+xiApproxRadius P.B P.R P.T P.K m.error)+
      (‖b-a‖*((2*(1/2+P.R^2*thetaMassConstant P.B)/P.diskRadius^2)/
        μ+(1/2+P.R^2*thetaMassConstant P.B)*
        (‖b-a‖*(1/2+P.R^2*thetaMassConstant P.B)/P.diskRadius^2))/μ^2)/
        (J : ℝ) ≤ ‖xiValue j‖
  integrand_round : ∀ j, j < J,
    ‖integrandValue j-
      (derivativeValue j/xiValue j)*(b-a)‖ ≤ ηRound

/-- The Cauchy circle envelope for Xi is supplied by the theta integral
    and the V50 exponential tail bound. -/
def diskEnvelope : EdgeDiskEnvelope a b where
  r := P.diskRadius
  r_pos := P.diskRadius_pos
  A := 1/2+P.R^2*thetaMassConstant P.B
  A_nonneg := by positivity
  bound := by
    intro u hu w hw
    rcases P.region_bounds u hu w hw with ⟨hs,href,hre,hrefre⟩
    exact XI_NORM_BOUND_FROM_THETA w P.B P.R P.hR hs href hre hrefre

theorem polynomial_uniform_error (m : MomentPacket P)
    (u : ℝ) (hu : u ∈ Set.Icc (0 : ℝ) 1)
    (w : ℂ) (hw : w ∈ Metric.sphere
      (CountRectangle.segment a b u) P.diskRadius) :
    ‖xiPolynomial P.K m.coefficient w-principalXi w‖ ≤
      xiApproxRadius P.B P.R P.T P.K m.error := by
  rcases P.region_bounds u hu w hw with ⟨hs,href,hre,hrefre⟩
  exact XI_THETA_POLYNOMIAL_UNIFORM_ERROR P.B P.R P.T P.hR P.hT
    P.K P.hK m.coefficient m.error m.error_bound w hs href hre hrefre

/-- Bridge the polynomial approximant into the V49 holomorphic edge packet. -/
def toHolomorphicPacket (m : MomentPacket P) (N : EdgeNodePacket P m) :
    EdgeHolomorphicPacket a b where
  disk := P.diskEnvelope
  J := N.J
  J_pos := N.J_pos
  μ := N.μ
  μ_pos := N.μ_pos
  approximant := xiPolynomial P.K m.coefficient
  entire := XI_POLYNOMIAL_ENTIRE P.K m.coefficient
  E := xiApproxRadius P.B P.R P.T P.K m.error
  E_nonneg := xiApproxRadius_nonneg P.B P.R P.hR P.hT P.K m.error
    m.error_nonneg
  approx_error := P.polynomial_uniform_error m
  η0 := N.η0
  η0_nonneg := N.η0_nonneg
  η1 := N.η1
  η1_nonneg := N.η1_nonneg
  ηRound := N.ηRound
  ηRound_nonneg := N.ηRound_nonneg
  xiValue := N.xiValue
  derivativeValue := N.derivativeValue
  integrandValue := N.integrandValue
  xi_eval := N.xi_eval
  deriv_eval := N.deriv_eval
  sample_gap := by
    intro j hj
    simpa [EdgeDiskEnvelope.B1,EdgeDiskEnvelope.B2,
      EdgeDiskEnvelope.L0,EdgeDiskEnvelope.L1,diskEnvelope,
      EdgeHolomorphicPacket.e0] using N.sample_gap j hj
  integrand_round := N.integrand_round

end ThetaEdgeRegion

/-- Four independent theta/moment/node packets cover all four oriented
    sides. Their individual finite Taylor polynomials need not share
    coefficients, but all four certify the same completed Xi. -/
structure ThetaRectanglePacket (R : CountRectangle) where
  bottomRegion : ThetaEdgeRegion R.lowerLeft R.lowerRight
  bottomMoments : bottomRegion.MomentPacket
  bottomNodes : bottomRegion.EdgeNodePacket bottomMoments
  rightRegion : ThetaEdgeRegion R.lowerRight R.upperRight
  rightMoments : rightRegion.MomentPacket
  rightNodes : rightRegion.EdgeNodePacket rightMoments
  topRegion : ThetaEdgeRegion R.upperRight R.upperLeft
  topMoments : topRegion.MomentPacket
  topNodes : topRegion.EdgeNodePacket topMoments
  leftRegion : ThetaEdgeRegion R.upperLeft R.lowerLeft
  leftMoments : leftRegion.MomentPacket
  leftNodes : leftRegion.EdgeNodePacket leftMoments

namespace ThetaRectanglePacket

variable {R : CountRectangle} (P : ThetaRectanglePacket R)

def toHolomorphicPackets : RectangleHolomorphicPackets R :=
  ⟨P.bottomRegion.toHolomorphicPacket P.bottomMoments P.bottomNodes,
    P.rightRegion.toHolomorphicPacket P.rightMoments P.rightNodes,
    P.topRegion.toHolomorphicPacket P.topMoments P.topNodes,
    P.leftRegion.toHolomorphicPacket P.leftMoments P.leftNodes⟩

def toRectangleSamples : RectangleSamples R :=
  P.toHolomorphicPackets.toRectangleSamples

theorem boundary_nonzero : R.BoundaryNonzero :=
  P.toRectangleSamples.BOUNDARY_NONZERO

theorem count_error :
    |P.toRectangleSamples.countApproximation-R.argumentCount| ≤
      P.toRectangleSamples.countRadius :=
  P.toRectangleSamples.RECTANGLE_COUNT_ERROR

/-- Full receiver into V44's rectangular count certificate. -/
def toRectangularCountCertificate
    (H : ℕ) (hCover : R.CoversWindow H)
    (hh : R.left < R.right) (hv : R.bottom < R.top)
    (hCount : R.BoundaryNonzero → HasSum R.regionOrderWeight R.argumentCount)
    (v η : ℝ)
    (hRound : |v-P.toRectangleSamples.countApproximation| ≤ η) :
    RectangularCountCertificate H :=
  P.toRectangleSamples.toEnclosingCertificate H hCover hh hv hCount v η hRound

/-- The zero-table completeness theorem now takes theta moment data and
    finite node certificates rather than an abstract contour quadrature
    object. The numerical count still must fall below the next integer. -/
theorem THETA_POLYNOMIAL_CONTOUR_AND_HARDY_SIGNS_GIVE_COMPLETE_WINDOW
    (hS : ZeroKernelSummable) (M : ℕ) (D : HardyLineInterface)
    (S : HardySignChangePacket (M+1) D.hardyZ)
    (hCountBound : S.count ≤ M+1)
    (hCover : R.CoversWindow (M+1))
    (hh : R.left < R.right) (hv : R.bottom < R.top)
    (hCount : R.BoundaryNonzero → HasSum R.regionOrderWeight R.argumentCount)
    (v η : ℝ)
    (hRound : |v-P.toRectangleSamples.countApproximation| ≤ η)
    (hGap : v+η+P.toRectangleSamples.countRadius < (S.count : ℝ)+1) :
    CompleteZeroWindow M (S.rootValues D.continuous) := by
  let C := P.toRectangularCountCertificate (M+1) hCover hh hv hCount v η hRound
  have hUpper : C.upper < (S.count : ℝ)+1 := by
    dsimp [C,RectangularCountCertificate.upper]
    exact hGap
  have hU := C.BOUNDED_ZERO_COUNT_UPPER hS
  have hsumlower :
      (S.count : ℝ) ≤
        (∑ t ∈ S.rootValues D.continuous,
          (multiplicity principal t : ℝ)) := by
    have hsub := S.rootValues_subset_actual hS D.continuous D.zero_to_multiplicity
    have hlocal :
        (∑ t ∈ S.rootValues D.continuous, (1 : ℕ)) ≤
          ∑ t ∈ S.rootValues D.continuous, multiplicity principal t :=
      Finset.sum_le_sum (fun t ht =>
        Nat.one_le_iff_ne_zero.mpr
          ((mem_actualZeroWindow_iff hS (M+1) t).mp (hsub ht)).2)
    have hcard : (∑ t ∈ S.rootValues D.continuous, (1 : ℕ)) = S.count := by
      rw [Finset.sum_const,Finset.card_range,S.rootValues_card D.continuous]
    exact_mod_cast (hcard ▸ hlocal)
  apply COMPLETE_WINDOW_OF_COUNT_UPPER hS M (S.rootValues D.continuous)
  · intro t ht
    rcases Finset.mem_image.mp ht with ⟨i,hi,rfl⟩
    have hr := S.rootAt_mem D.continuous i (Finset.mem_range.mp hi)
    have hh' := S.inside i (Finset.mem_range.mp hi)
    exact abs_le.mpr ⟨hh'.1.trans hr.1.1,hr.1.2.trans hh'.2⟩
  · exact C.upper
  · exact hU
  · linarith

end ThetaRectanglePacket

end MasterPackage.WeilThetaContourBridgeV51

#print axioms MasterPackage.WeilThetaContourBridgeV51.ThetaEdgeRegion.toHolomorphicPacket
#print axioms MasterPackage.WeilThetaContourBridgeV51.ThetaRectanglePacket.toHolomorphicPackets
#print axioms MasterPackage.WeilThetaContourBridgeV51.ThetaRectanglePacket.THETA_POLYNOMIAL_CONTOUR_AND_HARDY_SIGNS_GIVE_COMPLETE_WINDOW
