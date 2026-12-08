import MasterPackage.WeilThetaMomentDensityV55_uncompiled
import MasterPackage.WeilXiGaussianMomentsV51_uncompiled

set_option autoImplicit false
noncomputable section

open Set
open scoped BigOperators Topology

namespace MasterPackage.WeilThetaGaussianMomentNodesV56

open WeilContourMeshV48
open WeilContourCountV44
open WeilXiThetaPolynomialV50
open WeilThetaMomentQuadratureV52
open WeilThetaMomentDerivativeV53
open WeilThetaMomentDensityV55
open WeilXiGaussianMomentsV51
open WeilThetaContourBridgeV51

/-!
SOURCE ONLY — UNCOMPILED.

V51 already identifies the theta remainder with the positive Gaussian
series and proves a uniform finite tail:
  0 <= gaussianSum(t)-finiteGaussian(N,t)
  <= 2*exp(-(N+1)^2), for t>=1.

Use this theorem to construct the V53 moment node values directly as
finite Gaussian sums. The pointwise node error is exactly the scaled
V51 Gaussian tail times the monotone logarithmic moment weight. The
derivative bound is the V55 theorem, so no free Lipschitz or moment
node-error input remains.

The finite Gaussian terms still use exact Real.exp expressions. A
machine-readable rational interval evaluator for those exponentials
would be a later numerical implementation layer; it is not silently
assumed here. The Xi/derivative/quotient contour node packet remains
a distinct input to V51.
-/

/-- Explicit finite Gaussian approximation to the scaled unit moment
    integrand at its j-th left mesh node. -/
def gaussianUnitMomentValue
    (T : ℝ) (N k J j : ℕ) : ℂ := by
  exact (((T-1:ℝ) *
    finiteMomentDensity N k (1+(T-1)*unitNode J j) : ℝ) : ℂ)

/-- Uniform error radius from the V51 Gaussian tail, scaled to the
    affine unit-moment integrand. -/
def gaussianUnitMomentError (T : ℝ) (N k : ℕ) : ℝ :=
  (T-1)*gaussianTailRadius N*momentWeight k T

/-- Elementary rational majorant for the Gaussian truncation radius. -/
theorem gaussianTailRadius_rational_le (N : ℕ) :
    gaussianTailRadius N ≤ 2/(1+((N:ℝ)+1)^2) := by
  let x : ℝ := ((N:ℝ)+1)^2
  have hx : 0≤x := sq_nonneg _
  have hexp : 1+x≤Real.exp x := Real.add_one_le_exp x
  have hInv : Real.exp (-x)≤1/(1+x) := by
    rw [Real.exp_neg]
    exact (inv_le_inv₀ (by positivity : 0<1+x) (Real.exp_pos x)).2 hexp
  unfold gaussianTailRadius
  dsimp [x]
  exact mul_le_mul_of_nonneg_left hInv (by norm_num)

theorem gaussianUnitMomentError_nonneg
    (T : ℝ) (N k : ℕ) (hT : 1≤T) :
    0≤gaussianUnitMomentError T N k := by
  unfold gaussianUnitMomentError gaussianTailRadius
  have hweight := momentWeight_nonneg k T hT
  have htn : 0≤T-1 := by linarith
  positivity

theorem gaussianUnitMomentValue_error
    (T : ℝ) (N k J : ℕ) (hT : 1≤T)
    (j : ℕ) (hj : j<J) :
    ‖gaussianUnitMomentValue T N k J j-
      unitMomentIntegrand T k (unitNode J j)‖≤
        gaussianUnitMomentError T N k := by
  let u := unitNode J j
  have hu : u∈Set.Icc (0:ℝ) 1 :=
    unitNode_mem J j (by omega) hj.le
  have htu : 1≤1+(T-1)*u := by
    have h := mul_nonneg (sub_nonneg.mpr hT) hu.1
    dsimp [u]
    linarith
  have htT : 1+(T-1)*u≤T := by
    have h := mul_le_mul_of_nonneg_left hu.2 (sub_nonneg.mpr hT)
    dsimp [u]
    linarith
  have hpoint := FINITE_MOMENT_POINTWISE_ERROR N k T
    (1+(T-1)*u) ⟨htu,htT⟩
  have hpoint' :
      ‖(finiteMomentDensity N k (1+(T-1)*u):ℂ)-
        momentDensity k (1+(T-1)*u)‖ ≤
          gaussianTailRadius N*momentWeight k T := by
    simpa only [norm_sub_rev] using hpoint
  have hscale : 0≤T-1 := by linarith
  have hcast :
      gaussianUnitMomentValue T N k J j =
        (T-1:ℝ) • (finiteMomentDensity N k (1+(T-1)*u):ℂ) := by
    simp [gaussianUnitMomentValue,u]
  change ‖gaussianUnitMomentValue T N k J j-
      (T-1:ℝ) • momentDensity k (1+(T-1)*u)‖≤_
  rw [hcast,← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_nonneg hscale]
  exact mul_le_mul_of_nonneg_left hpoint' hscale

/-- A derivative-certified V53 quadrature entry with exact finite
    Gaussian node values and a proved uniform truncation radius. -/
def gaussianCertifiedMomentQuadrature
    (T : ℝ) (k : ℕ) (hT : 1≤T)
    (J : ℕ) (hJ : 0<J) (N : ℕ) :
    CertifiedMomentQuadrature T k where
  derivative := thetaMomentUnitDerivativeBound T k hT
  J := J
  J_pos := hJ
  η := gaussianUnitMomentError T N k
  η_nonneg := gaussianUnitMomentError_nonneg T N k hT
  value := fun j => gaussianUnitMomentValue T N k J j
  node_error := fun j hj =>
    gaussianUnitMomentValue_error T N k J hT j hj

theorem GAUSSIAN_MOMENT_COEFFICIENT_ENCLOSURE
    (T : ℝ) (k : ℕ) (hT : 1≤T)
    (J : ℕ) (hJ : 0<J) (N : ℕ) :
    ‖(gaussianCertifiedMomentQuadrature T k hT J hJ N).toMomentEntry.coefficient-
      thetaMoment T k‖ ≤
        thetaUnitMomentDerivativeBound T k/(J:ℝ)+
          gaussianUnitMomentError T N k :=
  (gaussianCertifiedMomentQuadrature T k hT J hJ N).COEFFICIENT_ENCLOSURE hT

/-- All moments k<K use one common Gaussian truncation and unit mesh.
    The finite Gaussian node values and error radii are generated from
    the exact V51 tail proof; only the node mesh size and truncation
    budget are chosen. -/
def gaussianCertifiedThetaMomentTable
    (T : ℝ) (K : ℕ) (hT : 1≤T)
    (J : ℕ) (hJ : 0<J) (N : ℕ) :
    CertifiedThetaMomentTable T K where
  entry := fun k hk => gaussianCertifiedMomentQuadrature T k hT J hJ N

def gaussianThetaMomentTable
    (T : ℝ) (K : ℕ) (hT : 1≤T)
    (J : ℕ) (hJ : 0<J) (N : ℕ) :
    ThetaMomentTable T K :=
  (gaussianCertifiedThetaMomentTable T K hT J hJ N).toThetaMomentTable

/-- Edge-specific contour node evaluations remain separate, but the
    moment table is now generated entirely from finite Gaussian sums. -/
def gaussianThetaMomentEdgePacket
    {a b : ℂ} (R : ThetaEdgeRegion a b)
    (J : ℕ) (hJ : 0<J) (N : ℕ)
    (nodes : R.EdgeNodePacket
      (thetaMomentPacketForEdge R
        (gaussianThetaMomentTable R.T R.K R.hT J hJ N) R.hT)) :
    ThetaMomentEdgePacket a b where
  region := R
  moments := gaussianThetaMomentTable R.T R.K R.hT J hJ N
  hT := R.hT
  nodes := nodes

/-- Four generated Gaussian moment packets assemble the V52 rectangle
    packet without an abstract coefficient table. -/
def gaussianThetaRectangleMomentPacket
    (R : CountRectangle)
    (bottom : ThetaMomentEdgePacket R.lowerLeft R.lowerRight)
    (right : ThetaMomentEdgePacket R.lowerRight R.upperRight)
    (top : ThetaMomentEdgePacket R.upperRight R.upperLeft)
    (left : ThetaMomentEdgePacket R.upperLeft R.lowerLeft) :
    ThetaRectangleMomentPacket R :=
  ⟨bottom,right,top,left⟩

end MasterPackage.WeilThetaGaussianMomentNodesV56

#print axioms MasterPackage.WeilThetaGaussianMomentNodesV56.gaussianUnitMomentValue_error
#print axioms MasterPackage.WeilThetaGaussianMomentNodesV56.gaussianCertifiedMomentQuadrature
#print axioms MasterPackage.WeilThetaGaussianMomentNodesV56.GAUSSIAN_MOMENT_COEFFICIENT_ENCLOSURE
