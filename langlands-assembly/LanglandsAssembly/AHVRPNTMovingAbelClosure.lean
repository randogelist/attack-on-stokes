import LanglandsAssembly.AHVRPNTMovingAbelAnchor
import LanglandsAssembly.AHVRPNTMovingAbelEndpointIdentity
import LanglandsAssembly.AHVRPNTMovingAbelScalarKernel
import LanglandsAssembly.AHVRPNTFixedTailPrincipalErrorBlockBound

set_option autoImplicit false
noncomputable section

open Filter MeasureTheory Set
open scoped BigOperators

namespace LanglandsAssembly
namespace AHVRPNTMovingAbelClosure

open Finset
open AHVRPNTSharpCutoff
open AHVRPNTMovingAbelNumerics
open AHVRPNTMovingAbelCoarseKernel
open AHVRPNTMovingAbelScalarKernel
open AHVRPNTMovingAbelEndpointIdentity
open AHVRPNTMovingAbelAnchor
open AHVRPNTFixedTailKernel
open AHVRPNTFixedTailBanachAbel
open AHVRPNTFixedTailBoundaryL1
open AHVRPNTFixedTailBoundaryAbelIdentity
open AHVRPNTFixedResponseL1
open AHVRPNTFixedTailPrincipalErrorL1
open AHVRPNTFixedTailPrincipalErrorBlockBound

/-- The actual moving width is positive once the cutoff is at least two. -/
theorem width_pos_of_two_le
    (X : ℕ) (hX : 2 ≤ X) :
    0 < width X := by
  unfold width
  apply inv_pos.mpr
  apply Real.sqrt_pos.2
  apply Real.log_pos
  exact_mod_cast (show 1 < X by omega)

/-- Endpoint rescaling used when solving the Abel identity for the critical
boundary value. -/
def movingEndpointScale (ε b : ℝ) (X : ℕ) : ℝ :=
  Real.rpow (X : ℝ) b /
    Real.rpow ((X + 1 : ℕ) : ℝ) ε

theorem movingEndpointScale_nonneg
    (ε b : ℝ) (X : ℕ) :
    0 ≤ movingEndpointScale ε b X := by
  unfold movingEndpointScale
  positivity

theorem movingEndpointScale_le_one
    (ε b : ℝ) (hε : 0 ≤ ε)
    (X : ℕ) (hX : 1 ≤ X)
    (hbε : b ≤ ε) :
    movingEndpointScale ε b X ≤ 1 := by
  have hbase : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
  have hpowExp :
      Real.rpow (X : ℝ) b ≤
        Real.rpow (X : ℝ) ε :=
    Real.rpow_le_rpow_of_exponent_le hbase hbε
  have hpowBase :
      Real.rpow (X : ℝ) ε ≤
        Real.rpow ((X + 1 : ℕ) : ℝ) ε := by
    apply Real.rpow_le_rpow
    · exact Nat.cast_nonneg X
    · exact_mod_cast (Nat.le_succ X)
    · exact hε
  have hden :
      0 < Real.rpow ((X + 1 : ℕ) : ℝ) ε :=
    Real.rpow_pos_of_pos (by positivity) _
  apply (div_le_iff₀ hden).2
  simpa using hpowExp.trans hpowBase

theorem boundaryWeight_endpoint
    (b : ℝ) (X : ℕ) (hX : 2 ≤ X) :
    boundaryWeight b (X - 2) =
      Real.rpow (X : ℝ) (-b) := by
  unfold boundaryWeight powerWeight
  congr 2
  norm_cast
  omega

/-- The endpoint scale cancels the terminal negative power and converts the
L1 boundary vector exactly into scaledBoundaryNorm. -/
theorem scaledBoundaryNorm_eq_endpointScale
    {q : ℕ} (χ : DirichletCharacter ℂ q)
    (T ε b : ℝ)
    (X : ℕ) (hX : 2 ≤ X) :
    scaledBoundaryNorm χ T ε X =
      movingEndpointScale ε b X *
        ‖boundaryWeight b (X - 2) •
          boundaryL1 χ T (X - 1)‖ := by
  have hXp : 0 < (X : ℝ) := by exact_mod_cast (show 0 < X by omega)
  have hprod :
      Real.rpow (X : ℝ) b *
          Real.rpow (X : ℝ) (-b) = 1 := by
    rw [← Real.rpow_add hXp]
    simp
  rw [norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (powerWeight_nonneg b _),
    boundaryWeight_endpoint b X hX,
    norm_boundaryL1]
  unfold scaledBoundaryNorm movingEndpointScale
  have hXm : X - 1 + 1 = X := by omega
  rw [hXm]
  calc
    localL1 (boundarySum χ X) T /
        Real.rpow ((X + 1 : ℕ) : ℝ) ε
        =
      (Real.rpow (X : ℝ) b /
        Real.rpow ((X + 1 : ℕ) : ℝ) ε) *
        (Real.rpow (X : ℝ) (-b) *
          localL1 (boundarySum χ X) T) := by
      field_simp [Real.rpow_ne_zero_of_pos hXp]
      nlinarith [hprod]
    _ = _ := rfl

/-- The endpoint scale times the polynomial prefix growth is at most one. -/
theorem endpointScale_mul_growth_le_one
    (ε b : ℝ) (hε : 0 ≤ ε)
    (X : ℕ) (hX : 1 ≤ X) :
    movingEndpointScale ε b X *
        Real.rpow (X : ℝ) (ε - b) ≤ 1 := by
  have hXp : 0 < (X : ℝ) := by exact_mod_cast (show 0 < X by omega)
  have hden :
      0 < Real.rpow ((X + 1 : ℕ) : ℝ) ε :=
    Real.rpow_pos_of_pos (by positivity) _
  have hprod :
      Real.rpow (X : ℝ) b *
          Real.rpow (X : ℝ) (ε - b) =
        Real.rpow (X : ℝ) ε := by
    rw [← Real.rpow_add hXp]
    congr 1
    ring
  have hbase :
      Real.rpow (X : ℝ) ε ≤
        Real.rpow ((X + 1 : ℕ) : ℝ) ε := by
    apply Real.rpow_le_rpow
    · exact Nat.cast_nonneg X
    · exact_mod_cast Nat.le_succ X
    · exact hε
  unfold movingEndpointScale
  rw [div_mul_eq_mul_div, hprod]
  exact (div_le_one hden.le).2 hbase

/-- L1 norm of one fixed response vector. -/
theorem norm_fixedResponseL1
    {q : ℕ} (χ : DirichletCharacter ℂ q)
    (T b : ℝ) (hb : 0 < b) (n : ℕ) :
    ‖fixedResponseL1 χ T b hb n‖ =
      localL1 (fixedResponse χ (n + 1) b) T := by
  unfold fixedResponseL1 localL1
  rw [L1.norm_eq_integral_norm]
  calc
    (∫ t,
        ‖(fixedResponseIntegrable χ T b hb n).toL1
          (fixedResponse χ (n + 1) b) t‖
        ∂volume.restrict (Icc (-T) T))
        =
      ∫ t,
        ‖fixedResponse χ (n + 1) b t‖
        ∂volume.restrict (Icc (-T) T) := by
          apply integral_congr_ae
          exact
            ((fixedResponseIntegrable χ T b hb n).coeFn_toL1).
              fun_comp norm
    _ = ∫ t in Icc (-T) T,
        |fixedResponse χ (n + 1) b t| := by
          simp only [Real.norm_eq_abs]

/-- Principal-error block is uniformly bounded when the moving width is
bounded above by ε. -/
theorem principalErrorBlock_le_smallWidth
    {q : ℕ} (χ : DirichletCharacter ℂ q)
    (T ε b : ℝ)
    (hT : 0 < T) (hε : 0 < ε)
    (hb : 0 < b) (hbε : b ≤ ε)
    (N : ℕ) :
    ‖principalErrorBlock χ T b hb 0 N‖ ≤
      6 * T * ε := by
  have hsum :
      ‖principalErrorBlock χ T b hb 0 N‖ ≤
        (2 * T * b) *
          (∑ i ∈ range N,
            Real.rpow ((i + 1 : ℕ) : ℝ)
              (-b - (3 / 2 : ℝ))) := by
    unfold principalErrorBlock
    calc
      ‖∑ i ∈ range N,
          principalErrorL1 χ T b hb i‖
          ≤ ∑ i ∈ range N,
              ‖principalErrorL1 χ T b hb i‖ :=
        norm_sum_le _ _
      _ ≤ ∑ i ∈ range N,
          (2 * T) *
            (b * Real.rpow ((i + 1 : ℕ) : ℝ)
              (-b - (3 / 2 : ℝ))) := by
        apply sum_le_sum
        intro i hi
        exact norm_principalErrorL1_le
          χ T b hT hb i
      _ = (2 * T * b) *
          (∑ i ∈ range N,
            Real.rpow ((i + 1 : ℕ) : ℝ)
              (-b - (3 / 2 : ℝ))) := by
        rw [← mul_sum]
        ring
  have hs :=
    PRINCIPAL_RPOW_BLOCK_SUM_LE b hb 0 N
  have hcoef : 0 ≤ 2 * T * b := by positivity
  calc
    ‖principalErrorBlock χ T b hb 0 N‖
        ≤ (2 * T * b) *
          (∑ i ∈ range N,
            Real.rpow ((i + 1 : ℕ) : ℝ)
              (-b - (3 / 2 : ℝ))) := hsum
    _ ≤ (2 * T * b) *
        (3 * Real.rpow (1 : ℝ)
          (-b - (1 / 2 : ℝ))) :=
      mul_le_mul_of_nonneg_left hs hcoef
    _ = 6 * T * b := by
      simp
      ring
    _ ≤ 6 * T * ε := by
      nlinarith

/-- Prefix boundary block controlled by the growing Abel kernel. -/
theorem movingPrefixBlock_le
    {q : ℕ} (χ : DirichletCharacter ℂ q)
    (T ε b M : ℝ)
    (hε : 0 < ε) (hb : 0 < b) (hbε : b < ε)
    (hM : 0 ≤ M)
    (X : ℕ) (hX : 2 ≤ X)
    (hp :
      ∀ m : ℕ, m ≤ X →
        scaledBoundaryNorm χ T ε m ≤ M) :
    ‖∑ i ∈ range (X - 2),
        fixedTailStep b ((i + 2 : ℕ) : ℝ) •
          boundaryL1 χ T (i + 1)‖ ≤
      M * movingAbelCoefficient ε b *
        Real.rpow (X : ℝ) (ε - b) := by
  have hterm :
      ∀ i ∈ range (X - 2),
        ‖fixedTailStep b ((i + 2 : ℕ) : ℝ) •
          boundaryL1 χ T (i + 1)‖ ≤
        M * movingAbelKernel ε b ((i + 2 : ℕ) : ℝ) := by
    intro i hi
    have him : i + 2 ≤ X := by
      have hir := mem_range.mp hi
      omega
    have hs := hp (i + 2) him
    have hden :
        0 < Real.rpow ((i + 3 : ℕ) : ℝ) ε :=
      Real.rpow_pos_of_pos (by positivity) _
    have hlocal :
        ‖boundaryL1 χ T (i + 1)‖ ≤
          M * Real.rpow ((i + 3 : ℕ) : ℝ) ε := by
      rw [norm_boundaryL1]
      unfold scaledBoundaryNorm at hs
      exact (div_le_iff₀ hden).mp hs
    have hstep :
        0 ≤ fixedTailStep b ((i + 2 : ℕ) : ℝ) :=
      fixedTailStep_nonneg b _ hb.le (by positivity)
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hstep]
    calc
      fixedTailStep b ((i + 2 : ℕ) : ℝ) *
          ‖boundaryL1 χ T (i + 1)‖
          ≤ fixedTailStep b ((i + 2 : ℕ) : ℝ) *
              (M * Real.rpow ((i + 3 : ℕ) : ℝ) ε) :=
        mul_le_mul_of_nonneg_left hlocal hstep
      _ = M * movingAbelKernel ε b ((i + 2 : ℕ) : ℝ) := by
        unfold movingAbelKernel
        push_cast
        ring
  calc
    ‖∑ i ∈ range (X - 2),
        fixedTailStep b ((i + 2 : ℕ) : ℝ) •
          boundaryL1 χ T (i + 1)‖
        ≤ ∑ i ∈ range (X - 2),
            ‖fixedTailStep b ((i + 2 : ℕ) : ℝ) •
              boundaryL1 χ T (i + 1)‖ :=
      norm_sum_le _ _
    _ ≤ ∑ i ∈ range (X - 2),
          M * movingAbelKernel ε b ((i + 2 : ℕ) : ℝ) :=
      sum_le_sum hterm
    _ = M *
        (∑ i ∈ range (X - 2),
          movingAbelKernel ε b ((2 : ℝ) + i)) := by
      rw [← mul_sum]
      apply congrArg
      apply sum_congr rfl
      intro i hi
      congr 2
      push_cast
      ring
    _ ≤ M *
        (movingAbelCoefficient ε b *
          Real.rpow ((2 : ℝ) + (X - 2 : ℕ)) (ε - b)) := by
      apply mul_le_mul_of_nonneg_left _ hM
      exact
        MOVING_ABEL_KERNEL_SUM_LE_END
          ε b 2 hε.le hb hbε (by norm_num) (X - 2)
    _ = M * movingAbelCoefficient ε b *
        Real.rpow (X : ℝ) (ε - b) := by
      have hx : (2 : ℝ) + (X - 2 : ℕ) = X := by
        norm_cast
        omega
      rw [hx]
      ring

/--
The coarse moving-Abel estimate is theoremically available from the exact
endpoint identity, the scalar kernel, and the compact cutoff-one anchor.
-/
def coarseRawMovingAbelControlNative
    {q : ℕ} (χ : DirichletCharacter ℂ q) :
    CoarseRawMovingAbelControl χ where
  estimate := by
    intro T hT ε hε
    obtain ⟨D0, hD0, hAnchor⟩ :=
      MOVING_ABEL_ANCHOR_BOUND_NATIVE χ T ε hT hε
    let D : ℝ := D0 + 6 * T * ε
    have hD : 0 ≤ D := by
      dsimp [D]
      positivity
    refine ⟨2, 1, D, by norm_num, hD, ?_⟩
    intro X hX M hM hp hwidth
    have hX2 : 2 ≤ X := hX
    have hb : 0 < width X :=
      width_pos_of_two_le X hX2
    have hbε : width X ≤ ε := hwidth.le
    have hscale0 :
        0 ≤ movingEndpointScale ε (width X) X :=
      movingEndpointScale_nonneg ε (width X) X
    have hscale1 :
        movingEndpointScale ε (width X) X ≤ 1 :=
      movingEndpointScale_le_one ε (width X) hε.le
        X (by omega) hbε
    have hid :=
      MOVING_ABEL_ENDPOINT_IDENTITY
        χ T (width X) hb (X - 1) (by omega)
    have hweighted :
        ‖boundaryWeight (width X) (X - 2) •
            boundaryL1 χ T (X - 1)‖ ≤
          ‖fixedResponseL1 χ T (width X) hb 0‖ +
          ‖fixedResponseL1 χ T (width X) hb (X - 1)‖ +
          ‖principalErrorBlock χ T (width X) hb 0 (X - 1)‖ +
          ‖∑ i ∈ range (X - 2),
              fixedTailStep (width X) ((i + 2 : ℕ) : ℝ) •
                boundaryL1 χ T (i + 1)‖ := by
      rw [hid]
      calc
        ‖fixedResponseL1 χ T (width X) hb 0 -
            fixedResponseL1 χ T (width X) hb (X - 1) +
            principalErrorBlock χ T (width X) hb 0 (X - 1) -
            ∑ i ∈ range (X - 2),
              fixedTailStep (width X) ((i + 2 : ℕ) : ℝ) •
                boundaryL1 χ T (i + 1)‖
            ≤
          ‖fixedResponseL1 χ T (width X) hb 0 -
            fixedResponseL1 χ T (width X) hb (X - 1) +
            principalErrorBlock χ T (width X) hb 0 (X - 1)‖ +
          ‖∑ i ∈ range (X - 2),
              fixedTailStep (width X) ((i + 2 : ℕ) : ℝ) •
                boundaryL1 χ T (i + 1)‖ :=
          norm_sub_le _ _
        _ ≤
          (‖fixedResponseL1 χ T (width X) hb 0 -
              fixedResponseL1 χ T (width X) hb (X - 1)‖ +
            ‖principalErrorBlock χ T (width X) hb 0 (X - 1)‖) +
          ‖∑ i ∈ range (X - 2),
              fixedTailStep (width X) ((i + 2 : ℕ) : ℝ) •
                boundaryL1 χ T (i + 1)‖ := by
          gcongr
          exact norm_add_le _ _
        _ ≤
          (‖fixedResponseL1 χ T (width X) hb 0‖ +
            ‖fixedResponseL1 χ T (width X) hb (X - 1)‖ +
            ‖principalErrorBlock χ T (width X) hb 0 (X - 1)‖) +
          ‖∑ i ∈ range (X - 2),
              fixedTailStep (width X) ((i + 2 : ℕ) : ℝ) •
                boundaryL1 χ T (i + 1)‖ := by
          gcongr
          exact norm_sub_le _ _
        _ = _ := by ring
    have hAnchorX :
        ‖fixedResponseL1 χ T (width X) hb 0‖ ≤ D0 := by
      rw [norm_fixedResponseL1]
      exact hAnchor (width X) hb hbε
    have hResponse :
        ‖fixedResponseL1 χ T (width X) hb (X - 1)‖ =
          localL1 (approxResponse χ X) T := by
      rw [norm_fixedResponseL1]
      have hXm : X - 1 + 1 = X := by omega
      rw [hXm]
      congr 1
      funext t
      exact (moving_response_eq_fixed χ X t).symm
    have hError :
        ‖principalErrorBlock χ T (width X) hb 0 (X - 1)‖ ≤
          6 * T * ε :=
      principalErrorBlock_le_smallWidth
        χ T ε (width X) hT hε hb hbε (X - 1)
    have hPrefix :
        ‖∑ i ∈ range (X - 2),
            fixedTailStep (width X) ((i + 2 : ℕ) : ℝ) •
              boundaryL1 χ T (i + 1)‖ ≤
          M * movingAbelCoefficient ε (width X) *
            Real.rpow (X : ℝ) (ε - width X) :=
      movingPrefixBlock_le
        χ T ε (width X) M hε hb hwidth hM X hX2 hp
    have hscaleGrowth :
        movingEndpointScale ε (width X) X *
          Real.rpow (X : ℝ) (ε - width X) ≤ 1 :=
      endpointScale_mul_growth_le_one
        ε (width X) hε.le X (by omega)
    rw [scaledBoundaryNorm_eq_endpointScale
      χ T ε (width X) X hX2]
    calc
      movingEndpointScale ε (width X) X *
          ‖boundaryWeight (width X) (X - 2) •
            boundaryL1 χ T (X - 1)‖
          ≤ movingEndpointScale ε (width X) X *
            (‖fixedResponseL1 χ T (width X) hb 0‖ +
             ‖fixedResponseL1 χ T (width X) hb (X - 1)‖ +
             ‖principalErrorBlock χ T (width X) hb 0 (X - 1)‖ +
             ‖∑ i ∈ range (X - 2),
                fixedTailStep (width X) ((i + 2 : ℕ) : ℝ) •
                  boundaryL1 χ T (i + 1)‖) :=
        mul_le_mul_of_nonneg_left hweighted hscale0
      _ ≤
        localL1 (approxResponse χ X) T +
          D0 + 6 * T * ε +
          movingAbelCoefficient ε (width X) * M := by
        rw [hResponse]
        have h1 :
            movingEndpointScale ε (width X) X *
              ‖fixedResponseL1 χ T (width X) hb 0‖ ≤ D0 :=
          (mul_le_mul hscale1 hAnchorX
            (norm_nonneg _) hscale0).trans
            (by simpa using hD0)
        have h2 :
            movingEndpointScale ε (width X) X *
              localL1 (approxResponse χ X) T ≤
            localL1 (approxResponse χ X) T := by
          exact mul_le_of_le_one_left
            (by
              unfold localL1
              exact integral_nonneg
                (fun _ => abs_nonneg _))
            hscale1
        have h3 :
            movingEndpointScale ε (width X) X *
              ‖principalErrorBlock χ T (width X) hb 0 (X - 1)‖ ≤
            6 * T * ε :=
          (mul_le_mul hscale1 hError
            (norm_nonneg _) hscale0).trans
            (by positivity)
        have h4 :
            movingEndpointScale ε (width X) X *
              ‖∑ i ∈ range (X - 2),
                fixedTailStep (width X) ((i + 2 : ℕ) : ℝ) •
                  boundaryL1 χ T (i + 1)‖ ≤
            movingAbelCoefficient ε (width X) * M := by
          calc
            _ ≤ movingEndpointScale ε (width X) X *
                (M * movingAbelCoefficient ε (width X) *
                  Real.rpow (X : ℝ) (ε - width X)) :=
              mul_le_mul_of_nonneg_left hPrefix hscale0
            _ = (M * movingAbelCoefficient ε (width X)) *
                (movingEndpointScale ε (width X) X *
                  Real.rpow (X : ℝ) (ε - width X)) := by ring
            _ ≤ (M * movingAbelCoefficient ε (width X)) * 1 := by
              apply mul_le_mul_of_nonneg_left hscaleGrowth
              exact mul_nonneg hM
                (movingAbelCoefficient_nonneg
                  ε (width X) hε.le hb.le hwidth)
            _ = movingAbelCoefficient ε (width X) * M := by ring
        nlinarith
      _ =
        (1 : ℝ) * localL1 (approxResponse χ X) T +
          D + coarseAbelCoefficient ε X * M := by
        rw [movingAbelCoefficient_width_eq_coarse]
        dsimp [D]
        ring

/-- Family-wide theoremic coarse moving-Abel target. -/
theorem COARSE_RAW_MOVING_ABEL_TARGET_NATIVE :
    CoarseRawMovingAbelTarget := by
  intro q _ χ hχ
  exact coarseRawMovingAbelControlNative χ

/-- Therefore the public MovingAbelTarget is theoremically closed. -/
theorem MOVING_ABEL_TARGET_NATIVE :
    AHVRPNTOnlyAxiomAssembly.MovingAbelTarget :=
  MOVING_ABEL_TARGET_OF_COARSE_RAW
    COARSE_RAW_MOVING_ABEL_TARGET_NATIVE

#print axioms coarseRawMovingAbelControlNative
#print axioms COARSE_RAW_MOVING_ABEL_TARGET_NATIVE
#print axioms MOVING_ABEL_TARGET_NATIVE

end AHVRPNTMovingAbelClosure
end LanglandsAssembly
