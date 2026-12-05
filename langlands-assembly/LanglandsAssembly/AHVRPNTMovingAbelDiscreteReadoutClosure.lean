import LanglandsAssembly.AHVRPNTMovingAbelUniformBase
import LanglandsAssembly.AHVRPNTSharpCutoffAbelKernel
import LanglandsAssembly.AHVRPNTFixedTailL1BlockIdentity
import LanglandsAssembly.AHVRPNTFixedTailBoundaryAbelIdentity

set_option autoImplicit false
noncomputable section

open MeasureTheory Set
open scoped BigOperators

namespace LanglandsAssembly
namespace AHVRPNTMovingAbelDiscreteReadoutClosure

open Finset
open AHVRPNTSharpCutoff
open AHVRPNTMovingAbelUniformBase
open AHVRPNTFixedResponseL1
open AHVRPNTFixedTailBoundaryL1
open AHVRPNTFixedTailBoundaryAbelIdentity
open AHVRPNTFixedTailL1BlockIdentity
open AHVRPNTFixedTailBanachAbel
open AHVRPNTFixedTailKernel

/-!
# Native construction of the discrete moving-Abel norm readout

The moving-Abel interface in AHVRPNTSharpCutoffAbelKernel was reduced to
DiscreteAbelNormReadout.

All ingredients of that readout are now theoremic:

* the exact fixed-response L1 block identity;
* the exact boundary summation-by-parts identity;
* cutoff-one boundary vanishing;
* a compact-strip uniform bound for the cutoff-one response;
* a uniform bound for the moving principal-cell block.

For X=N+1 and b=width X, the L1 identities give

  X^(-b) B_X
    = F_1 - F_X + E_X
      - sum_{j=2}^N (j^(-b)-(j+1)^(-b)) B_j,

because B_1=0. Taking norms gives exactly the registered discrete Abel readout.
No new arithmetic or RH-level premise remains in this construction.
-/

/-- Single fixed-response L1 norm equals the frozen local-L1 norm. -/
theorem NORM_FIXED_RESPONSE_L1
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

/-- The successor-indexed boundary L1 base vector is exactly zero. -/
theorem BOUNDARY_L1_ZERO
    {q : ℕ} (χ : DirichletCharacter ℂ q)
    (T : ℝ) :
    boundaryL1 χ T 0 = 0 := by
  apply norm_eq_zero.mp
  rw [norm_boundaryL1]
  simp [localL1, BOUNDARY_SUM_ONE_EQ_ZERO]

/-- Endpoint boundary weight in the N-step block. -/
theorem BOUNDARY_ENDPOINT_WEIGHT
    (b : ℝ) (N : ℕ) (hN : 1 ≤ N) :
    boundaryWeight b (N - 1) =
      Real.rpow ((N : ℝ) + 1) (-b) := by
  unfold boundaryWeight powerWeight
  congr 2
  norm_cast
  omega

/-- The moving readout sum is exactly the interior term of the Banach
summation-by-parts formula; the missing j=1 term vanishes because B_1=0. -/
theorem MOVING_ABEL_SUM_EQ_INTERIOR
    {q : ℕ} (χ : DirichletCharacter ℂ q)
    (T b : ℝ) (N : ℕ) (hN : 1 ≤ N) :
    (∑ m ∈ range N,
        abelStep b ((m : ℝ) + 1) *
          localL1 (boundarySum χ (m + 1)) T) =
      ∑ i ∈ range (N - 1),
        fixedTailStep b ((i + 2 : ℕ) : ℝ) *
          ‖boundaryL1 χ T (i + 1)‖ := by
  obtain ⟨K, rfl⟩ :=
    Nat.exists_eq_succ_of_ne_zero (by omega : N ≠ 0)
  rw [sum_range_succ_comm]
  have hzero :
      abelStep b 1 *
          localL1 (boundarySum χ 1) T = 0 := by
    simp [BOUNDARY_SUM_ONE_EQ_ZERO, localL1]
  rw [hzero, zero_add]
  apply sum_congr rfl
  intro i hi
  rw [norm_boundaryL1]
  unfold fixedTailStep abelStep
  congr 2
  · push_cast
    ring
  · norm_cast
    omega

/-- Exact endpoint relation in the compact-height L1 space. -/
theorem MOVING_ENDPOINT_L1_IDENTITY
    {q : ℕ} (χ : DirichletCharacter ℂ q)
    (T b : ℝ) (hb : 0 < b)
    (N : ℕ) (hN : 1 ≤ N) :
    boundaryWeight b (N - 1) •
        boundaryL1 χ T N =
      fixedResponseL1 χ T b hb 0 -
        fixedResponseL1 χ T b hb N +
        principalErrorBlock χ T b hb 0 N -
        ∑ i ∈ range (N - 1),
          fixedTailStep b ((i + 2 : ℕ) : ℝ) •
            boundaryL1 χ T (i + 1) := by
  have hF :=
    FIXED_RESPONSE_L1_BLOCK_IDENTITY
      χ T b hb 0 N
  simp only [zero_add] at hF
  have hB :=
    boundaryAbelBlock_by_parts
      χ T b 0 N
  rw [BOUNDARY_L1_ZERO χ T, sub_zero, zero_add] at hB
  have hAbel :
      boundaryAbelBlock χ T b 0 N =
        fixedResponseL1 χ T b hb 0 -
          fixedResponseL1 χ T b hb N +
          principalErrorBlock χ T b hb 0 N := by
    calc
      boundaryAbelBlock χ T b 0 N =
          -(fixedResponseL1 χ T b hb N -
              fixedResponseL1 χ T b hb 0 -
              principalErrorBlock χ T b hb 0 N) := by
            rw [hF]
            abel
      _ = fixedResponseL1 χ T b hb 0 -
          fixedResponseL1 χ T b hb N +
          principalErrorBlock χ T b hb 0 N := by
            abel
  rw [hAbel] at hB
  calc
    boundaryWeight b (N - 1) • boundaryL1 χ T N
        =
      boundaryAbelBlock χ T b 0 N -
        ∑ i ∈ range (N - 1),
          fixedTailStep b ((i + 2 : ℕ) : ℝ) •
            boundaryL1 χ T (i + 1) := by
          rw [hB]
          abel
    _ = _ := by
      rw [hAbel]

/-- The discrete Abel readout is no longer an external arithmetic interface. -/
def nativeDiscreteAbelNormReadout
    {q : ℕ} (χ : DirichletCharacter ℂ q) :
    DiscreteAbelNormReadout χ where
  estimate := by
    intro T hT
    obtain ⟨Cbase, hCbase, hbase⟩ :=
      MOVING_BASE_RESPONSE_L1_BOUND χ T hT
    let Cerr : ℝ := 6 * T * width 2
    have hCerr : 0 ≤ Cerr := by
      dsimp [Cerr]
      exact mul_nonneg
        (mul_nonneg (by norm_num) hT.le)
        (WIDTH_NONNEG 2)
    let D : ℝ := Cbase + Cerr
    have hD : 0 ≤ D := add_nonneg hCbase hCerr
    refine ⟨D, hD, ?_⟩
    intro N hN
    let X : ℕ := N + 1
    let b : ℝ := width X
    have hX : 2 ≤ X := by
      dsimp [X]
      omega
    have hb : 0 < b := WIDTH_POS_OF_TWO_LE X hX
    have hEndpoint :=
      MOVING_ENDPOINT_L1_IDENTITY
        χ T b hb N hN
    have hEndpointNorm :
        ‖boundaryWeight b (N - 1) •
            boundaryL1 χ T N‖ ≤
          ‖fixedResponseL1 χ T b hb N‖ +
          Cbase + Cerr +
          (∑ m ∈ range N,
            abelStep b ((m : ℝ) + 1) *
              localL1 (boundarySum χ (m + 1)) T) := by
      rw [hEndpoint]
      have hsumNorm :
          ‖∑ i ∈ range (N - 1),
              fixedTailStep b ((i + 2 : ℕ) : ℝ) •
                boundaryL1 χ T (i + 1)‖ ≤
            ∑ i ∈ range (N - 1),
              fixedTailStep b ((i + 2 : ℕ) : ℝ) *
                ‖boundaryL1 χ T (i + 1)‖ := by
        calc
          _ ≤ ∑ i ∈ range (N - 1),
              ‖fixedTailStep b ((i + 2 : ℕ) : ℝ) •
                boundaryL1 χ T (i + 1)‖ :=
            norm_sum_le _ _
          _ = _ := by
            apply sum_congr rfl
            intro i hi
            rw [norm_smul, Real.norm_eq_abs,
              abs_of_nonneg
                (fixedTailStep_nonneg b
                  ((i + 2 : ℕ) : ℝ) hb.le (by positivity))]
      have hbaseX :
          ‖fixedResponseL1 χ T b hb 0‖ ≤ Cbase := by
        rw [NORM_FIXED_RESPONSE_L1]
        exact hbase X hX
      have herr :
          ‖principalErrorBlock χ T b hb 0 N‖ ≤ Cerr := by
        exact
          MOVING_PRINCIPAL_ERROR_BLOCK_BOUND
            χ T hT X N hX
      have hinterior :
          (∑ i ∈ range (N - 1),
              fixedTailStep b ((i + 2 : ℕ) : ℝ) *
                ‖boundaryL1 χ T (i + 1)‖) =
            ∑ m ∈ range N,
              abelStep b ((m : ℝ) + 1) *
                localL1 (boundarySum χ (m + 1)) T :=
        (MOVING_ABEL_SUM_EQ_INTERIOR
          χ T b N hN).symm
      calc
        ‖fixedResponseL1 χ T b hb 0 -
            fixedResponseL1 χ T b hb N +
            principalErrorBlock χ T b hb 0 N -
            ∑ i ∈ range (N - 1),
              fixedTailStep b ((i + 2 : ℕ) : ℝ) •
                boundaryL1 χ T (i + 1)‖
            ≤
          ‖fixedResponseL1 χ T b hb N‖ +
          ‖fixedResponseL1 χ T b hb 0‖ +
          ‖principalErrorBlock χ T b hb 0 N‖ +
          ‖∑ i ∈ range (N - 1),
              fixedTailStep b ((i + 2 : ℕ) : ℝ) •
                boundaryL1 χ T (i + 1)‖ := by
              calc
                _ ≤
                    ‖fixedResponseL1 χ T b hb 0 -
                      fixedResponseL1 χ T b hb N +
                      principalErrorBlock χ T b hb 0 N‖ +
                    ‖∑ i ∈ range (N - 1),
                      fixedTailStep b ((i + 2 : ℕ) : ℝ) •
                        boundaryL1 χ T (i + 1)‖ :=
                  norm_sub_le _ _
                _ ≤
                    (‖fixedResponseL1 χ T b hb 0‖ +
                      ‖fixedResponseL1 χ T b hb N‖ +
                      ‖principalErrorBlock χ T b hb 0 N‖) +
                    ‖∑ i ∈ range (N - 1),
                      fixedTailStep b ((i + 2 : ℕ) : ℝ) •
                        boundaryL1 χ T (i + 1)‖ := by
                  gcongr
                  exact
                    (norm_add_le
                      (fixedResponseL1 χ T b hb 0 -
                        fixedResponseL1 χ T b hb N)
                      (principalErrorBlock χ T b hb 0 N)).trans
                      (add_le_add_right
                        (norm_sub_le _ _) _)
                _ = _ := by ring
        _ ≤
          ‖fixedResponseL1 χ T b hb N‖ +
          Cbase + Cerr +
          (∑ i ∈ range (N - 1),
            fixedTailStep b ((i + 2 : ℕ) : ℝ) *
              ‖boundaryL1 χ T (i + 1)‖) := by
            linarith [hsumNorm]
        _ = _ := by rw [hinterior]
    have hweight :
        boundaryWeight b (N - 1) =
          Real.rpow ((N : ℝ) + 1) (-b) :=
      BOUNDARY_ENDPOINT_WEIGHT b N hN
    have hweight0 :
        0 ≤ boundaryWeight b (N - 1) :=
      Real.rpow_nonneg (by positivity) _
    have hleft :
        ‖boundaryWeight b (N - 1) •
            boundaryL1 χ T N‖ =
          Real.rpow ((N : ℝ) + 1) (-b) *
            localL1 (boundarySum χ (N + 1)) T := by
      rw [norm_smul, Real.norm_eq_abs,
        abs_of_nonneg hweight0, hweight,
        norm_boundaryL1]
    have hmoving :
        ‖fixedResponseL1 χ T b hb N‖ =
          localL1 (approxResponse χ (N + 1)) T := by
      rw [NORM_FIXED_RESPONSE_L1]
      simpa [b, X] using
        congrArg
          (fun r : ℝ → ℝ => localL1 r T)
          (show
            (fun t =>
              fixedResponse χ (N + 1) (width (N + 1)) t) =
              approxResponse χ (N + 1) by
                funext t
                exact (moving_response_eq_fixed
                  χ (N + 1) t).symm)
    rw [hleft, hmoving] at hEndpointNorm
    dsimp [D, Cerr, b, X] at hEndpointNorm
    simpa [add_assoc] using hEndpointNorm

/-- Public closure of the moving-Abel target from the literal formulas. -/
theorem MOVING_ABEL_CONTROL_NATIVE
    {q : ℕ} (χ : DirichletCharacter ℂ q) :
    MovingAbelControl χ :=
  MOVING_ABEL_CONTROL_OF_DISCRETE_READOUT
    χ (nativeDiscreteAbelNormReadout χ)

/-- Family-wide moving-Abel target, now theoremically constructed. -/
theorem MOVING_ABEL_TARGET_NATIVE :
    AHVRPNTOnlyAxiomAssembly.MovingAbelTarget := by
  intro q _ χ hχ
  exact MOVING_ABEL_CONTROL_NATIVE χ

end AHVRPNTMovingAbelDiscreteReadoutClosure
end LanglandsAssembly
