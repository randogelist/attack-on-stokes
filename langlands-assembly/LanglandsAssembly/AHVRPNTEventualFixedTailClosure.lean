import LanglandsAssembly.AHVRPNTFixedTailBoundaryTailRate
import LanglandsAssembly.AHVRPNTFixedTailPrincipalCellTail
import LanglandsAssembly.AHVRPNTFixedTailL1BlockIdentity
import LanglandsAssembly.AHVRPNTSharpCutoffDuality
import LanglandsAssembly.AHVRPNTOnlyCompletionBridgeClosure

set_option autoImplicit false
noncomputable section

open Filter MeasureTheory Set
open scoped BigOperators

namespace LanglandsAssembly
namespace AHVRPNTEventualFixedTailClosure

open Finset
open AHVRPNTSharpCutoff
open AHVRPNTFixedTailBoundaryTailRate
open AHVRPNTFixedTailPrincipalCellTail
open AHVRPNTFixedTailPrincipalErrorL1
open AHVRPNTFixedTailL1BlockIdentity
open AHVRPNTFixedResponseL1

/--
The eventual form of the fixed-abscissa tail provider.  This is all the
Cauchy argument actually needs: the start cutoff may be required to be at
least two.
-/
structure EventualFixedAbscissaTailControl {q : ℕ}
    (χ : DirichletCharacter ℂ q) : Prop where
  estimate :
    ∀ T b0 b1 C : ℝ,
      0 < T → 0 < b0 → b0 ≤ b1 → 0 ≤ C →
      (∀ X : ℕ, scaledBoundaryNorm χ T (b0 / 2) X ≤ C) →
      ∃ A : ℝ, 0 ≤ A ∧
        ∀ X Y : ℕ, 2 ≤ X → X ≤ Y →
          ∀ b : ℝ, b0 ≤ b → b ≤ b1 →
            localL1
              (fun t =>
                fixedResponse χ Y b t -
                  fixedResponse χ X b t) T
              ≤ A * tailRate b0 X

/-- The compact-height L1 norm of the principal error block is controlled by
the already-proved scalar p-series tail. -/
theorem PRINCIPAL_ERROR_BLOCK_NORM_LE_TAIL_RATE
    {q : ℕ} (χ : DirichletCharacter ℂ q)
    (T b0 b1 b : ℝ)
    (hT : 0 < T) (hb0 : 0 < b0) (hb01 : b0 ≤ b1)
    (hbL : b0 ≤ b) (hbR : b ≤ b1)
    (X Y : ℕ) (hX : 2 ≤ X) (hXY : X ≤ Y) :
    ‖principalErrorBlock χ T b (lt_of_lt_of_le hb0 hbL)
        (X - 1) (Y - X)‖ ≤
      ((2 * T) * principalCellTailCoefficient b0 b1) *
        tailRate b0 X := by
  let hb : 0 < b := lt_of_lt_of_le hb0 hbL
  have h2T : 0 ≤ 2 * T := by linarith
  have hscalar :=
    PRINCIPAL_CELL_SCALAR_TAIL_LE_TAIL_RATE
      b0 b1 b hb0 hb01 hbL hbR X Y hX hXY
  have hsumEq :
      (∑ i ∈ range (Y - X),
        b * Real.rpow
          (((X - 1 + i) + 1 : ℕ) : ℝ)
          (-b - (3 / 2 : ℝ))) =
      ∑ N ∈ Ico X Y,
        b * Real.rpow (N : ℝ)
          (-b - (3 / 2 : ℝ)) := by
    rw [sum_Ico_eq_sum_range]
    apply sum_congr rfl
    intro i hi
    congr 3
    omega
  unfold principalErrorBlock
  calc
    ‖∑ i ∈ range (Y - X),
        principalErrorL1 χ T b hb (X - 1 + i)‖
        ≤ ∑ i ∈ range (Y - X),
            ‖principalErrorL1 χ T b hb (X - 1 + i)‖ :=
      norm_sum_le _ _
    _ ≤ ∑ i ∈ range (Y - X),
          (2 * T) *
            (b * Real.rpow
              (((X - 1 + i) + 1 : ℕ) : ℝ)
              (-b - (3 / 2 : ℝ))) := by
      apply sum_le_sum
      intro i hi
      exact norm_principalErrorL1_le
        χ T b hT hb (X - 1 + i)
    _ = (2 * T) *
          (∑ i ∈ range (Y - X),
            b * Real.rpow
              (((X - 1 + i) + 1 : ℕ) : ℝ)
              (-b - (3 / 2 : ℝ))) := by
      rw [mul_sum]
    _ = (2 * T) *
          (∑ N ∈ Ico X Y,
            b * Real.rpow (N : ℝ)
              (-b - (3 / 2 : ℝ))) := by
      rw [hsumEq]
    _ ≤ (2 * T) *
          (principalCellTailCoefficient b0 b1 *
            tailRate b0 X) :=
      mul_le_mul_of_nonneg_left hscalar h2T
    _ = ((2 * T) * principalCellTailCoefficient b0 b1) *
          tailRate b0 X := by ring

/--
All arithmetic ingredients for the eventual fixed tail are now theoremic:
the critical-boundary Abel block and the principal-character cell tail.
-/
def eventualFixedTailControlNative
    {q : ℕ} (χ : DirichletCharacter ℂ q) :
    EventualFixedAbscissaTailControl χ where
  estimate := by
    intro T b0 b1 C hT hb0 hb01 hC hscaled
    let U : ℝ := uniformBoundaryAbelCoefficient b0 b1
    let P : ℝ := principalCellTailCoefficient b0 b1
    let A : ℝ := C * U + (2 * T) * P
    have hU : 0 ≤ U :=
      uniformBoundaryAbelCoefficient_nonneg b0 b1 hb0 hb01
    have hP : 0 ≤ P :=
      principalCellTailCoefficient_nonneg b0 b1 hb0 hb01
    have hA : 0 ≤ A := by
      dsimp [A]
      exact add_nonneg (mul_nonneg hC hU)
        (mul_nonneg (by linarith) hP)
    refine ⟨A, hA, ?_⟩
    intro X Y hX hXY b hbL hbR
    have hb : 0 < b := lt_of_lt_of_le hb0 hbL
    have hindex : X - 1 + (Y - X) = Y - 1 := by omega
    have hid :=
      FIXED_RESPONSE_L1_BLOCK_IDENTITY
        χ T b hb (X - 1) (Y - X)
    rw [hindex] at hid
    have hboundary :=
      BOUNDARY_ABEL_BLOCK_NORM_LE_TAIL_RATE
        χ T b0 b1 C hb0 hb01 hC hscaled
        X Y (by omega) hXY b hbL hbR
    have hprincipal :=
      PRINCIPAL_ERROR_BLOCK_NORM_LE_TAIL_RATE
        χ T b0 b1 b hT hb0 hb01 hbL hbR
        X Y hX hXY
    have hnorm :
        ‖fixedResponseL1 χ T b hb (Y - 1) -
            fixedResponseL1 χ T b hb (X - 1)‖
          ≤ A * tailRate b0 X := by
      rw [hid]
      calc
        ‖-boundaryAbelBlock χ T b (X - 1) (Y - X) +
            principalErrorBlock χ T b hb (X - 1) (Y - X)‖
            ≤
          ‖boundaryAbelBlock χ T b (X - 1) (Y - X)‖ +
            ‖principalErrorBlock χ T b hb (X - 1) (Y - X)‖ := by
              simpa only [norm_neg] using
                norm_add_le
                  (-boundaryAbelBlock χ T b (X - 1) (Y - X))
                  (principalErrorBlock χ T b hb (X - 1) (Y - X))
        _ ≤
          (C * U) * tailRate b0 X +
            ((2 * T) * P) * tailRate b0 X :=
          add_le_add hboundary hprincipal
        _ = A * tailRate b0 X := by
          dsimp [A]
          ring
    have hlocal :=
      norm_fixedResponseL1_sub
        χ T b hb (Y - 1) (X - 1)
    have hY : (Y - 1) + 1 = Y := by omega
    have hX' : (X - 1) + 1 = X := by omega
    rw [hlocal, hY, hX'] at hnorm
    exact hnorm

/--
The existing Cauchy receiver only needs eventual fixed-tail control.  We choose
the Cauchy start index at least two and reuse the frozen tailRate convergence.
-/
theorem SUBPOLYNOMIAL_SUM_TO_FIXED_ABSCISSA_CAUCHY_EVENTUAL
    {q : ℕ} (χ : DirichletCharacter ℂ q)
    (P : EventualFixedAbscissaTailControl χ)
    (h : SubpolynomialCancellation χ) :
    FixedAbscissaCauchy χ := by
  intro T b0 b1 hT hb0 hb1 ε hε
  obtain ⟨C, hC, hc⟩ :=
    h T hT (b0 / 2) (by linarith)
  obtain ⟨A, hA, hest⟩ :=
    P.estimate T b0 b1 C hT hb0 hb1 hC hc
  have ht :
      Tendsto (fun X : ℕ => A * tailRate b0 X)
        atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tailRate_tendsto_zero b0 hb0).const_mul A
  have hev :
      ∀ᶠ X : ℕ in atTop, A * tailRate b0 X < ε :=
    ht.eventually (gt_mem_nhds hε)
  obtain ⟨N, hN⟩ := eventually_atTop.1 hev
  refine ⟨max 2 N, ?_⟩
  intro X Y hX hXY b hbL hbR
  have hX2 : 2 ≤ X := le_trans (le_max_left 2 N) hX
  have hXN : N ≤ X := le_trans (le_max_right 2 N) hX
  exact
    (hest X Y hX2 hXY b hbL hbR).trans
      (le_of_lt (hN X hXN))

/-- The fixed-tail step is therefore fully theoremic for the Cauchy route. -/
theorem SUBPOLYNOMIAL_SUM_TO_FIXED_ABSCISSA_CAUCHY_NATIVE
    {q : ℕ} (χ : DirichletCharacter ℂ q)
    (h : SubpolynomialCancellation χ) :
    FixedAbscissaCauchy χ :=
  SUBPOLYNOMIAL_SUM_TO_FIXED_ABSCISSA_CAUCHY_EVENTUAL
    χ (eventualFixedTailControlNative χ) h

/--
After native LocalDuality and native eventual FixedTail, the remaining GRH
frontier consists only of MovingAbel and HarmonicAnalyticLift.
-/
structure TwoAnalyticClosure where
  movingAbel :
    ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
      χ.IsPrimitive → MovingAbelControl χ
  harmonicLift :
    ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
      χ.IsPrimitive → HarmonicAnalyticLift χ

/-- Exact two-target proposition after theoremic local duality and eventual
fixed-tail closure. -/
def TwoAnalyticTargets : Prop :=
  AHVRPNTOnlyAxiomAssembly.MovingAbelTarget ∧
  AHVRPNTOnlyAxiomAssembly.HarmonicLiftTarget

def twoAnalyticClosureOfTargets
    (h : TwoAnalyticTargets) :
    TwoAnalyticClosure where
  movingAbel := h.1
  harmonicLift := h.2

/--
AHVRPNT plus only MovingAbel and HarmonicAnalyticLift yields primitive
Dirichlet GRH.  FixedTail is discharged by the native eventual theorem and
the completion/reflection layer is supplied by the unconditional completion
bridge.
-/
theorem AHVRPNT_AXIOM_TO_PRIMITIVE_DIRICHLET_GRH_OF_TWO_ANALYTIC
    (A : TwoAnalyticClosure) :
    PoissonLelong.PrimitiveDirichletGRH := by
  apply AHVRPNTOnlyGRHCore.RIGHT_ZERO_EXCLUSION_TO_PRIMITIVE_DIRICHLET_GRH
    AHVRPNTOnlyCompletionBridgeClosure.primitiveCompletionBridge
  intro q _ χ hχ
  have hL1 :=
    AHVRPNT_TO_LOCAL_L1_BOUNDEDNESS
      χ
      (ahvrpntUnconditional q χ hχ)
      (fun T hT =>
        AHVRPNTSharpCutoffDuality.actualLocalDualityProvider χ T)
  have hsub :=
    MOVING_ABSCISSA_CANCELLATION_TRANSFER
      χ (A.movingAbel q χ hχ) hL1
  have hCauchy :=
    SUBPOLYNOMIAL_SUM_TO_FIXED_ABSCISSA_CAUCHY_NATIVE χ hsub
  obtain ⟨H⟩ := (A.harmonicLift q χ hχ) hCauchy
  exact
    HARMONIC_EXTENSION_TO_ZERO_EXCLUSION
      (completion χ) H.extension
      (completion_differentiable χ)
      (AHVRPNTOnlyCompletionBridgeClosure.completion_two_ne_zero χ)
      H.analytic H.euler_identity

theorem TWO_TARGETS_IMPLY_PRIMITIVE_DIRICHLET_GRH
    (h : TwoAnalyticTargets) :
    PoissonLelong.PrimitiveDirichletGRH :=
  AHVRPNT_AXIOM_TO_PRIMITIVE_DIRICHLET_GRH_OF_TWO_ANALYTIC
    (twoAnalyticClosureOfTargets h)

#print axioms PRINCIPAL_ERROR_BLOCK_NORM_LE_TAIL_RATE
#print axioms eventualFixedTailControlNative
#print axioms SUBPOLYNOMIAL_SUM_TO_FIXED_ABSCISSA_CAUCHY_NATIVE
#print axioms AHVRPNT_AXIOM_TO_PRIMITIVE_DIRICHLET_GRH_OF_TWO_ANALYTIC
#print axioms TWO_TARGETS_IMPLY_PRIMITIVE_DIRICHLET_GRH

end AHVRPNTEventualFixedTailClosure
end LanglandsAssembly
