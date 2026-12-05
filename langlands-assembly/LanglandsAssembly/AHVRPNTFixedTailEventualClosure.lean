import LanglandsAssembly.AHVRPNTFixedTailBoundaryBlockBound
import LanglandsAssembly.AHVRPNTFixedTailPrincipalErrorBlockBound

set_option autoImplicit false
noncomputable section

open Filter MeasureTheory Set

namespace LanglandsAssembly
namespace AHVRPNTFixedTailEventualClosure

open AHVRPNTSharpCutoff
open AHVRPNTFixedResponseL1
open AHVRPNTFixedTailBoundaryBlockBound
open AHVRPNTFixedTailPrincipalErrorBlockBound
open AHVRPNTFixedTailL1BlockIdentity

/-!
# Eventual fixed-tail closure

The original FixedAbscissaTailControl asked for its tail inequality for every
cutoff X, including X=0.  That strength is not used by the Cauchy argument:
FixedAbscissaCauchy itself is eventual in X.

For the principal character, X=0 also places the continuous pole-subtraction
integral across the origin, exactly where the s=1 normalization can become
singular.  The mathematically natural tail statement is therefore eventual.

The corrected interface below allows a finite threshold N.  The explicit L1
boundary Abel bound and the principal-cell error bound construct it with N=1.
It is then sufficient, without loss, for the existing Cauchy conclusion.

No selected arithmetic or RH-level input is introduced.
-/

/-- Natural eventual version of the fixed-abscissa tail estimate. -/
structure EventualFixedAbscissaTailControl
    {q : ℕ} (χ : DirichletCharacter ℂ q) : Prop where
  estimate :
    ∀ T b0 b1 C : ℝ,
      0 < T → 0 < b0 → b0 ≤ b1 → 0 ≤ C →
      (∀ X : ℕ,
        scaledBoundaryNorm χ T (b0 / 2) X ≤ C) →
      ∃ N : ℕ, ∃ A : ℝ, 0 ≤ A ∧
        ∀ X Y : ℕ, N ≤ X → X ≤ Y →
          ∀ b : ℝ, b0 ≤ b → b ≤ b1 →
            localL1
              (fun t =>
                fixedResponse χ Y b t -
                  fixedResponse χ X b t) T
              ≤ A * tailRate b0 X

/-- Eventual fixed-tail control is exactly what the Cauchy proof consumes. -/
theorem SUBPOLYNOMIAL_SUM_TO_FIXED_ABSCISSA_CAUCHY_EVENTUAL
    {q : ℕ} (χ : DirichletCharacter ℂ q)
    (P : EventualFixedAbscissaTailControl χ)
    (h : SubpolynomialCancellation χ) :
    FixedAbscissaCauchy χ := by
  intro T b0 b1 hT hb0 hb1 ε hε
  obtain ⟨C, hC, hc⟩ :=
    h T hT (b0 / 2) (by linarith)
  obtain ⟨N0, A, hA, hest⟩ :=
    P.estimate T b0 b1 C hT hb0 hb1 hC hc
  have ht :
      Tendsto (fun X : ℕ => A * tailRate b0 X)
        atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tailRate_tendsto_zero b0 hb0).const_mul A
  have hev :
      ∀ᶠ X : ℕ in atTop,
        A * tailRate b0 X < ε :=
    ht.eventually (gt_mem_nhds hε)
  obtain ⟨N1, hN1⟩ := eventually_atTop.1 hev
  refine ⟨max N0 N1, ?_⟩
  intro X Y hX hXY b hbL hbR
  have hX0 : N0 ≤ X :=
    le_trans (le_max_left _ _) hX
  have hX1 : N1 ≤ X :=
    le_trans (le_max_right _ _) hX
  exact
    (hest X Y hX0 hXY b hbL hbR).trans
      (le_of_lt (hN1 X hX1))

/-- Explicit native eventual fixed-tail provider. -/
def nativeEventualFixedAbscissaTailControl
    {q : ℕ} (χ : DirichletCharacter ℂ q) :
    EventualFixedAbscissaTailControl χ where
  estimate := by
    intro T b0 b1 C hT hb0 hb01 hC hscaled
    let Kb : ℝ :=
      3 * Real.rpow 2 (b0 / 2) + 2
    let Ke : ℝ :=
      6 * T * b1 * Real.rpow 2 (b0 / 2)
    let A : ℝ := C * Kb + Ke
    have hb1 : 0 < b1 := hb0.trans_le hb01
    have hKb : 0 ≤ Kb := by
      dsimp [Kb]
      have hp : 0 ≤ Real.rpow 2 (b0 / 2) :=
        Real.rpow_nonneg (by norm_num) _
      linarith
    have hKe : 0 ≤ Ke := by
      dsimp [Ke]
      positivity
    have hA : 0 ≤ A := by
      dsimp [A]
      exact add_nonneg (mul_nonneg hC hKb) hKe
    refine ⟨1, A, hA, ?_⟩
    intro X Y hX hXY b hbL hbR
    have hb : 0 < b := hb0.trans_le hbL
    let m : ℕ := X - 1
    let N : ℕ := Y - X
    have hm1 : m + 1 = X := by
      dsimp [m]
      omega
    have hmN : m + N = Y - 1 := by
      dsimp [m, N]
      omega
    have hY1 : Y - 1 + 1 = Y := by omega
    have hBlock :=
      FIXED_RESPONSE_L1_BLOCK_IDENTITY
        χ T b hb m N
    have hNorm :
        ‖fixedResponseL1 χ T b hb (Y - 1) -
            fixedResponseL1 χ T b hb (X - 1)‖ ≤
          ‖boundaryAbelBlock χ T b m N‖ +
            ‖principalErrorBlock χ T b hb m N‖ := by
      have hEq :
          fixedResponseL1 χ T b hb (Y - 1) -
              fixedResponseL1 χ T b hb (X - 1) =
            -boundaryAbelBlock χ T b m N +
              principalErrorBlock χ T b hb m N := by
        simpa [m, N, hmN] using hBlock
      rw [hEq]
      exact
        (norm_add_le
          (-boundaryAbelBlock χ T b m N)
          (principalErrorBlock χ T b hb m N)).trans
          (by simp)
    have hBoundary :=
      BOUNDARY_ABEL_BLOCK_FIXED_TAIL_BOUND
        χ T b0 C hb0 hC hscaled b hbL m N
    have hError :=
      PRINCIPAL_ERROR_BLOCK_FIXED_TAIL_BOUND
        χ T b0 b1 hT hb0 hb01 b hbL hbR m N
    have hTotal :
        ‖fixedResponseL1 χ T b hb (Y - 1) -
            fixedResponseL1 χ T b hb (X - 1)‖ ≤
          A * tailRate b0 X := by
      calc
        _ ≤ ‖boundaryAbelBlock χ T b m N‖ +
              ‖principalErrorBlock χ T b hb m N‖ :=
          hNorm
        _ ≤ C * Kb * tailRate b0 (m + 1) +
              Ke * tailRate b0 (m + 1) := by
          exact add_le_add
            (by simpa [Kb] using hBoundary)
            (by simpa [Ke] using hError)
        _ = A * tailRate b0 X := by
          rw [hm1]
          dsimp [A]
          ring
    have hLocal :=
      norm_fixedResponseL1_sub
        χ T b hb (Y - 1) (X - 1)
    rw [hY1, hm1] at hLocal
    rw [← hLocal]
    exact hTotal

/-- Public theorem: fixed-tail Cauchy control is now theoremically available
from subpolynomial boundary cancellation, with no FixedTailTarget premise. -/
theorem SUBPOLYNOMIAL_SUM_TO_FIXED_ABSCISSA_CAUCHY_NATIVE
    {q : ℕ} (χ : DirichletCharacter ℂ q)
    (h : SubpolynomialCancellation χ) :
    FixedAbscissaCauchy χ :=
  SUBPOLYNOMIAL_SUM_TO_FIXED_ABSCISSA_CAUCHY_EVENTUAL
    χ (nativeEventualFixedAbscissaTailControl χ) h

end AHVRPNTFixedTailEventualClosure
end LanglandsAssembly
