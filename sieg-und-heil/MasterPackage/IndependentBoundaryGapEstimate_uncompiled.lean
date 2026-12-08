import LanglandsAssembly.AHVRPNTFixedTailArithmeticIdentity
import LanglandsAssembly.AHVRPNTFixedTailBoundaryL1
import LanglandsAssembly.AHVRPNTMovingAbelDiscreteReadoutClosure
import Mathlib.Analysis.SpecialFunctions.Log.RpowTendsto

set_option autoImplicit false
noncomputable section

open Filter MeasureTheory Set
open scoped Topology BigOperators

namespace MasterPackage.IndependentBoundaryGapEstimate

open LanglandsAssembly AHVRPNTSharpCutoff
open AHVRPNTFixedTailArithmeticIdentity

/-!
SOURCE PREPARED / UNCOMPILED. No new axiom.
Elementary boundary increment estimates for the LITERAL corrected prime
sum, at the critical line. The estimate uses the Mangoldt bound, the
Dirichlet character norm, and the principal unit-cell integral. There is
no hypothesis about horizontal derivatives or moving-width responses.
-/

theorem twistCoeff_norm_le_log {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (n : ℕ) :
    ‖twistCoeff χ n‖ ≤ Real.log (n : ℝ) := by
  unfold twistCoeff
  rw [norm_mul, Complex.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
  exact ((mul_le_mul_of_nonneg_right (DirichletCharacter.norm_le_one χ (n : ZMod q))
    ArithmeticFunction.vonMangoldt_nonneg).trans (by simpa only [one_mul] using
      ArithmeticFunction.vonMangoldt_le_log))

theorem criticalPoint_real (t : ℝ) : (criticalPoint t).re = 1/2 := by
  simp [criticalPoint, Complex.mul_re]

theorem critical_term_norm_le {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (n : ℕ) (hn : 0 < n) (t : ℝ) :
    ‖LSeries.term (twistCoeff χ) (criticalPoint t) n‖ ≤
      Real.log (n : ℝ) / Real.sqrt (n : ℝ) := by
  rw [LSeries.norm_term_eq, if_neg hn.ne', criticalPoint_real, ← Real.sqrt_eq_rpow]
  exact div_le_div_of_nonneg_right (twistCoeff_norm_le_log χ n)
    (Real.sqrt_nonneg _)

/-- The principal subtraction contributes at most one inverse square root
on a unit cell, uniformly over the height t. -/
theorem critical_principal_cell_norm_le (N : ℕ) (hN : 1 ≤ N) (t : ℝ) :
    ‖∫ u in (N : ℝ)..((N+1 : ℕ) : ℝ), (u : ℂ)^(-criticalPoint t)‖ ≤
      (Real.sqrt (N : ℝ))⁻¹ := by
  have hn : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hNN : (N : ℝ) ≤ ((N+1 : ℕ) : ℝ) := by norm_num
  have hpoint : ∀ u ∈ Set.uIoc (N : ℝ) ((N+1 : ℕ) : ℝ),
      ‖(u : ℂ)^(-criticalPoint t)‖ ≤ (Real.sqrt (N : ℝ))⁻¹ := by
    intro u hu
    rw [Set.uIoc_of_le hNN] at hu
    have hu0 : 0 < u := hn.trans hu.1
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hu0, Complex.neg_re, criticalPoint_real]
    have hpow := Real.rpow_le_rpow_of_nonpos hn hu.1.le
      (by norm_num : -(1/2 : ℝ) ≤ 0)
    rw [Real.rpow_neg hn.le, ← Real.sqrt_eq_rpow] at hpow
    exact hpow
  have hh := intervalIntegral.norm_integral_le_of_norm_le_const hpoint
  convert hh using 1 <;> push_cast <;> ring_nf <;> norm_num

def boundaryStepBound (N : ℕ) : ℝ :=
  (Real.log ((N+1 : ℕ) : ℝ)+1) / Real.sqrt (N : ℝ)

theorem boundaryStepBound_nonneg (N : ℕ) (hN : 1 ≤ N) :
    0 ≤ boundaryStepBound N := by
  unfold boundaryStepBound
  have hlog : 0 ≤ Real.log ((N+1 : ℕ) : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (show 1 ≤ N+1 by omega))
  positivity

theorem LITERAL_BOUNDARY_INCREMENT_BOUND {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (N : ℕ) (hN : 1 ≤ N) (t : ℝ) :
    |boundarySum χ (N+1) t-boundarySum χ N t| ≤ boundaryStepBound N := by
  have hn : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hs : Real.sqrt (N : ℝ) ≤ Real.sqrt ((N+1 : ℕ) : ℝ) :=
    Real.sqrt_le_sqrt (by exact_mod_cast Nat.le_succ N)
  have hl : 0 ≤ Real.log ((N+1 : ℕ) : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (show 1 ≤ N+1 by omega))
  have ht := (critical_term_norm_le χ (N+1) (by omega) t).trans
    (div_le_div_of_nonneg_left hl (Real.sqrt_pos.2 hn) hs)
  rw [boundarySum_succ_sub, correctedIncrement_eq_term_sub_cell χ N hN]
  apply (Complex.abs_re_le_norm _).trans
  apply (norm_sub_le _ _).trans
  have hcell :
      ‖(if q = 1 then ∫ u in (N : ℝ)..((N+1 : ℕ) : ℝ),
        (u : ℂ)^(-criticalPoint t) else 0)‖ ≤ (Real.sqrt (N : ℝ))⁻¹ := by
    split_ifs
    · exact critical_principal_cell_norm_le N hN t
    · rw [norm_zero]
      exact inv_nonneg.mpr (Real.sqrt_nonneg _)
  unfold boundaryStepBound
  calc
    _ ≤ Real.log ((N+1 : ℕ) : ℝ)/Real.sqrt (N : ℝ) +
          (Real.sqrt (N : ℝ))⁻¹ := add_le_add ht hcell
    _ = _ := by rw [add_div,one_div]

/-- Every step of a finite block [A,X] is bounded by the same
positive scalar with its left endpoint in the denominator. -/
theorem boundaryStepBound_le_block (A X n : ℕ)
    (hA : 1 ≤ A) (han : A ≤ n) (hnX : n+1 ≤ X+1) :
    boundaryStepBound n ≤
      (Real.log ((X+1 : ℕ) : ℝ)+1)/Real.sqrt (A : ℝ) := by
  have ha : 0 < (A : ℝ) := by exact_mod_cast (show 0 < A by omega)
  have hs := Real.sqrt_le_sqrt (show (A : ℝ) ≤ (n : ℝ) by exact_mod_cast han)
  have hlog := Real.log_le_log (show 0 < ((n+1 : ℕ) : ℝ) by positivity)
    (show ((n+1 : ℕ) : ℝ) ≤ ((X+1 : ℕ) : ℝ) by exact_mod_cast hnX)
  have hl : 0 ≤ Real.log ((n+1 : ℕ) : ℝ)+1 := by
    have h := Real.log_nonneg (show (1 : ℝ) ≤ ((n+1 : ℕ) : ℝ) by
      exact_mod_cast (show 1 ≤ n+1 by omega))
    linarith
  unfold boundaryStepBound
  exact (div_le_div_of_nonneg_left hl (Real.sqrt_pos.2 ha) hs).trans
    (div_le_div_of_nonneg_right (by linarith) (Real.sqrt_nonneg _))

theorem LITERAL_BOUNDARY_BLOCK_BOUND {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (A X : ℕ) (hA : 1 ≤ A) (hAX : A ≤ X) (t : ℝ) :
    |boundarySum χ X t-boundarySum χ A t| ≤
      ((X : ℝ)-(A : ℝ)) *
        ((Real.log ((X+1 : ℕ) : ℝ)+1)/Real.sqrt (A : ℝ)) := by
  let C := (Real.log ((X+1 : ℕ) : ℝ)+1)/Real.sqrt (A : ℝ)
  have hh : ∀ k : ℕ, A+k ≤ X →
      |boundarySum χ (A+k) t-boundarySum χ A t| ≤ (k : ℝ)*C := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      intro hk
      have hk' : A+k ≤ X := by omega
      have hstep := (LITERAL_BOUNDARY_INCREMENT_BOUND χ (A+k) (by omega) t).trans
        (boundaryStepBound_le_block A X (A+k) hA (by omega) (by omega))
      have ht := abs_add_le (boundarySum χ (A+k+1) t-boundarySum χ (A+k) t)
        (boundarySum χ (A+k) t-boundarySum χ A t)
      rw [show (boundarySum χ (A+k+1) t-boundarySum χ (A+k) t) +
        (boundarySum χ (A+k) t-boundarySum χ A t) =
        boundarySum χ (A+k+1) t-boundarySum χ A t by ring] at ht
      rw [Nat.add_succ,Nat.cast_succ]
      change |boundarySum χ (A+k+1) t-boundarySum χ A t| ≤ ((k : ℝ)+1)*C
      exact ht.trans (by
        change |boundarySum χ (A+k+1) t-boundarySum χ (A+k) t| ≤ C at hstep
        have he := ih hk'
      linarith only [hstep,he])
  have ht := hh (X-A) (by omega)
  rw [show A+(X-A) = X by omega,Nat.cast_sub hAX] at ht
  exact ht

/-- Literal compact-height L1 estimate, requiring no RH input. -/
theorem LITERAL_BOUNDARY_L1_GAP_BOUND {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (T : ℝ) (hT : 0 < T)
    (A X : ℕ) (hA : 1 ≤ A) (hAX : A ≤ X) :
    localL1 (boundarySum χ X) T ≤ localL1 (boundarySum χ A) T +
      (2*T)*(((X : ℝ)-(A : ℝ)) *
        ((Real.log ((X+1 : ℕ) : ℝ)+1)/Real.sqrt (A : ℝ))) := by
  let K := ((X : ℝ)-(A : ℝ)) *
    ((Real.log ((X+1 : ℕ) : ℝ)+1)/Real.sqrt (A : ℝ))
  have hiX := (AHVRPNTFixedTailBoundaryL1.boundarySum_integrableOn_Icc
    χ T X (hA.trans hAX)).abs
  have hiA := (AHVRPNTFixedTailBoundaryL1.boundarySum_integrableOn_Icc χ T A hA).abs
  have hmono : (∫ t in Icc (-T) T, |boundarySum χ X t|) ≤
      ∫ t in Icc (-T) T, (|boundarySum χ A t|+K) := by
    apply integral_mono hiX (hiA.add (integrable_const K))
    intro t
    have ht := abs_add_le (boundarySum χ X t-boundarySum χ A t) (boundarySum χ A t)
    rw [sub_add_cancel] at ht
    have hb := LITERAL_BOUNDARY_BLOCK_BOUND χ A X hA hAX t
    change |boundarySum χ X t-boundarySum χ A t| ≤ K at hb
    linarith only [ht,hb]
  unfold localL1
  calc
    _ ≤ _ := hmono
    _ = (∫ t in Icc (-T) T, |boundarySum χ A t|) + (2*T)*K := by
      rw [integral_add hiA (integrable_const K)]
      have hI : -T ≤ T := by linarith
      simp only [integral_const,MeasurableSet.univ,measureReal_restrict_apply,
        univ_inter,Real.volume_real_Icc_of_le hI,smul_eq_mul]
      ring
    _ = _ := rfl

#print axioms LITERAL_BOUNDARY_INCREMENT_BOUND
#print axioms LITERAL_BOUNDARY_BLOCK_BOUND
#print axioms LITERAL_BOUNDARY_L1_GAP_BOUND

end MasterPackage.IndependentBoundaryGapEstimate
