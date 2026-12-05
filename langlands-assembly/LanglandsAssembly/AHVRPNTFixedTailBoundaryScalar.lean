import LanglandsAssembly.AHVRPNTFixedTailBoundaryAbelBound

set_option autoImplicit false
noncomputable section

open scoped BigOperators

namespace LanglandsAssembly
namespace AHVRPNTFixedTailBoundaryScalar

open AHVRPNTFixedTailBanachAbel
open AHVRPNTFixedTailKernel
open AHVRPNTFixedTailBoundaryL1
open AHVRPNTFixedTailBoundaryAbelIdentity
open AHVRPNTFixedTailBoundaryAbelBound

open Finset

/-!
# Scalar simplification for the AHVRPNT boundary Abel estimate

The Banach-valued part is already finished. This module proves the four real
identities/inequalities needed to reduce its raw scalar right-hand side to the
single start power (m+2)^(a-b).
-/

/-- Boundary weight times matching growth is exactly the start power. -/
theorem boundaryWeight_mul_growth
    (a b : ℝ) (n : ℕ) :
    boundaryWeight b n * boundaryGrowth a n =
      Real.rpow ((n + 2 : ℕ) : ℝ) (a - b) := by
  unfold boundaryWeight powerWeight boundaryGrowth
  have hx : 0 < ((n + 2 : ℕ) : ℝ) := by positivity
  rw [← Real.rpow_add hx]
  congr 1
  ring

/-- The variable-growth part of each Abel difference is exactly fixedTailKernel. -/
theorem fixedTailStep_mul_growth
    (a b : ℝ) (n : ℕ) :
    fixedTailStep b ((n + 2 : ℕ) : ℝ) *
        boundaryGrowth a (n + 1) =
      fixedTailKernel a b ((n + 2 : ℕ) : ℝ) := by
  unfold fixedTailKernel fixedTailStep boundaryGrowth
  push_cast
  ring

/-- The variable-growth scalar kernel telescopes with the exact coefficient
already proved in AHVRPNTFixedTailKernel. -/
theorem BOUNDARY_KERNEL_SUM_LE_START
    (a b : ℝ) (ha : 0 ≤ a) (hb : 0 < b) (hab : a < b)
    (m N : ℕ) :
    (∑ i ∈ range N,
      fixedTailStep b ((m + i + 2 : ℕ) : ℝ) *
        boundaryGrowth a (m + i + 1)) ≤
      fixedTailCoefficient a b *
        Real.rpow ((m + 2 : ℕ) : ℝ) (a - b) := by
  have hk :=
    FIXED_TAIL_KERNEL_SUM_LE_START
      a b (((m + 2 : ℕ) : ℝ)) ha hb hab (by positivity) N
  calc
    (∑ i ∈ range N,
      fixedTailStep b ((m + i + 2 : ℕ) : ℝ) *
        boundaryGrowth a (m + i + 1))
        =
      ∑ i ∈ range N,
        fixedTailKernel a b
          ((((m + 2 : ℕ) : ℝ) + i)) := by
            apply sum_congr rfl
            intro i hi
            rw [fixedTailStep_mul_growth]
            congr 2
            push_cast
            ring
    _ ≤
      fixedTailCoefficient a b *
        Real.rpow ((m + 2 : ℕ) : ℝ) (a - b) := hk

/-- Sum of positive consecutive weight drops is at most the initial weight. -/
theorem BOUNDARY_STEP_SUM_LE_START
    (b : ℝ) (hb : 0 ≤ b)
    (m N : ℕ) :
    (∑ i ∈ range N,
      fixedTailStep b ((m + i + 2 : ℕ) : ℝ)) ≤
      boundaryWeight b m := by
  have htel :
      (∑ i ∈ range N,
        fixedTailStep b ((m + i + 2 : ℕ) : ℝ)) =
        boundaryWeight b m - boundaryWeight b (m + N) := by
    calc
      (∑ i ∈ range N,
        fixedTailStep b ((m + i + 2 : ℕ) : ℝ))
          =
        ∑ i ∈ range N,
          (boundaryWeight b (m + i) -
            boundaryWeight b (m + i + 1)) := by
              apply sum_congr rfl
              intro i hi
              exact (boundaryWeight_sub_succ b (m + i)).symm
      _ =
        -(∑ i ∈ range N,
          (boundaryWeight b (m + i + 1) -
            boundaryWeight b (m + i))) := by
              rw [← sum_neg_distrib]
              apply sum_congr rfl
              intro i hi
              ring
      _ =
        -(boundaryWeight b (m + N) - boundaryWeight b m) := by
              rw [sum_range_sub (fun i => boundaryWeight b (m + i)) N]
      _ = boundaryWeight b m - boundaryWeight b (m + N) := by ring
  rw [htel]
  exact sub_le_self _ (powerWeight_nonneg b _)

/-- Boundary weights are antitone for nonnegative b. -/
theorem boundaryWeight_antitone
    (b : ℝ) (hb : 0 ≤ b) :
    Antitone (boundaryWeight b) := by
  intro m n hmn
  unfold boundaryWeight
  exact powerWeight_antitone b hb (Nat.add_le_add_right hmn 1)

/-- The terminal endpoint product is controlled by the same start power, with
only the harmless factor 2^a. -/
theorem TERMINAL_WEIGHT_GROWTH_LE_START
    (a b : ℝ) (ha : 0 ≤ a) (hab : a < b)
    (m N : ℕ) (hN : 0 < N) :
    boundaryWeight b (m + (N - 1)) *
        boundaryGrowth a (m + N) ≤
      Real.rpow 2 a *
        Real.rpow ((m + 2 : ℕ) : ℝ) (a - b) := by
  have hNm : m + (N - 1) + 2 = m + N + 1 := by omega
  unfold boundaryWeight powerWeight boundaryGrowth
  rw [hNm]
  let x : ℝ := ((m + 2 : ℕ) : ℝ)
  let y : ℝ := ((m + N + 1 : ℕ) : ℝ)
  have hx : 0 < x := by dsimp [x]; positivity
  have hy : 0 < y := by dsimp [y]; positivity
  have hxy : x ≤ y := by
    dsimp [x, y]
    exact_mod_cast (show m + 2 ≤ m + N + 1 by omega)
  have hyplus :
      ((m + N + 2 : ℕ) : ℝ) ≤ 2 * y := by
    dsimp [y]
    push_cast
    nlinarith
  have hpow :
      Real.rpow ((m + N + 2 : ℕ) : ℝ) a ≤
        Real.rpow 2 a * Real.rpow y a := by
    have h :=
      Real.rpow_le_rpow
        (by positivity : 0 ≤ ((m + N + 2 : ℕ) : ℝ))
        hyplus ha
    rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hy.le] at h
    exact h
  have hprod :
      Real.rpow y (-b) *
          Real.rpow ((m + N + 2 : ℕ) : ℝ) a ≤
        Real.rpow 2 a * Real.rpow y (a - b) := by
    calc
      Real.rpow y (-b) *
          Real.rpow ((m + N + 2 : ℕ) : ℝ) a
          ≤ Real.rpow y (-b) *
              (Real.rpow 2 a * Real.rpow y a) :=
            mul_le_mul_of_nonneg_left hpow
              (Real.rpow_nonneg hy.le _)
      _ = Real.rpow 2 a *
            (Real.rpow y (-b) * Real.rpow y a) := by ring
      _ = Real.rpow 2 a * Real.rpow y (a - b) := by
            rw [← Real.rpow_add hy]
            congr 2
            ring
  have hexp : a - b ≤ 0 := by linarith
  have hdecay :
      Real.rpow y (a - b) ≤ Real.rpow x (a - b) :=
    Real.rpow_le_rpow_of_nonpos hx hxy hexp
  calc
    Real.rpow y (-b) *
        Real.rpow ((m + N + 2 : ℕ) : ℝ) a
        ≤ Real.rpow 2 a * Real.rpow y (a - b) := hprod
    _ ≤ Real.rpow 2 a * Real.rpow x (a - b) :=
      mul_le_mul_of_nonneg_left hdecay
        (Real.rpow_nonneg (by norm_num) _)
    _ = _ := by rfl

end AHVRPNTFixedTailBoundaryScalar
end LanglandsAssembly
