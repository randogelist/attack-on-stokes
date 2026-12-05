import LanglandsAssembly.AHVRPNTFixedTailBoundaryScalar

set_option autoImplicit false
noncomputable section

open scoped BigOperators

namespace LanglandsAssembly
namespace AHVRPNTFixedTailBoundaryDecay

open AHVRPNTFixedTailBanachAbel
open AHVRPNTFixedTailKernel
open AHVRPNTFixedTailBoundaryL1
open AHVRPNTFixedTailBoundaryAbelIdentity
open AHVRPNTFixedTailBoundaryAbelBound
open AHVRPNTFixedTailBoundaryScalar

open Finset

/-!
# Start-power decay for the AHVRPNT boundary Abel block

The exact L1 Abel identity, polynomial boundary envelope, and telescoping scalar
kernel are combined here.  The resulting finite boundary block is uniformly
bounded in its terminal cutoff by one start power.

This is the main arithmetic-boundary estimate needed by FixedTailTarget.  The
principal-character cell errors remain a separate already-bounded summable
correction.
-/

def boundaryAbelCoefficient (a b : ℝ) : ℝ :=
  Real.rpow 2 a + 2 + fixedTailCoefficient a b

theorem boundaryAbelCoefficient_nonneg
    (a b : ℝ) (ha : 0 ≤ a) (hb : 0 < b) (hab : a < b) :
    0 ≤ boundaryAbelCoefficient a b := by
  unfold boundaryAbelCoefficient
  have hc := fixedTailCoefficient_nonneg a b ha hb.le hab
  positivity

theorem BOUNDARY_ABEL_BLOCK_NORM_LE_START_POWER
    {q : ℕ} (χ : DirichletCharacter ℂ q)
    (T a b C : ℝ)
    (ha : 0 ≤ a) (hb : 0 < b) (hab : a < b) (hC : 0 ≤ C)
    (hscaled :
      ∀ X : ℕ, scaledBoundaryNorm χ T a X ≤ C)
    (m N : ℕ) :
    ‖boundaryAbelBlock χ T b m N‖ ≤
      C * boundaryAbelCoefficient a b *
        Real.rpow ((m + 2 : ℕ) : ℝ) (a - b) := by
  by_cases hN : N = 0
  · subst N
    have hc := boundaryAbelCoefficient_nonneg a b ha hb hab
    have hp :
        0 ≤ Real.rpow ((m + 2 : ℕ) : ℝ) (a - b) :=
      Real.rpow_nonneg (Nat.cast_nonneg _) _
    simpa [boundaryAbelBlock, weightedIncrementBlock] using
      mul_nonneg (mul_nonneg hC hc) hp
  have hNpos : 0 < N := Nat.pos_of_ne_zero hN
  let S : ℝ := Real.rpow ((m + 2 : ℕ) : ℝ) (a - b)
  have hS : 0 ≤ S := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hendVar :
      boundaryWeight b (m + (N - 1)) *
          boundaryGrowth a (m + N) ≤
        Real.rpow 2 a * S := by
    simpa [S] using
      TERMINAL_WEIGHT_GROWTH_LE_START a b ha hab m N hNpos
  have hweight :
      boundaryWeight b (m + (N - 1)) ≤ boundaryWeight b m := by
    apply boundaryWeight_antitone b hb.le
    omega
  have hendStart :
      boundaryWeight b (m + (N - 1)) *
          boundaryGrowth a m ≤ S := by
    calc
      _ ≤ boundaryWeight b m * boundaryGrowth a m :=
        mul_le_mul_of_nonneg_right hweight
          (boundaryGrowth_nonneg a m)
      _ = S := by
        simpa [S] using boundaryWeight_mul_growth a b m
  have hendpoint :
      boundaryWeight b (m + (N - 1)) *
        (C * boundaryGrowth a (m + N) +
          C * boundaryGrowth a m) ≤
      C * (Real.rpow 2 a + 1) * S := by
    calc
      _ = C *
          (boundaryWeight b (m + (N - 1)) *
              boundaryGrowth a (m + N) +
            boundaryWeight b (m + (N - 1)) *
              boundaryGrowth a m) := by ring
      _ ≤ C * (Real.rpow 2 a * S + S) :=
        mul_le_mul_of_nonneg_left
          (add_le_add hendVar hendStart) hC
      _ = C * (Real.rpow 2 a + 1) * S := by ring
  have hkernel :
      (∑ i ∈ range (N - 1),
        fixedTailStep b ((m + i + 2 : ℕ) : ℝ) *
          boundaryGrowth a (m + i + 1)) ≤
        fixedTailCoefficient a b * S := by
    simpa [S] using
      BOUNDARY_KERNEL_SUM_LE_START a b ha hb hab m (N - 1)
  have hsteps :
      (∑ i ∈ range (N - 1),
        fixedTailStep b ((m + i + 2 : ℕ) : ℝ)) ≤
        boundaryWeight b m :=
    BOUNDARY_STEP_SUM_LE_START b hb.le m (N - 1)
  have hstartSum :
      boundaryGrowth a m *
          (∑ i ∈ range (N - 1),
            fixedTailStep b ((m + i + 2 : ℕ) : ℝ)) ≤
        S := by
    calc
      _ ≤ boundaryGrowth a m * boundaryWeight b m :=
        mul_le_mul_of_nonneg_left hsteps
          (boundaryGrowth_nonneg a m)
      _ = S := by
        rw [mul_comm]
        simpa [S] using boundaryWeight_mul_growth a b m
  have hsumFactor :
      (∑ i ∈ range (N - 1),
        fixedTailStep b ((m + i + 2 : ℕ) : ℝ) *
          (C * boundaryGrowth a (m + i + 1) +
            C * boundaryGrowth a m)) =
      C *
        ((∑ i ∈ range (N - 1),
          fixedTailStep b ((m + i + 2 : ℕ) : ℝ) *
            boundaryGrowth a (m + i + 1)) +
          boundaryGrowth a m *
            (∑ i ∈ range (N - 1),
              fixedTailStep b ((m + i + 2 : ℕ) : ℝ))) := by
    calc
      _ =
        ∑ i ∈ range (N - 1),
          (C *
              (fixedTailStep b ((m + i + 2 : ℕ) : ℝ) *
                boundaryGrowth a (m + i + 1)) +
            (C * boundaryGrowth a m) *
              fixedTailStep b ((m + i + 2 : ℕ) : ℝ)) := by
          apply sum_congr rfl
          intro i hi
          ring
      _ =
        C *
          (∑ i ∈ range (N - 1),
            fixedTailStep b ((m + i + 2 : ℕ) : ℝ) *
              boundaryGrowth a (m + i + 1)) +
        (C * boundaryGrowth a m) *
          (∑ i ∈ range (N - 1),
            fixedTailStep b ((m + i + 2 : ℕ) : ℝ)) := by
          rw [sum_add_distrib, ← mul_sum, ← mul_sum]
      _ = _ := by ring
  have hsum :
      (∑ i ∈ range (N - 1),
        fixedTailStep b ((m + i + 2 : ℕ) : ℝ) *
          (C * boundaryGrowth a (m + i + 1) +
            C * boundaryGrowth a m)) ≤
      C * (fixedTailCoefficient a b + 1) * S := by
    rw [hsumFactor]
    calc
      C *
          ((∑ i ∈ range (N - 1),
            fixedTailStep b ((m + i + 2 : ℕ) : ℝ) *
              boundaryGrowth a (m + i + 1)) +
            boundaryGrowth a m *
              (∑ i ∈ range (N - 1),
                fixedTailStep b ((m + i + 2 : ℕ) : ℝ)))
          ≤ C * (fixedTailCoefficient a b * S + S) :=
        mul_le_mul_of_nonneg_left
          (add_le_add hkernel hstartSum) hC
      _ = C * (fixedTailCoefficient a b + 1) * S := by ring
  have hraw :=
    BOUNDARY_ABEL_BLOCK_NORM_LE_RAW
      χ T a b C hb.le hC hscaled m N
  calc
    ‖boundaryAbelBlock χ T b m N‖
        ≤
      boundaryWeight b (m + (N - 1)) *
        (C * boundaryGrowth a (m + N) +
          C * boundaryGrowth a m) +
      ∑ i ∈ range (N - 1),
        fixedTailStep b ((m + i + 2 : ℕ) : ℝ) *
          (C * boundaryGrowth a (m + i + 1) +
            C * boundaryGrowth a m) := hraw
    _ ≤
      C * (Real.rpow 2 a + 1) * S +
        C * (fixedTailCoefficient a b + 1) * S :=
      add_le_add hendpoint hsum
    _ =
      C * boundaryAbelCoefficient a b * S := by
        unfold boundaryAbelCoefficient
        ring
    _ = _ := by rfl

end AHVRPNTFixedTailBoundaryDecay
end LanglandsAssembly
