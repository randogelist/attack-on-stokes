import LanglandsAssembly.AHVRPNTFixedTailBoundaryL1
import LanglandsAssembly.AHVRPNTFixedTailKernel

set_option autoImplicit false
noncomputable section

open scoped BigOperators

namespace LanglandsAssembly
namespace AHVRPNTFixedTailBoundaryAbelIdentity

open AHVRPNTFixedTailBanachAbel
open AHVRPNTFixedTailBoundaryL1
open AHVRPNTFixedTailKernel

/-!
# Exact Banach-valued Abel identity for the boundary L1 sequence

This module contains no estimate. It identifies the finite weighted increment
block of the actual compact-height boundary L1 sequence with the canonical
summation-by-parts expression.

The power-weight difference appearing in that expression is exactly the scalar
fixedTailStep kernel from AHVRPNTFixedTailKernel. This puts the arithmetic L1
receiver and the telescoping scalar kernel in the same index convention.
-/

open Finset

/-- Generic shifted increment block. -/
def weightedIncrementBlock
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : ℕ → E) (f : ℕ → ℝ) (m N : ℕ) : E :=
  ∑ i ∈ range N,
    f (m + i) • (A (m + i + 1) - A (m + i))

/-- The partial sums of shifted successive increments telescope exactly. -/
theorem sum_shifted_increment
    {E : Type*} [AddCommGroup E]
    (A : ℕ → E) (m k : ℕ) :
    ∑ i ∈ range k, (A (m + i + 1) - A (m + i)) =
      A (m + k) - A m := by
  simpa [Nat.add_assoc] using
    (sum_range_sub (fun i => A (m + i)) k)

/-- Exact summation-by-parts formula for a shifted increment block. -/
theorem weightedIncrementBlock_by_parts
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : ℕ → E) (f : ℕ → ℝ) (m N : ℕ) :
    weightedIncrementBlock A f m N =
      f (m + (N - 1)) • (A (m + N) - A m) -
        ∑ i ∈ range (N - 1),
          (f (m + i + 1) - f (m + i)) •
            (A (m + i + 1) - A m) := by
  unfold weightedIncrementBlock
  let g : ℕ → E := fun i => A (m + i + 1) - A (m + i)
  let w : ℕ → ℝ := fun i => f (m + i)
  have h :=
    sum_range_by_parts w g N
  have hp (k : ℕ) :
      ∑ i ∈ range k, g i = A (m + k) - A m := by
    dsimp [g]
    exact sum_shifted_increment A m k
  dsimp [w] at h
  simp_rw [hp] at h
  simpa [Nat.add_assoc] using h

/-- The endpoint-shifted real-power weight used by the arithmetic identity. -/
def boundaryWeight (b : ℝ) (n : ℕ) : ℝ :=
  powerWeight b (n + 1)

/-- Consecutive boundary weights differ by exactly fixedTailStep. -/
theorem boundaryWeight_sub_succ
    (b : ℝ) (n : ℕ) :
    boundaryWeight b n - boundaryWeight b (n + 1) =
      fixedTailStep b ((n + 2 : ℕ) : ℝ) := by
  unfold boundaryWeight powerWeight fixedTailStep
  push_cast
  ring_nf

/-- The actual weighted boundary increment block on compact height interval. -/
def boundaryAbelBlock
    {q : ℕ} (χ : DirichletCharacter ℂ q)
    (T b : ℝ) (m N : ℕ) :
    ℝ →₁[MeasureTheory.volume.restrict (Set.Icc (-T) T)] ℝ :=
  weightedIncrementBlock (boundaryL1 χ T) (boundaryWeight b) m N

/-- Exact Abel identity for the actual boundary L1 sequence. -/
theorem boundaryAbelBlock_by_parts
    {q : ℕ} (χ : DirichletCharacter ℂ q)
    (T b : ℝ) (m N : ℕ) :
    boundaryAbelBlock χ T b m N =
      boundaryWeight b (m + (N - 1)) •
        (boundaryL1 χ T (m + N) - boundaryL1 χ T m) +
      ∑ i ∈ range (N - 1),
        fixedTailStep b ((m + i + 2 : ℕ) : ℝ) •
          (boundaryL1 χ T (m + i + 1) - boundaryL1 χ T m) := by
  rw [boundaryAbelBlock, weightedIncrementBlock_by_parts]
  rw [sub_eq_add_neg]
  congr 1
  apply sum_congr rfl
  intro i hi
  rw [← neg_smul]
  congr 1
  rw [neg_sub]
  exact boundaryWeight_sub_succ b (m + i)

end AHVRPNTFixedTailBoundaryAbelIdentity
end LanglandsAssembly
