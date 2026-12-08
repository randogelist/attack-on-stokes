import MasterPackage.WeilContourCountV44_uncompiled

set_option autoImplicit false
noncomputable section
open scoped BigOperators

namespace MasterPackage.WeilClusterSaturationV44

open WeilContourCountV44
open WeilFiniteKernelStabilityV42
open WeilCertifiedTailV40
open WeilQuantitativeHeightV41
open LanglandsAssembly.AHVRPNTSharpCutoff
open AttackOnTPC.UniversalShiftedEdge

/-! Uncompiled receiving bridge. A finite partition includes an explicit
remainder bin. Integer saturation forces every lower count to be exact
and the remainder to vanish. Local count certificates are still inputs. -/

theorem integer_saturation {ι : Type*} (s : Finset ι)
    (a b : ι → ℕ) (r : ℕ) (U : ℝ)
    (hle : ∀ i ∈ s, a i ≤ b i)
    (hU : ((∑ i ∈ s, b i) : ℝ) + (r : ℝ) ≤ U)
    (hgap : U < ((∑ i ∈ s, a i) : ℝ)+1) :
    r = 0 ∧ ∀ i ∈ s, a i = b i := by
  classical
  have hs : (∑ i ∈ s, a i) ≤ ∑ i ∈ s, b i :=
    Finset.sum_le_sum hle
  have htotal : (∑ i ∈ s, b i)+r ≤ ∑ i ∈ s, a i := by
    by_contra hn
    have hh : (∑ i ∈ s, a i)+1 ≤ (∑ i ∈ s, b i)+r := by omega
    have hr : (((∑ i ∈ s, a i) : ℕ) : ℝ)+1 ≤
        (((∑ i ∈ s, b i) : ℕ) : ℝ)+(r : ℝ) := by exact_mod_cast hh
    linarith
  refine ⟨by omega, ?_⟩
  intro i hi
  have hrest : (∑ j ∈ s.erase i, a j) ≤ ∑ j ∈ s.erase i, b j :=
    Finset.sum_le_sum (fun j hj => hle j (Finset.mem_of_mem_erase hj))
  have ha := Finset.sum_erase_add s a hi
  have hb := Finset.sum_erase_add s b hi
  have hi' := hle i hi
  omega

/-- Finite weighted cluster error, allowing arbitrary integer multiplicities. -/
theorem cluster_error (S : Finset ℝ) (m : ℝ → ℕ)
    (M n : ℕ) (hn : 2 ≤ n) (c ρ : ℝ)
    (hρ : ∀ t ∈ S, |t-c| ≤ ρ) :
    |(∑ t ∈ S, (m t : ℝ)*compactWeilKernel M n t) -
      ((∑ t ∈ S, m t : ℕ) : ℝ)*compactWeilKernel M n c| ≤
      kernelLipschitzBound n * ((∑ t ∈ S, m t : ℕ) : ℝ)*ρ := by
  push_cast
  rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ t ∈ S, |(m t : ℝ)*compactWeilKernel M n t -
        (m t : ℝ)*compactWeilKernel M n c| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ t ∈ S, (m t : ℝ)*(kernelLipschitzBound n*ρ) := by
      apply Finset.sum_le_sum
      intro t ht
      rw [← mul_sub, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
      exact mul_le_mul_of_nonneg_left
        ((COMPACT_WEIL_KERNEL_ABS_DIFFERENCE_LE M n hn t c).trans
          (mul_le_mul_of_nonneg_left (hρ t ht)
            (kernelLipschitzBound_nonneg n hn))) (Nat.cast_nonneg _)
    _ = _ := by rw [← Finset.sum_mul]; ring

/-- A contour upper count saturates the local lower counts, provided the
partition accounts for the actual window with a remainder bin. -/
theorem CONTOUR_CLUSTER_COUNTS_EXACT {ι : Type*}
    (hS : ZeroKernelSummable) (H : ℕ)
    (C : RectangularCountCertificate H) (s : Finset ι)
    (lower actual : ι → ℕ) (remainder : ℕ)
    (hpartition : actualZeroCountNat hS H = (∑ i ∈ s, actual i)+remainder)
    (hlower : ∀ i ∈ s, lower i ≤ actual i)
    (hgap : C.upper < ((∑ i ∈ s, lower i : ℕ) : ℝ)+1) :
    remainder = 0 ∧ ∀ i ∈ s, lower i = actual i := by
  have hu := C.BOUNDED_ZERO_COUNT_UPPER hS
  rw [ACTUAL_ZERO_COUNT_IS_INTEGER hS H, hpartition, Nat.cast_add] at hu
  exact integer_saturation s lower actual remainder C.upper hlower hu hgap

end MasterPackage.WeilClusterSaturationV44
