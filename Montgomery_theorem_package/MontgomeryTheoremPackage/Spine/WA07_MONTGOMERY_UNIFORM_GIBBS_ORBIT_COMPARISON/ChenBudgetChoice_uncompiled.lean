import MontgomeryTheoremPackage.Spine.WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON.FaceCoreChenReceiver_uncompiled
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecificLimits.Basic

set_option autoImplicit false
noncomputable section

open Filter
open scoped Topology

namespace MontgomeryTheoremPackage
namespace Spine
namespace WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON

/-- The explicit fixed-budget Chen approximation error tends to zero. -/
theorem faceChenFixedBudgetError_tendsto_zero :
    Tendsto (fun M : ℕ => faceChenFixedBudgetError M)
      atTop (𝓝 0) := by
  have hInv :
      Tendsto (fun M : ℕ => (1 : ℝ) / ((M : ℝ) + 1))
        atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hArg :
      Tendsto
        (fun M : ℕ =>
          Real.pi / (2 * ((M : ℝ) + 1)))
        atTop (𝓝 0) := by
    have hmul :
        Tendsto
          (fun M : ℕ =>
            (Real.pi / 2) *
              ((1 : ℝ) / ((M : ℝ) + 1)))
          atTop (𝓝 ((Real.pi / 2) * 0)) :=
      tendsto_const_nhds.mul hInv
    simpa [div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm] using hmul
  have hSin :
      Tendsto
        (fun M : ℕ =>
          Real.sin
            (Real.pi / (2 * ((M : ℝ) + 1))))
        atTop (𝓝 0) := by
    simpa using Real.continuousAt_sin.tendsto.comp hArg
  have hSq :
      Tendsto
        (fun M : ℕ =>
          (Real.sin
            (Real.pi / (2 * ((M : ℝ) + 1)))) ^ 2)
        atTop (𝓝 0) := by
    simpa using hSin.pow 2
  have hMul :
      Tendsto
        (fun M : ℕ =>
          (Real.pi ^ 2 / 2) *
            (Real.sin
              (Real.pi / (2 * ((M : ℝ) + 1)))) ^ 2)
        atTop (𝓝 ((Real.pi ^ 2 / 2) * 0)) :=
    tendsto_const_nhds.mul hSq
  simpa [faceChenFixedBudgetError] using hMul

/-- Chen's finite-budget approximation can meet every requested defect. -/
theorem chenFixedBudgetChoice :
    ChenFixedBudgetChoice := by
  intro C ε hC hε
  have hC1 : 0 < C + 1 := by linarith
  let δ : ℝ := ε / (4 * (C + 1))
  have hδ : 0 < δ := by
    dsimp [δ]
    positivity
  have hev :
      ∀ᶠ M : ℕ in atTop,
        faceChenFixedBudgetError M < δ :=
    faceChenFixedBudgetError_tendsto_zero.eventually
      (lt_mem_nhds hδ)
  obtain ⟨N, hN⟩ := eventually_atTop.1 hev
  let M := max N 1
  refine ⟨M, le_max_right _ _, ?_⟩
  have hErr : faceChenFixedBudgetError M < δ :=
    hN M (le_max_left _ _)
  have hErrNonneg : 0 ≤ faceChenFixedBudgetError M := by
    unfold faceChenFixedBudgetError
    positivity
  have hC_le : C ≤ C + 1 := by linarith
  have hmul :
      faceChenFixedBudgetError M * C ≤
        faceChenFixedBudgetError M * (C + 1) :=
    mul_le_mul_of_nonneg_left hC_le hErrNonneg
  have hstrict :
      faceChenFixedBudgetError M * (C + 1) < ε / 4 := by
    have hmulδ := mul_lt_mul_of_pos_right hErr hC1
    dsimp [δ] at hmulδ
    field_simp [hC1.ne'] at hmulδ ⊢
    linarith
  exact hmul.trans hstrict.le

end WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON
end Spine
end MontgomeryTheoremPackage
