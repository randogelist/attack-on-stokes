import Mo152672.Spine.S03_PartialIterFold
import Mo152672.Spine.S08_ConvolutionSmoothness

/-! Exact ordered derivative transport for compact smooth kernels.
This module needs neither mixed-partial commutation nor a cutoff product. -/
namespace OMA.S_mo_152672.Spine
open MeasureTheory ContinuousLinearMap Set
open scoped Convolution ContDiff

variable {d : ℕ}

noncomputable def moConv (f ρ : Euc d → ℝ) : Euc d → ℝ :=
  f ⋆[lsmul ℝ ℝ, (volume : Measure (Euc d))] ρ

theorem mo_partialDeriv_smooth (i : Fin d) {ρ : Euc d → ℝ}
    (hs : ContDiff ℝ ∞ ρ) : ContDiff ℝ ∞ (partialDeriv i ρ) := by
  exact (hs.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

theorem mo_partialDeriv_support (i : Fin d) (ρ : Euc d → ℝ) :
    tsupport (partialDeriv i ρ) ⊆ tsupport ρ :=
  tsupport_fderiv_apply_subset ℝ (EuclideanSpace.single i (1 : ℝ))

theorem mo_partialDeriv_compact (i : Fin d) {ρ : Euc d → ℝ}
    (hc : HasCompactSupport ρ) : HasCompactSupport (partialDeriv i ρ) :=
  hc.fderiv_apply ℝ (EuclideanSpace.single i (1 : ℝ))

theorem mo_partialDeriv_convolution (i : Fin d) {f ρ : Euc d → ℝ}
    (hf : LocallyIntegrable f volume) (hc : HasCompactSupport ρ)
    (hs : ContDiff ℝ ∞ ρ) :
    partialDeriv i (moConv f ρ) = moConv f (partialDeriv i ρ) := by
  funext x
  change fderiv ℝ (f ⋆[lsmul ℝ ℝ, (volume : Measure (Euc d))] ρ) x
      (EuclideanSpace.single i (1 : ℝ)) = _
  rw [(hc.hasFDerivAt_convolution_right (L := lsmul ℝ ℝ)
    hf (hs.of_le (by simp)) x).fderiv]
  exact convolution_precompR_apply (L := lsmul ℝ ℝ) hf
    (hc.fderiv ℝ) (hs.continuous_fderiv (by simp)) x
    (EuclideanSpace.single i (1 : ℝ))

theorem mo_iterate_convolution (i : Fin d) (n : ℕ) {f ρ : Euc d → ℝ}
    (hf : LocallyIntegrable f volume) (hc : HasCompactSupport ρ)
    (hs : ContDiff ℝ ∞ ρ) :
    let ρ' := (partialDeriv i)^[n] ρ
    ContDiff ℝ ∞ ρ' ∧ HasCompactSupport ρ' ∧ tsupport ρ' ⊆ tsupport ρ ∧
      (partialDeriv i)^[n] (moConv f ρ) = moConv f ρ' := by
  induction n with
  | zero => exact ⟨hs, hc, Subset.rfl, rfl⟩
  | succ n ih =>
    simp only [Function.iterate_succ_apply']
    obtain ⟨hsm,hco,hsub,heq⟩ := ih
    refine ⟨mo_partialDeriv_smooth i hsm, mo_partialDeriv_compact i hco,
      (mo_partialDeriv_support i _).trans hsub, ?_⟩
    rw [heq]
    exact mo_partialDeriv_convolution i hf hco hsm

theorem mo_fold_convolution (is : List (Fin d)) (α : Fin d → ℕ)
    {f ρ : Euc d → ℝ}
    (hf : LocallyIntegrable f volume) (hc : HasCompactSupport ρ)
    (hs : ContDiff ℝ ∞ ρ) :
    ContDiff ℝ ∞ (partialFold is α ρ) ∧
      HasCompactSupport (partialFold is α ρ) ∧
      tsupport (partialFold is α ρ) ⊆ tsupport ρ ∧
      partialFold is α (moConv f ρ) = moConv f (partialFold is α ρ) := by
  induction is with
  | nil => exact ⟨hs,hc,Subset.rfl,rfl⟩
  | cons i is ih =>
    obtain ⟨hsm,hco,hsub,heq⟩ := ih
    obtain ⟨hsm',hco',hsub',heq'⟩ :=
      mo_iterate_convolution i (α i) hf hco hsm
    refine ⟨hsm',hco',hsub'.trans hsub,?_⟩
    change (partialDeriv i)^[α i] (partialFold is α (moConv f ρ)) =
      moConv f ((partialDeriv i)^[α i] (partialFold is α ρ))
    rw [heq]
    exact heq'

theorem mo_partialIter_convolution (α : Fin d → ℕ)
    {f ρ : Euc d → ℝ}
    (hf : LocallyIntegrable f volume) (hc : HasCompactSupport ρ)
    (hs : ContDiff ℝ ∞ ρ) :
    ContDiff ℝ ∞ (partialIter α ρ) ∧
      HasCompactSupport (partialIter α ρ) ∧
      tsupport (partialIter α ρ) ⊆ tsupport ρ ∧
      partialIter α (moConv f ρ) = moConv f (partialIter α ρ) := by
  simpa only [partialIter_eq_partialFold] using
    mo_fold_convolution (List.finRange d) α hf hc hs

/-- Cutoff replacement on the support of a test function, pointwise. -/
theorem mo_indicator_test_mul {K : Set (Euc d)}
    {ψ : Euc d → ℝ} (hψ : tsupport ψ ⊆ K) (F : Euc d → ℝ) (z : Euc d) :
    K.indicator F z * ψ z = F z * ψ z := by
  classical
  by_cases hz : z ∈ K
  · rw [Set.indicator_of_mem hz]
  · have hzero : ψ z = 0 := by
      by_contra hn
      exact hz (hψ (subset_closure (show z ∈ Function.support ψ from hn)))
    rw [hzero, mul_zero, mul_zero]

#print axioms mo_partialDeriv_convolution
#print axioms mo_partialIter_convolution
#print axioms mo_indicator_test_mul
end OMA.S_mo_152672.Spine
