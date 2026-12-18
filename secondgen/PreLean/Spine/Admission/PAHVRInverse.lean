import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Tactic.Linarith

/-!
# Stability of a finite inverse under perturbations

One bound for the inverse of the reference map determines both the
perturbation threshold and the inverse bound for all nearby maps.
-/

noncomputable section

namespace Secondgen.Admission

theorem exists_stable_inverse {ι : Type} [Fintype ι]
    (E : (ι → ℂ) ≃ₗ[ℂ] (ι → ℂ)) :
    ∃ K : ℝ, 0 < K ∧ (∀ v, ‖v‖ ≤ K * ‖E v‖) ∧
      ∀ A : (ι → ℂ) →ₗ[ℂ] (ι → ℂ),
        (∀ v, K * ‖A v - E v‖ ≤ (1 / 2 : ℝ) * ‖v‖) →
        ∃ D : (ι → ℂ) ≃ₗ[ℂ] (ι → ℂ),
          (∀ v, D (A v) = v) ∧ ∀ y, ‖D y‖ ≤ (2 * K) * ‖y‖ := by
  obtain ⟨K, hK, hb⟩ := E.symm.toContinuousLinearEquiv.toContinuousLinearMap.bound
  have hE (v : ι → ℂ) : ‖v‖ ≤ K * ‖E v‖ := by
    have h : ‖E.symm (E v)‖ ≤ K * ‖E v‖ := hb (E v)
    rwa [E.symm_apply_apply] at h
  refine ⟨K, hK, hE, ?_⟩
  intro A hA
  have hbound (v : ι → ℂ) : ‖v‖ ≤ (2 * K) * ‖A v‖ := by
    have ht := (hE v).trans
      (mul_le_mul_of_nonneg_left (norm_le_norm_sub_add (E v) (A v)) hK.le)
    rw [norm_sub_rev, mul_add] at ht
    rw [mul_assoc]
    linarith only [ht, hA v]
  have hinj : Function.Injective A := by
    intro x y he
    apply sub_eq_zero.mp
    apply norm_le_zero_iff.mp
    have h := hbound (x - y)
    rwa [map_sub, he, sub_self, norm_zero, mul_zero] at h
  let F := LinearEquiv.ofInjectiveEndo A hinj
  refine ⟨F.symm, F.symm_apply_apply, ?_⟩
  intro y
  have h : ‖F.symm y‖ ≤ (2 * K) * ‖F (F.symm y)‖ := hbound (F.symm y)
  rwa [F.apply_symm_apply] at h

end Secondgen.Admission
