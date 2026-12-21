import FRONTIER_PRIME.Euler.IdealGenerators
import FRONTIER_PRIME.Euler.ArchChart

/-! The inverse different determines a class permutation. For integral
representatives J and J' the product of the different, J and J' is principal.
Its generator supplies the centering translation for the paired logarithms. -/
namespace FrontierPrime.Expanded.IdealOrbit
open NumberField IsDedekindDomain NumberField.Units.dirichletUnitTheorem
open scoped nonZeroDivisors
set_option autoImplicit false
noncomputable section

variable (K : Type) [Field K] [NumberField K]

def differentRep : (Ideal (𝓞 K))⁰ :=
  ⟨differentIdeal ℤ (𝓞 K), Ideal.absNorm_ne_zero_iff_mem_nonZeroDivisors.mp (by
    rw [NumberField.absNorm_differentIdeal K (𝓞 K)]
    exact Int.natAbs_ne_zero.mpr (NumberField.discr_ne_zero K))⟩

def dualClass : Equiv.Perm (ClassGroup (𝓞 K)) where
  toFun C := ClassGroup.mk0 (differentRep K) * C⁻¹
  invFun C := ClassGroup.mk0 (differentRep K) * C⁻¹
  left_inv C := by
    change ClassGroup.mk0 (differentRep K) * (ClassGroup.mk0 (differentRep K) * C⁻¹)⁻¹ = C
    rw [mul_inv_rev, inv_inv, mul_left_comm, mul_inv_cancel, mul_one]
  right_inv C := by
    change ClassGroup.mk0 (differentRep K) * (ClassGroup.mk0 (differentRep K) * C⁻¹)⁻¹ = C
    rw [mul_inv_rev, inv_inv, mul_left_comm, mul_inv_cancel, mul_one]

theorem dualClass_spec (C : ClassGroup (𝓞 K)) :
    ClassGroup.mk0 (inverseClassRep K (dualClass K C)) =
    (ClassGroup.mk0 (differentRep K * inverseClassRep K C))⁻¹ := by
  rw [inverseClassRep_spec, map_mul, inverseClassRep_spec]
  rfl

theorem dual_generator (C : ClassGroup (𝓞 K)) :
    ∃ a : 𝓞 K, a ≠ 0 ∧
      Ideal.span {a} = differentIdeal ℤ (𝓞 K) * (inverseClassRep K C).val *
        (inverseClassRep K (dualClass K C)).val ∧
      (Algebra.norm ℤ a).natAbs = (NumberField.discr K).natAbs *
        Ideal.absNorm (inverseClassRep K C).val *
        Ideal.absNorm (inverseClassRep K (dualClass K C)).val := by
  obtain ⟨a,ha,_,he,hn,_⟩ := inverse_class_generator K
    (differentRep K * inverseClassRep K C) (inverseClassRep K (dualClass K C))
    (dualClass_spec K C)
  refine ⟨a,ha,he,?_⟩
  change (Algebra.norm ℤ a).natAbs = Ideal.absNorm
    (differentIdeal ℤ (𝓞 K) * (inverseClassRep K C).val) *
      Ideal.absNorm (inverseClassRep K (dualClass K C)).val at hn
  rw [hn, map_mul, NumberField.absNorm_differentIdeal K (𝓞 K)]

def dualElement (C : ClassGroup (𝓞 K)) : 𝓞 K := Classical.choose (dual_generator K C)

def centeredVector (a : 𝓞 K) : PlaceVector K :=
  normalizedLogs (a : K) ((Algebra.norm ℤ a).natAbs : ℝ)

def dualShift (C : ClassGroup (𝓞 K)) : logSpace K :=
  -((archChart K).symm (centeredVector K (dualElement K C))).2

theorem dualShift_spec (C : ClassGroup (𝓞 K)) :
    archChart K (0,dualShift K C) = -centeredVector K (dualElement K C) := by
  have ha : dualElement K C ≠ 0 := (Classical.choose_spec (dual_generator K C)).1
  let v := centeredVector K (dualElement K C)
  have he : placeWeight v = 0 := by
    unfold v centeredVector
    rw [normalizedLogs_integer ha, sub_self]
  have hw := archChart_weight K ((archChart K).symm v)
  rw [ContinuousLinearEquiv.apply_symm_apply, he] at hw
  apply (archChart K).symm.injective
  rw [ContinuousLinearEquiv.symm_apply_apply, map_neg]
  refine Prod.ext ?_ rfl
  change 0 = -((archChart K).symm v).1
  rw [← hw, neg_zero]

end
end FrontierPrime.Expanded.IdealOrbit
