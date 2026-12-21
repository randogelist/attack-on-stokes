import Mathlib

/-! Index the generators of I J using one integral J per inverse class.
A nonzero ideal determines one orbit, and its generator has the required norm. -/
namespace FrontierPrime.Expanded
open NumberField
open scoped nonZeroDivisors
set_option autoImplicit false
noncomputable section

variable (K : Type) [Field K] [NumberField K]

def inverseClassRep (C : ClassGroup (𝓞 K)) : (Ideal (𝓞 K))⁰ :=
  Classical.choose (ClassGroup.mk0_surjective C⁻¹)

theorem inverseClassRep_spec (C : ClassGroup (𝓞 K)) :
    ClassGroup.mk0 (inverseClassRep K C) = C⁻¹ :=
  Classical.choose_spec (ClassGroup.mk0_surjective C⁻¹)

theorem inverse_class_generator (I J : (Ideal (𝓞 K))⁰)
    (hJ : ClassGroup.mk0 J = (ClassGroup.mk0 I)⁻¹) :
    ∃ a : 𝓞 K, a ≠ 0 ∧ a ∈ (J : Ideal (𝓞 K)) ∧
      Ideal.span {a} = (I : Ideal (𝓞 K)) * (J : Ideal (𝓞 K)) ∧
      (Algebra.norm ℤ a).natAbs = Ideal.absNorm I.val * Ideal.absNorm J.val ∧
      (Algebra.norm ℤ a).natAbs ≠ 0 := by
  have hh : ClassGroup.mk0 I = (ClassGroup.mk0 J)⁻¹ := by rw [hJ, inv_inv]
  obtain ⟨a, ha, he⟩ := ClassGroup.mk0_eq_mk0_inv_iff.mp hh
  have hs : Ideal.span {a} = I.val * J.val := he.symm
  have hm : a ∈ J.val := (Ideal.span_singleton_le_iff_mem _).mp
    (hs.le.trans Ideal.mul_le_right)
  have hn : (Algebra.norm ℤ a).natAbs = Ideal.absNorm I.val * Ideal.absNorm J.val := by
    rw [← Ideal.absNorm_span_singleton, hs, map_mul]
  refine ⟨a, ha, hm, hs, hn, ?_⟩
  rw [hn]
  exact mul_ne_zero (Ideal.absNorm_ne_zero_of_nonZeroDivisors I)
    (Ideal.absNorm_ne_zero_of_nonZeroDivisors J)

def idealClassOfNorm (I : {I : Ideal (𝓞 K) // Ideal.absNorm I ≠ 0}) : ClassGroup (𝓞 K) :=
  ClassGroup.mk0 ⟨I.val, Ideal.absNorm_ne_zero_iff_mem_nonZeroDivisors.mp I.property⟩

theorem positive_ideal_generator (I : {I : Ideal (𝓞 K) // Ideal.absNorm I ≠ 0}) :
    let J := inverseClassRep K (idealClassOfNorm K I)
    ∃ a : 𝓞 K, a ≠ 0 ∧ a ∈ (J : Ideal (𝓞 K)) ∧
      Ideal.span {a} = I.val * J.val ∧
      (Algebra.norm ℤ a).natAbs = Ideal.absNorm I.val * Ideal.absNorm J.val ∧
      (Algebra.norm ℤ a).natAbs ≠ 0 :=
  inverse_class_generator K
    ⟨I.val, Ideal.absNorm_ne_zero_iff_mem_nonZeroDivisors.mp I.property⟩
    (inverseClassRep K (idealClassOfNorm K I))
    (inverseClassRep_spec K (idealClassOfNorm K I))

theorem generator_unit_unique {a b : 𝓞 K} (ha : a ≠ 0)
    (he : Ideal.span {a} = Ideal.span {b}) :
    ∃! u : (𝓞 K)ˣ, a * (u : 𝓞 K) = b := by
  obtain ⟨u, hu⟩ := Ideal.span_singleton_eq_span_singleton.mp he
  refine ⟨u, hu, fun v hv => ?_⟩
  exact Units.ext (mul_left_cancel₀ ha (hv.trans hu.symm))

end
end FrontierPrime.Expanded
