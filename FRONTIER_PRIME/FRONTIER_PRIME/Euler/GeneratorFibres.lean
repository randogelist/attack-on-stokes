import FRONTIER_PRIME.Euler.IdealGenerators

/-! Every nonzero element of a fixed class representative gives a unique
positive ideal in the opposite class. The remaining coordinate is a unit. -/
namespace FrontierPrime.Expanded
open NumberField
open scoped nonZeroDivisors
set_option autoImplicit false
noncomputable section

variable (K : Type) [Field K] [NumberField K]

theorem generator_fibre (C : ClassGroup (𝓞 K)) {a : 𝓞 K} (ha : a ≠ 0)
    (hm : a ∈ (inverseClassRep K C).val) :
    ∃! I : {I : Ideal (𝓞 K) // Ideal.absNorm I ≠ 0},
      idealClassOfNorm K I = C ∧ Ideal.span {a} = I.val * (inverseClassRep K C).val := by
  let J := inverseClassRep K C
  obtain ⟨L, he⟩ := Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem J.val).mpr hm)
  have hn : L ≠ 0 := by
    intro hz
    rw [hz, mul_zero] at he
    change Ideal.span {a} = ⊥ at he
    rw [Ideal.span_singleton_eq_bot] at he
    exact ha he
  let L' : (Ideal (𝓞 K))⁰ := ⟨L, mem_nonZeroDivisors_iff_ne_zero.mpr hn⟩
  let I : {I : Ideal (𝓞 K) // Ideal.absNorm I ≠ 0} :=
    ⟨L, Ideal.absNorm_ne_zero_of_nonZeroDivisors L'⟩
  have he' : Ideal.span {a} = I.val * J.val := he.trans (mul_comm _ _)
  have hc : ClassGroup.mk0 L' = (ClassGroup.mk0 J)⁻¹ :=
    ClassGroup.mk0_eq_mk0_inv_iff.mpr ⟨a, ha, he'.symm⟩
  refine ⟨I, ⟨?_, he'⟩, ?_⟩
  · change ClassGroup.mk0 L' = C
    rw [hc, show ClassGroup.mk0 J = C⁻¹ from inverseClassRep_spec K C, inv_inv]
  intro I' hI'
  apply Subtype.ext
  exact mul_right_cancel₀ (mem_nonZeroDivisors_iff_ne_zero.mp J.property)
    (hI'.2.symm.trans he')

end
end FrontierPrime.Expanded
