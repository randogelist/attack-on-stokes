import CX_01_OZDI.Spine.R04_NativeField

noncomputable section
namespace CX01OZDI

def fractionField : IntermediateField ℚ ℂ where
  carrier := {z | ∃ p q : Poly, evalP q ≠ 0 ∧ fractionValue p q = z}
  zero_mem' := ⟨0, 1, by simp, by simp [fractionValue]⟩
  one_mem' := ⟨1, 1, by simp, by simp [fractionValue]⟩
  add_mem' := by
    rintro a b ⟨p,q,hq,rfl⟩ ⟨r,s,hs,rfl⟩
    refine ⟨p*s+r*q, q*s, by simpa using mul_ne_zero hq hs, ?_⟩
    simp only [fractionValue, map_add, map_mul]
    field_simp [hq, hs] <;> ring
  mul_mem' := by
    rintro a b ⟨p,q,hq,rfl⟩ ⟨r,s,hs,rfl⟩
    refine ⟨p*r, q*s, by simpa using mul_ne_zero hq hs, ?_⟩
    simp only [fractionValue, map_mul]
    field_simp [hq, hs] <;> ring
  neg_mem' := by
    rintro a ⟨p,q,hq,rfl⟩
    exact ⟨-p,q,hq,by simp [fractionValue]⟩
  inv_mem' := by
    rintro a ⟨p,q,hq,rfl⟩
    by_cases hp : evalP p = 0
    · refine ⟨0,1,by simp,?_⟩
      simp [fractionValue,hp]
    · exact ⟨q,p,hp,by simp [fractionValue, inv_div]⟩
  algebraMap_mem' := by
    intro r
    exact ⟨MvPolynomial.C r,1,by simp,by simp [fractionValue,evalP]⟩

theorem fractionField_eq_native : fractionField = Kodd := by
  apply le_antisymm
  · rintro z ⟨p,q,hq,rfl⟩
    exact fraction_mem_Kodd p q
  · apply IntermediateField.adjoin_le_iff.mpr
    rintro z ⟨i,rfl⟩
    exact ⟨MvPolynomial.X i,1,by simp,by simp [fractionValue,evalP]⟩

theorem native_fraction_exists (z : Kodd) :
    ∃ p q : Poly, evalP q ≠ 0 ∧ fractionValue p q = (z : ℂ) := by
  have hz : (z : ℂ) ∈ fractionField := by
    rw [fractionField_eq_native]
    exact z.property
  exact hz

theorem fractionToNative_surjective : Function.Surjective fractionToNative := by
  intro z
  obtain ⟨p,q,hq,he⟩ := native_fraction_exists z
  exact ⟨fractionPoint p q hq, Subtype.ext he⟩

def nativeFractionEquiv : FractionCarrier ≃ Kodd :=
  Equiv.ofBijective fractionToNative
    ⟨fractionToNative_injective, fractionToNative_surjective⟩

end CX01OZDI
