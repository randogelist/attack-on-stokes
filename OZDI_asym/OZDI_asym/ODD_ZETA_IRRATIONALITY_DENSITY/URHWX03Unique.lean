import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWX03Table

/-!
# WX-03. Recovery of the target number field

At any common level, the annihilator of the fixing subgroup of the
image is exactly the range of the lifted list. Consequently even an
unspecified target is abelian and unique up to rational isomorphism.
-/

set_option autoImplicit false
noncomputable section

namespace Secondgen.Admission.OddURH.WX03.Descent

open NumberField TheEndOfRH IsCyclotomicExtension.Rat

attribute [local instance] Cyclotomic.cyclotomicOverQ

variable {k n : ℕ} [NeZero n] (A : Fin k → Label) (ha : ∀ i, (A i).q ∣ n)
    {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]

abbrev imageChars (f : K →ₐ[ℚ] CyclotomicField n ℚ) : Subgroup (DirichletCharacter ℂ n) :=
  Abelian.dual n (CyclotomicField n ℚ) f.fieldRange.fixingSubgroup

theorem image_eq (D : DedekindContinuation K) (h : Matches A D.value)
    (f : K →ₐ[ℚ] CyclotomicField n ℚ) :
    Set.range (lifted A ha) = (imageChars f : Set (DirichletCharacter ℂ n)) := by
  have hp : Abelian.Passes (imageChars f) A :=
    (Abelian.product_iff _ A).mp fun s hs => (h s hs).trans (image_product D f hs)
  exact ((passes_iff A ha _).mp hp).2.2

include ha in
theorem fixed_iff (D : DedekindContinuation K) :
    Matches A D.value ↔ ∃ f : K →ₐ[ℚ] CyclotomicField n ℚ, Abelian.Passes (imageChars f) A := by
  constructor
  · intro h
    obtain ⟨f⟩ := (field_of_list A ha D h).2
    exact ⟨f, (Abelian.product_iff _ A).mp fun s hs => (h s hs).trans (image_product D f hs)⟩
  · rintro ⟨f, hf⟩ s hs
    exact ((Abelian.product_iff _ A).mpr hf s hs).trans (image_product D f hs).symm

theorem abelian (D : DedekindContinuation K) (h : Matches A D.value) : IsAbelianGalois ℚ K := by
  let _ : IsAbelianGalois ℚ (CyclotomicField (level A) ℚ) :=
    IsCyclotomicExtension.isAbelianGalois {level A} ℚ _
  obtain ⟨f⟩ := (field_of_list A (divides_level A) D h).2
  exact IsAbelianGalois.of_algHom f

theorem same_image (D : DedekindContinuation K) (E : DedekindContinuation L)
    (h : Matches A D.value) (h' : Matches A E.value)
    (f : K →ₐ[ℚ] CyclotomicField n ℚ) (g : L →ₐ[ℚ] CyclotomicField n ℚ)
    (hd : ∀ i, (A i).q ∣ n) : f.fieldRange = g.fieldRange := by
  let _ : IsAbelianGalois ℚ (CyclotomicField n ℚ) :=
    IsCyclotomicExtension.isAbelianGalois {n} ℚ _
  have hx : imageChars f = imageChars g :=
    SetLike.coe_injective ((image_eq A hd D h f).symm.trans (image_eq A hd E h' g))
  have he : f.fieldRange.fixingSubgroup = g.fieldRange.fixingSubgroup :=
    (subgroupGalEquivSubgroupChar n (CyclotomicField n ℚ) ℂ).injective (congrArg OrderDual.toDual hx)
  rw [← IsGalois.fixedField_fixingSubgroup f.fieldRange, he, IsGalois.fixedField_fixingSubgroup]

theorem unique_field (D : DedekindContinuation K) (E : DedekindContinuation L)
    (h : Matches A D.value) (h' : Matches A E.value) : Nonempty (K ≃ₐ[ℚ] L) := by
  obtain ⟨f⟩ := (field_of_list A (divides_level A) D h).2
  obtain ⟨g⟩ := (field_of_list A (divides_level A) E h').2
  have he := same_image A D E h h' f g (divides_level A)
  exact ⟨(f.equivFieldRange.trans (IntermediateField.equivOfEq he)).trans g.equivFieldRange.symm⟩

end Secondgen.Admission.OddURH.WX03.Descent

end
