import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWX03SplitProvider

/-!
# WX-03. A Galois field for each object

Any finite collection has a common field. Equal coefficient rows
have equal widths even before one common field is fixed. With only
finitely many distinct rows one field works for the whole family.
-/

set_option autoImplicit false
noncomputable section

namespace Secondgen.Admission.OddURH.WX03

open NumberField TheEndOfRH Descent
open scoped Classical

structure GaloisBase where
  K : Type
  field : Field K
  number : @NumberField K field
  galois : letI : Field K := field
           letI : NumberField K := number
           IsGalois ℚ K

attribute [instance] GaloisBase.field GaloisBase.number GaloisBase.galois

theorem GaloisBase.join (A B : GaloisBase) :
    ∃ T : GaloisBase, Nonempty (A.K →ₐ[ℚ] T.K) ∧ Nonempty (B.K →ₐ[ℚ] T.K) := by
  obtain ⟨K, f, n, h⟩ := common_galois A.K B.K
  let _ : Field K := f
  let _ : NumberField K := n
  exact ⟨⟨K, f, n, h.1⟩, h.2⟩

namespace EulerModel

variable {H : StripLFamily} (M : EulerModel H)

def Local : Prop := ∀ L, ∃ B : GaloisBase, M.ConstantAt B.K L

theorem enlarge {A B : GaloisBase} (e : A.K →ₐ[ℚ] B.K) {L : H.Object}
    (h : M.ConstantAt A.K L) : M.ConstantAt B.K L := by
  obtain ⟨S, hs⟩ := h
  exact ⟨S, fun p hp hb => hs p hp (split_of_embedding e p hb)⟩

variable (hl : M.Local)

include hl in
theorem finite_common (U : Finset H.Object) :
    ∃ B : GaloisBase, ∀ L ∈ U, M.ConstantAt B.K L := by
  induction U using Finset.induction_on with
  | empty => exact ⟨⟨ℚ, inferInstance, inferInstance, inferInstance⟩, by simp⟩
  | @insert L U _ ih =>
    obtain ⟨A, ha⟩ := hl L
    obtain ⟨B, hb⟩ := ih
    obtain ⟨T, ⟨i⟩, ⟨j⟩⟩ := A.join B
    refine ⟨T, fun R hr => ?_⟩
    rcases Finset.mem_insert.mp hr with rfl | hu
    · exact M.enlarge i ha
    · exact M.enlarge j (hb R hu)

include hl in
theorem intrinsic_width {L A : H.Object} (he : (M.row L).coeff = (M.row A).coeff) :
    M.width L = M.width A := by
  obtain ⟨B, hb⟩ := M.finite_common hl {L, A}
  obtain ⟨S, hs⟩ := hb L (by simp)
  obtain ⟨T, ht⟩ := hb A (by simp)
  obtain ⟨p, hp, hB⟩ := split_outside B.K (S ∪ T)
  have hc := (hs p (fun h => hp (Finset.mem_union_left _ h)) hB).symm.trans
    ((congrFun he p.val).trans (ht p (fun h => hp (Finset.mem_union_right _ h)) hB))
  exact_mod_cast hc

include hl in
theorem common_of_finite_rows (hf : M.FiniteRows) : ∃ B : GaloisBase, M.Over B.K := by
  let _ : Finite ↥M.rows := hf
  let U := (Set.finite_range fun c : ↥M.rows => c.property.choose).toFinset
  obtain ⟨B, hb⟩ := M.finite_common hl U
  refine ⟨B, fun L => ?_⟩
  let c := M.code L
  let A := c.property.choose
  have he : (M.row A).coeff = (M.row L).coeff := c.property.choose_spec
  have ha : A ∈ U := by
    unfold U
    rw [Set.Finite.mem_toFinset]
    exact ⟨c, rfl⟩
  obtain ⟨S, hs⟩ := hb A ha
  rw [he, M.intrinsic_width hl he] at hs
  exact ⟨S, hs⟩

end EulerModel

end Secondgen.Admission.OddURH.WX03

end
