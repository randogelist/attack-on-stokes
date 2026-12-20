import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWX03FieldLog

/-!
# WX-03. Descent from just the completely split primes

No cyclotomic hypothesis occurs here. The finite exceptional set can
depend on the list. Only a constant first coefficient on the splitting
class is needed to recover an embedding and the degree.
-/

set_option autoImplicit false
noncomputable section

namespace Secondgen.Admission.OddURH.WX03.Descent

open NumberField IntermediateField
open scoped Classical

variable (K B : Type) [Field K] [NumberField K] [Field B] [NumberField B]

set_option backward.isDefEq.respectTransparency false in
theorem common_galois :
    ∃ (T : Type) (ft : Field T) (nt : @NumberField T ft),
      letI : Field T := ft
      letI : NumberField T := nt
      IsGalois ℚ T ∧ Nonempty (K →ₐ[ℚ] T) ∧ Nonempty (B →ₐ[ℚ] T) := by
  let Ω := AlgebraicClosure ℚ
  let f : K →ₐ[ℚ] Ω := IsAlgClosed.lift
  let g : B →ₐ[ℚ] Ω := IsAlgClosed.lift
  let T : IntermediateField ℚ Ω := normalClosure ℚ K Ω ⊔ normalClosure ℚ B Ω
  let _ : NumberField T := NumberField.of_module_finite ℚ T
  let _ : IsGalois ℚ T := ⟨⟩
  have hf : f.fieldRange ≤ T := f.fieldRange_le_normalClosure.trans le_sup_left
  have hg : g.fieldRange ≤ T := g.fieldRange_le_normalClosure.trans le_sup_right
  exact ⟨T, inferInstance, inferInstance, inferInstance,
    ⟨(inclusion hf).comp f.equivFieldRange.toAlgHom⟩,
    ⟨(inclusion hg).comp g.equivFieldRange.toAlgHom⟩⟩

variable [IsGalois ℚ B]

set_option backward.isDefEq.respectTransparency false in
theorem capture_of_split {w : ℕ} (S : Finset Nat.Primes)
    (h : ∀ p ∉ S, Split B p → fieldRow K p.val = (w : ℂ)) :
    w = Module.finrank ℚ K ∧ Nonempty (K →ₐ[ℚ] B) := by
  obtain ⟨T, fT, nfT, hT⟩ := common_galois K B
  let _ : Field T := fT
  let _ : NumberField T := nfT
  obtain ⟨gT, ⟨i⟩, ⟨j⟩⟩ := hT
  let _ : IsGalois ℚ T := gT
  let _ : IsGalois ℚ j.fieldRange := IsGalois.of_algEquiv j.equivFieldRange
  obtain ⟨p, hp, ht⟩ := split_outside T S
  have hw : w = Module.finrank ℚ K := by
    have hc := (h p hp (split_of_embedding j p ht)).symm.trans
      ((row_split K p).mpr (split_of_embedding i p ht))
    exact_mod_cast hc
  have hle : i.fieldRange ≤ j.fieldRange := by
    apply le_of_splitting T i.fieldRange j.fieldRange (S ∪ badDiscr j.fieldRange)
    intro q hq hf
    have hb := split_of_degree_one j.fieldRange q
      (outside_discr j.fieldRange q fun hh => hq (Finset.mem_union_right _ hh)) hf
    refine ⟨(split_congr i.equivFieldRange q).mp ((row_split K q).mp ?_), hb⟩
    rw [← hw]
    exact h q (fun hh => hq (Finset.mem_union_left _ hh)) ((split_congr j.equivFieldRange q).mpr hb)
  exact ⟨hw, ⟨j.equivFieldRange.symm.toAlgHom.comp
    ((inclusion hle).comp i.equivFieldRange.toAlgHom)⟩⟩

/-- An arithmetic equivalence transfers to every Galois envelope.
We do not infer isomorphism of two arbitrary subfields. -/
theorem embeds_of_equal {L : Type} [Field L] [NumberField L] (e : L →ₐ[ℚ] B)
    (h : fieldRow K = fieldRow L) : Nonempty (K →ₐ[ℚ] B) :=
  (capture_of_split K B (w := Module.finrank ℚ L) ∅ fun p _ hp =>
    (congrFun h p.val).trans ((row_split L p).mpr (split_of_embedding e p hp))).2

end Secondgen.Admission.OddURH.WX03.Descent

end
