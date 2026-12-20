import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWX03PoleCount
import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWX03SplitProvider

/-!
# WX-03. All literal lengths in the trivial Hecke sector

For a family of literal Dedekind values on the strip, count the
field factors with multiplicity. A product representing one
field must have total count one. No common field is assumed.
-/

set_option autoImplicit false
noncomputable section

namespace Secondgen.Admission.OddURH.WX03.WholeFields

open TheEndOfRH

private theorem realization (d : LiteralDedekindValue) :
    ∃ R : EulerRow, R.value = d.val ∧ LeadingOrder R.value 1 := by
  obtain ⟨K, fk, nk, D, he⟩ := d.property
  let _ : Field K := fk
  let _ : NumberField K := nk
  exact ⟨EulerRow.ofField K D, he, LeadingOrder.field K D.euler_agreement⟩

theorem count {k : ℕ} (a : Fin k → LiteralDedekindValue) (d : LiteralDedekindValue)
    (h : ∀ s, InCriticalStrip s → d.val s = ∏ i, (a i).val s) : k = 1 := by
  choose R hr hp using fun i => realization (a i)
  have he : StripMatch (EulerRow.product R).value d.val := by
    refine match_of_strip fun s hs => ?_
    exact (Finset.prod_congr rfl fun i _ => congrFun (hr i) s).trans (h s hs).symm
  obtain ⟨K, fk, nk, D, hD⟩ := d.property
  let _ : Field K := fk
  let _ : NumberField K := nk
  have hrow : (EulerRow.product R).coeff = Descent.fieldRow K := by
    rw [← hD] at he
    exact (EulerRow.product R).equal_coeff (EulerRow.ofField K D) he
  have ht := LeadingOrder.product (fun i => (R i).value) (fun _ => 1) hp
  have hc := ht.unique (LeadingOrder.field K
    ((EulerRow.product R).continuation K hrow).euler_agreement)
  simpa using hc

variable {H : StripLFamily} (p : ∀ L : H.Object, ∃ d : LiteralDedekindValue,
    ∀ s, InCriticalStrip s → d.val s = H.value L s)

include p in
theorem singleton (L : H.Object) {k : ℕ} : AtLength H L k ↔ k = 1 := by
  constructor
  · rintro ⟨d, f, _, he⟩
    choose a ha using fun i => p (f i)
    exact count a d fun s hs =>
      (he s hs).trans (Finset.prod_congr rfl fun i _ => (ha i s hs).symm)
  · rintro rfl
    obtain ⟨d, hd⟩ := p L
    exact ⟨d, fun _ => L, ⟨0, rfl⟩, fun s hs => by rw [Fin.prod_univ_one]; exact hd s hs⟩

theorem trivial_iff (L : trivialHeckeSector.Object) {k : ℕ} :
    AtLength trivialHeckeSector L k ↔ k = 1 :=
  singleton (H := trivialHeckeSector) (fun d => ⟨d, fun _ _ => rfl⟩) L

theorem trivial_count (P : FiniteHeckeDedekindProduct literalDedekindFamily trivialHeckeSector)
    (hp : ∀ d : LiteralDedekindValue, P.dedekindValue d = d.val)
    (L : trivialHeckeSector.Object) : P.count L = 1 :=
  (trivial_iff L).mp (provider_length P hp L)

end Secondgen.Admission.OddURH.WX03.WholeFields

end
