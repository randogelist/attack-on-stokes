import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWX03SplitModel
import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWX03LinearProbes
import Mathlib.Data.Set.Finite.Range

/-!
# WX-03. Joint sampling of selected rows and candidate fields

Use one column set for every list, irrespective of length or
multiplicity. Finiteness of the set of coefficient rows suffices
even if the selected carrier has infinitely many copies.
-/

set_option autoImplicit false
noncomputable section

namespace Secondgen.Admission.OddURH.WX03.EulerModel

open TheEndOfRH Descent Probes
open scoped Classical

variable {H : StripLFamily} (M : EulerModel H)

def rows : Set (ℕ → ℂ) := Set.range fun L => (M.row L).coeff

def FiniteRows : Prop := Finite ↥M.rows

theorem finite_of_carrier [Finite H.Object] : M.FiniteRows :=
  Set.finite_range (fun L => (M.row L).coeff)

def code (L : H.Object) : ↥M.rows := ⟨(M.row L).coeff, L, rfl⟩

variable (B : Type) [Field B] [NumberField B]

def column (m : ℕ) : ↥M.rows ⊕ IntermediateField ℚ B → ℂ :=
  Sum.elim (fun a => a.val m) (fun F => fieldRow F m)

abbrev Sufficient (S : Finset ℕ) := Resolves (M.column B) S

theorem probe_bound (hf : M.FiniteRows) :
    ∃ S : Finset ℕ, (∀ m ∈ S, IsPrimePow m) ∧
      S.card ≤ Nat.card ↥M.rows + Nat.card (IntermediateField ℚ B) ∧ M.Sufficient B S := by
  let _ : Finite ↥M.rows := hf
  let _ : Finite (IntermediateField ℚ B) := subfields_finite B
  let _ : Fintype ↥M.rows := Fintype.ofFinite _
  let _ : Fintype (IntermediateField ℚ B) := Fintype.ofFinite _
  have hs : Spanning (M.column B) IsPrimePow := by
    refine spanning_of_support _ fun m hm a => ?_
    cases a with
    | inl x =>
      obtain ⟨L, he⟩ := x.property
      change x.val m = 0
      rw [← he]
      exact (M.row L).support m hm
    | inr F => exact row_support F hm
  obtain ⟨S, hp, hb, hr⟩ := small _ hs
  rw [Fintype.card_sum] at hb
  exact ⟨S, hp, by simpa only [Nat.card_eq_fintype_card] using hb, hr⟩

variable {B} {S : Finset ℕ} (hs : M.Sufficient B S) {k : ℕ} (f : Fin k → H.Object)

theorem recover_row (L : H.Object) :
    (Resolves.interpolate hs) (sample S (M.row L).coeff) = (M.row L).coeff :=
  Resolves.recover hs (Sum.inl (M.code L))

theorem recover_field (F : IntermediateField ℚ B) :
    (Resolves.interpolate hs) (sample S (fieldRow F)) = fieldRow F :=
  Resolves.recover hs (Sum.inr F)

include hs in
theorem sample_iff (F : IntermediateField ℚ B) :
    sample S (M.total f).coeff = sample S (fieldRow F) ↔ (M.total f).coeff = fieldRow F := by
  refine ⟨fun he => ?_, fun he => congrArg (sample S) he⟩
  have hr := congrArg (Resolves.interpolate hs) he
  change (Resolves.interpolate hs) (sample S (∑ i, (M.row (f i)).coeff)) =
    (Resolves.interpolate hs) (sample S (fieldRow F)) at hr
  rw [map_sum, map_sum, M.recover_field hs F] at hr
  exact (Finset.sum_congr rfl fun i _ => (M.recover_row hs (f i)).symm).trans hr

end Secondgen.Admission.OddURH.WX03.EulerModel

end
