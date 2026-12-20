import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWX03LocalModel
import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWX03PrefixSearch

/-!
# WX-03. Finite witnesses with no global splitting field

Restrict to a finite set of actual selected objects first. Its field
and probes can depend on that set. Enlarging the chosen objects
preserves the successful lengths.
-/

set_option autoImplicit false
noncomputable section

namespace Secondgen.Admission.OddURH.WX03.EulerModel

open TheEndOfRH
open scoped Classical

variable {H : StripLFamily} (M : EulerModel H)

def finitePart (H : StripLFamily) (U : Finset H.Object) : StripLFamily where
  Object := ↥U
  value L := H.value L.val
  holomorphic L := H.holomorphic L.val
  nonzero L := H.nonzero L.val

def restrict (U : Finset H.Object) : EulerModel (finitePart H U) where
  row := fun L : ↥U => M.row L.val
  identify := fun L : ↥U => M.identify L.val
  width := fun L : ↥U => M.width L.val
  positive := fun L : ↥U => M.positive L.val

theorem finite_rows (U : Finset H.Object) : (M.restrict U).FiniteRows := by
  let _ : Finite (finitePart H U).Object := inferInstanceAs (Finite ↥U)
  exact (M.restrict U).finite_of_carrier

variable (hl : M.Local) {U V : Finset H.Object} {L : H.Object} {k : ℕ}

include hl in
theorem part_over (U : Finset H.Object) : ∃ B : GaloisBase, (M.restrict U).Over B.K := by
  obtain ⟨B, hb⟩ := M.finite_common hl U
  exact ⟨B, fun A : ↥U => hb A.val A.property⟩

def Inside (H : StripLFamily) (U : Finset H.Object) (L : H.Object) (k : ℕ) : Prop :=
  ∃ h : L ∈ U, AtLength (finitePart H U) (⟨L, h⟩ : ↥U) k

theorem inside_iff :
    Inside H U L k ↔ ∃ (d : LiteralDedekindValue) (f : Fin k → H.Object),
      (∃ i, f i = L) ∧ (∀ i, f i ∈ U) ∧
      ∀ s, InCriticalStrip s → d.val s = ∏ i, H.value (f i) s := by
  constructor
  · rintro ⟨_, d, g, ⟨i, hi⟩, he⟩
    change Fin k → ↥U at g
    exact ⟨d, fun j => (g j).val, ⟨i, congrArg Subtype.val hi⟩, fun j => (g j).property, he⟩
  · rintro ⟨d, f, ⟨i, hi⟩, hf, he⟩
    exact ⟨hi ▸ hf i, d, fun j => (⟨f j, hf j⟩ : ↥U), ⟨i, Subtype.ext hi⟩, he⟩

theorem inside_mono (hu : U ⊆ V) (h : Inside H U L k) : Inside H V L k := by
  obtain ⟨d, f, hi, hf, he⟩ := inside_iff.mp h
  exact inside_iff.mpr ⟨d, f, hi, fun i => hu (hf i), he⟩

theorem finite_witness : AtLength H L k ↔ ∃ U : Finset H.Object, Inside H U L k := by
  constructor
  · rintro ⟨d, f, hi, he⟩
    exact ⟨Finset.univ.image f, inside_iff.mpr
      ⟨d, f, hi, fun i => Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩, he⟩⟩
  · rintro ⟨U, hu⟩
    obtain ⟨d, f, hi, _, he⟩ := inside_iff.mp hu
    exact ⟨d, f, hi, he⟩

def Found (L : H.Object) (k : ℕ) : Prop :=
  ∃ (U : Finset H.Object) (u : L ∈ U) (B : GaloisBase) (S : Finset ℕ),
    (M.restrict U).Over B.K ∧ (M.restrict U).Sufficient B.K S ∧
      k ∈ (M.restrict U).preview (M.finite_rows U) B.K S (⟨L, u⟩ : ↥U)

theorem found_length (h : M.Found L k) : AtLength H L k := by
  obtain ⟨U, u, B, S, hb, hs, hk⟩ := h
  exact finite_witness.mpr ⟨U, u, ((M.restrict U).mem_exact hb (M.finite_rows U) hs _).mp hk⟩

include hl in
theorem found_iff : M.Found L k ↔ AtLength H L k := by
  refine ⟨M.found_length, fun h => ?_⟩
  obtain ⟨U, u, hu⟩ := finite_witness.mp h
  obtain ⟨B, hb⟩ := M.part_over hl U
  obtain ⟨S, _, _, hs⟩ := (M.restrict U).probe_bound B.K (M.finite_rows U)
  exact ⟨U, u, B, S, hb, hs, ((M.restrict U).mem_exact hb (M.finite_rows U) hs _).mpr hu⟩

theorem lists_of_search (h : ∀ L, ∃ k, M.Found L k) : ListsExist H :=
  fun L => by
    obtain ⟨k, hk⟩ := h L
    exact ⟨k, M.found_length hk⟩

include hl in
theorem local_iff : (∀ L, ∃ k, M.Found L k) ↔ ListsExist H :=
  forall_congr' fun _ => exists_congr fun _ => M.found_iff hl

/-- Every successful finite witness already includes the splitting
input for its designated object. No global field has to be chosen. -/
theorem search_iff :
    (∀ L, ∃ k, M.Found L k) ↔ M.Local ∧ ListsExist H := by
  constructor
  · intro h
    refine ⟨fun A => ?_, M.lists_of_search h⟩
    obtain ⟨_, U, u, B, _, hb, _, _⟩ := h A
    exact ⟨B, hb (⟨A, u⟩ : ↥U)⟩
  · exact fun h => (M.local_iff h.1).mpr h.2

end Secondgen.Admission.OddURH.WX03.EulerModel

end
