import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWX03FieldProbes
import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWX03AnchorSearch

/-!
# WX-03. Degree and sampled coefficients in a single finite search

Anchor each search at the prescribed object. Equal rows can share
one representative for the tail because the width is intrinsic.
The target set ranges over all intermediate fields.
-/

set_option autoImplicit false
noncomputable section

namespace Secondgen.Admission.OddURH.WX03.EulerModel

open TheEndOfRH Descent Probes
open scoped Classical

variable {H : StripLFamily} (M : EulerModel H) {B : Type} [Field B] [NumberField B]
    [IsGalois ℚ B] (h : M.Over B) (hf : M.FiniteRows)

include h in
theorem width_eq {L A : H.Object} (he : (M.row L).coeff = (M.row A).coeff) :
    M.width L = M.width A := by
  obtain ⟨S, hs⟩ := h L
  obtain ⟨T, ht⟩ := h A
  obtain ⟨p, hp, hb⟩ := split_outside B (S ∪ T)
  have hl := hs p (fun e => hp (Finset.mem_union_left _ e)) hb
  have ha := ht p (fun e => hp (Finset.mem_union_right _ e)) hb
  rw [he, ha] at hl
  exact_mod_cast hl.symm

abbrev VectorAt (S : Finset ℕ) := ℕ × (↥S → ℂ)

def vector (S : Finset ℕ) (L : H.Object) : VectorAt S :=
  (M.width L, sample S (M.row L).coeff)

def letters (S : Finset ℕ) : Finset (VectorAt S) := by
  let _ : Finite ↥M.rows := hf
  exact (Set.finite_range (fun c : ↥M.rows => M.vector S c.property.choose)).toFinset

include h in
theorem mem_letters (S : Finset ℕ) (x : VectorAt S) :
    x ∈ M.letters hf S ↔ ∃ L, M.vector S L = x := by
  rw [letters, Set.Finite.mem_toFinset]
  constructor
  · rintro ⟨c, he⟩
    exact ⟨_, he⟩
  · rintro ⟨L, rfl⟩
    let c := M.code L
    have hc : (M.row c.property.choose).coeff = (M.row L).coeff := c.property.choose_spec
    refine ⟨c, ?_⟩
    change M.vector S c.property.choose = M.vector S L
    rw [vector, vector, M.width_eq h hc, hc]

def targets (B : Type) [Field B] [NumberField B] (S : Finset ℕ) : Finset (VectorAt S) := by
  let _ : Finite (IntermediateField ℚ B) := subfields_finite B
  exact (Set.finite_range fun F : IntermediateField ℚ B =>
    (Module.finrank ℚ F, sample S (fieldRow F))).toFinset

def preview (B : Type) [Field B] [NumberField B] (S : Finset ℕ) (L : H.Object) : Finset ℕ :=
  SumSearch.lengths (M.letters hf S) (targets B S) (M.vector S L) (Module.finrank ℚ B)

variable {S : Finset ℕ} {k : ℕ}

theorem sum_vector (f : Fin k → H.Object) :
    (∑ i, M.vector S (f i)) = (M.weight f, sample S (M.total f).coeff) := by
  change (∑ i, (M.width (f i), sample S (M.row (f i)).coeff)) =
    (∑ i, M.width (f i), sample S (∑ i, (M.row (f i)).coeff))
  rw [map_sum, prod_mk_sum]

omit [IsGalois ℚ B] in
theorem mem_targets (w : ℕ) (a : ↥S → ℂ) :
    (w, a) ∈ targets B S ↔ ∃ F : IntermediateField ℚ B,
      w = Module.finrank ℚ F ∧ a = sample S (fieldRow F) := by
  rw [targets, Set.Finite.mem_toFinset]
  apply exists_congr
  intro F
  change ((Module.finrank ℚ F, sample S (fieldRow F)) = (w, a)) ↔ _
  rw [eq_comm, Prod.mk.injEq]

include h in
theorem mem_preview (L : H.Object) :
    k ∈ M.preview hf B S L ↔ k ≤ Module.finrank ℚ B ∧
      ∃ (f : Fin k → H.Object), (∃ i, f i = L) ∧ ∃ F : IntermediateField ℚ B,
        M.weight f = Module.finrank ℚ F ∧
        sample S (M.total f).coeff = sample S (fieldRow F) := by
  rw [preview, SumSearch.indexed _ _ _ (M.mem_letters h hf S)]
  simp only [M.sum_vector, mem_targets]

include h in
theorem mem_exact (hs : M.Sufficient B S) (L : H.Object) :
    k ∈ M.preview hf B S L ↔ AtLength H L k := by
  rw [M.mem_preview h hf, M.length_iff h]
  constructor
  · rintro ⟨_, f, hi, F, _, he⟩
    exact ⟨f, hi, F, (M.sample_iff hs f F).mp he⟩
  · rintro ⟨f, hi, hp⟩
    refine ⟨(M.bound h f hp).2, f, hi, ?_⟩
    obtain ⟨F, he⟩ := hp
    exact ⟨F, (M.target h f he).1, (M.sample_iff hs f F).mpr he⟩

end Secondgen.Admission.OddURH.WX03.EulerModel

end
