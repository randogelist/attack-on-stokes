import Mathlib.Algebra.Group.Defs
import Mathlib.Data.Finset.Union
import Mathlib.Data.Fintype.Powerset

/-!
# WX-03. Finite search for a disjoint cover of a subgroup

The input is a finite collection of available subsets of a group.
Search its powerset once, without ordering the subsets or using
multiple copies of an available subset. The output for a prescribed
subset is the set of all possible numbers of selected objects.
-/

set_option autoImplicit false

namespace Secondgen.Admission.OddURH.WX03.ExactCover

variable {G : Type} [Group G] [DecidableEq G]

def unionOf (C : Finset (Finset G)) : Finset G := C.biUnion id

omit [Group G] in
theorem mem_unionOf {C : Finset (Finset G)} {x : G} :
    x ∈ unionOf C ↔ ∃ B ∈ C, x ∈ B := Finset.mem_biUnion

/-- Every element occurs in exactly one chosen subset. Nonemptiness
and closure under quotients make the union a subgroup. -/
def Exact (C : Finset (Finset G)) : Prop :=
  C.Nonempty ∧ (∀ B ∈ C, B.Nonempty) ∧
    (∀ B ∈ C, ∀ E ∈ C, ∀ x ∈ B, x ∈ E → B = E) ∧
    ∀ x ∈ unionOf C, ∀ y ∈ unionOf C, x * y⁻¹ ∈ unionOf C

instance (C : Finset (Finset G)) : Decidable (Exact C) := by
  unfold Exact
  infer_instance

def covers (D : Finset (Finset G)) : Finset (Finset (Finset G)) :=
  D.powerset.filter Exact

def lengths (D : Finset (Finset G)) (B : Finset G) : Finset ℕ :=
  ((covers D).filter (fun C => B ∈ C)).image Finset.card

theorem mem_lengths {D : Finset (Finset G)} {B : Finset G} {k : ℕ} :
    k ∈ lengths D B ↔ ∃ C : Finset (Finset G), C ⊆ D ∧ B ∈ C ∧ Exact C ∧ C.card = k := by
  simp only [lengths, covers, Finset.mem_image, Finset.mem_filter, Finset.mem_powerset]
  constructor
  · rintro ⟨C, ⟨⟨hs, he⟩, hb⟩, hk⟩
    exact ⟨C, hs, hb, he, hk⟩
  · rintro ⟨C, hs, hb, he, hk⟩
    exact ⟨C, ⟨⟨hs, he⟩, hb⟩, hk⟩

variable {k : ℕ}

def listed (b : Fin k → Finset G) : Finset (Finset G) := Finset.univ.image b

omit [Group G] in
theorem mem_listed {b : Fin k → Finset G} {B : Finset G} :
    B ∈ listed b ↔ ∃ i, b i = B := by simp [listed]

omit [Group G] in
theorem listed_card {b : Fin k → Finset G} (hi : Function.Injective b) :
    (listed b).card = k := by
  rw [listed, Finset.card_image_of_injective _ hi, Finset.card_univ, Fintype.card_fin]

/-- Recover an ordering of the chosen sets. In the application we
can now reserve the slot of B for the prescribed object itself. -/
theorem indexed {D : Finset (Finset G)} {B : Finset G} :
    k ∈ lengths D B ↔ ∃ b : Fin k → Finset G, (∀ i, b i ∈ D) ∧
      (∃ i, b i = B) ∧ Function.Injective b ∧ Exact (listed b) := by
  constructor
  · intro h
    obtain ⟨C, hs, hb, he, rfl⟩ := mem_lengths.mp h
    let e : Fin C.card ≃ ↥C := (Fintype.equivFinOfCardEq (Fintype.card_coe C)).symm
    let b : Fin C.card → Finset G := fun i => (e i).val
    have hC : listed b = C := by
      ext E
      rw [mem_listed]
      constructor
      · rintro ⟨i, rfl⟩
        exact (e i).property
      · intro hx
        exact ⟨e.symm ⟨E, hx⟩, congrArg Subtype.val (e.apply_symm_apply _)⟩
    have hB : B ∈ listed b := by rwa [hC]
    refine ⟨b, fun i => hs (e i).property, mem_listed.mp hB, ?_, ?_⟩
    · exact fun _ _ hij => e.injective (Subtype.ext hij)
    · rwa [hC]
  · rintro ⟨b, hd, hb, hi, he⟩
    refine mem_lengths.mpr ⟨listed b, ?_, mem_listed.mpr hb, he, listed_card hi⟩
    intro E hE
    obtain ⟨i, rfl⟩ := mem_listed.mp hE
    exact hd i

end Secondgen.Admission.OddURH.WX03.ExactCover
