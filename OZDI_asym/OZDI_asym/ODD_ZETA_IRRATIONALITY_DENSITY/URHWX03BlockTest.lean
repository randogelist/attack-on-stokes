import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWX03Blocks

/-!
# WX-03. Exact cover test at a common level

Only full, internally distinct blocks may be used. Keep their available
supports once each. The finite search sees these supports, while the
reconstruction chooses actual selected objects and reserves the given
object for its own support.
-/

set_option autoImplicit false
noncomputable section

namespace Secondgen.Admission.OddURH.WX03.BlockModel

open TheEndOfRH
open scoped Classical

variable {H : StripLFamily} (M : BlockModel H) {n : ℕ} [NeZero n]

def Fits (n : ℕ) : Prop := ∀ L j, (M.labels L j).q ∣ n

variable (hn : M.Fits n)

def lift (L : H.Object) (j : Fin (M.width L)) : DirichletCharacter ℂ n :=
  (M.labels L j).raise (hn L j)

def Good (L : H.Object) : Prop :=
  (∀ j, (M.labels L j).Full) ∧ Function.Injective (M.lift hn L)

def support (L : H.Object) : Finset (DirichletCharacter ℂ n) :=
  ExactCover.support (M.lift hn L)

variable {k : ℕ} (f : Fin k → H.Object)

theorem passes_iff :
    M.Passes f ↔ (∀ i, M.Good hn (f i)) ∧
      Function.Injective (fun i => M.support hn (f i)) ∧
      ExactCover.Exact (ExactCover.listed (fun i => M.support hn (f i))) := by
  let e := M.orderSlots f
  let a := fun i => M.lift hn (f i)
  have hd : ∀ t, (M.flat f t).q ∣ n := fun t => hn (f (e t).1) (e t).2
  have hf : (∀ t, (M.flat f t).Full) ↔ ∀ i j, (M.labels (f i) j).Full := by
    constructor
    · intro h i j
      have hu := h (e.symm ⟨i, j⟩)
      change (M.labels (f (e (e.symm ⟨i, j⟩)).1) (e (e.symm ⟨i, j⟩)).2).Full at hu
      rwa [Equiv.apply_symm_apply] at hu
    · exact fun h t => h (e t).1 (e t).2
  have hg := ExactCover.grouped_iff (r := fun i => M.width (f i)) a e (fun i => M.pos (f i))
  rw [Passes, Descent.independent (M.flat f) (Descent.divides_level (M.flat f)) hd]
  constructor
  · rintro ⟨hk, hfull, hi, hq⟩
    obtain ⟨hin, hdist, he⟩ := hg.mp ⟨hk, hi, hq⟩
    exact ⟨fun i => ⟨hf.mp hfull i, hin i⟩, hdist, he⟩
  · rintro ⟨h, hdist, he⟩
    obtain ⟨hk, hi, hq⟩ := hg.mpr ⟨fun i => (h i).2, hdist, he⟩
    exact ⟨hk, hf.mpr (fun i => (h i).1), hi, hq⟩

/-- This is finite even when many selected objects represent the
same set. Constructing it may require information about the family. -/
def catalogue : Finset (Finset (DirichletCharacter ℂ n)) :=
  Finset.univ.filter fun B => ∃ L, M.Good hn L ∧ M.support hn L = B

omit [NeZero n] in
theorem mem_catalogue {B : Finset (DirichletCharacter ℂ n)} :
    B ∈ M.catalogue hn ↔ ∃ L, M.Good hn L ∧ M.support hn L = B := by
  simp only [catalogue, Finset.mem_filter, Finset.mem_univ, true_and]

def lengths (L : H.Object) : Finset ℕ :=
  ExactCover.lengths (M.catalogue hn) (M.support hn L)

/-- A bad presentation cannot borrow the place of a good presentation
with the same support. This is why Good L appears outside the search. -/
theorem length_test (L : H.Object) :
    AtLength H L k ↔ M.Good hn L ∧ k ∈ M.lengths hn L := by
  rw [M.length_iff L, lengths, ExactCover.indexed]
  constructor
  · rintro ⟨g, ⟨i, hi⟩, hp⟩
    obtain ⟨hg, hd, he⟩ := (M.passes_iff hn g).mp hp
    have hL : M.Good hn L := by rw [← hi]; exact hg i
    refine ⟨hL, fun j => M.support hn (g j), ?_, ⟨i, congrArg (M.support hn) hi⟩, hd, he⟩
    exact fun j => (M.mem_catalogue hn).mpr ⟨g j, hg j, rfl⟩
  · rintro ⟨hL, b, hb, ⟨i, hi⟩, hd, he⟩
    have choose_slot (j : Fin k) : ∃ A : H.Object,
        (b j = M.support hn L → A = L) ∧ M.Good hn A ∧ M.support hn A = b j := by
      by_cases hj : b j = M.support hn L
      · exact ⟨L, fun _ => rfl, hL, hj.symm⟩
      · obtain ⟨A, ha, heq⟩ := (M.mem_catalogue hn).mp (hb j)
        exact ⟨A, fun h => (hj h).elim, ha, heq⟩
    choose g hg using choose_slot
    refine ⟨g, ⟨i, (hg i).1 hi⟩, (M.passes_iff hn g).mpr ⟨fun j => (hg j).2.1, ?_⟩⟩
    rw [show (fun j => M.support hn (g j)) = b from funext fun j => (hg j).2.2]
    exact ⟨hd, he⟩

include hn in
theorem size_bound (hp : M.Passes f) : (∑ i, M.width (f i)) ≤ n.totient := by
  have hd : ∀ t, (M.flat f t).q ∣ n :=
    fun t => hn (f (M.orderSlots f t).1) (M.orderSlots f t).2
  have hi := ((Descent.independent (M.flat f) (Descent.divides_level (M.flat f)) hd).mp hp).2.2.1
  have hu := Fintype.card_le_of_injective _ hi
  rw [Fintype.card_fin, M.size f, ← Nat.card_eq_fintype_card,
    DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ n] at hu
  exact hu

include hn in
theorem length_bound {L : H.Object} (h : AtLength H L k) : k ≤ n.totient := by
  obtain ⟨g, _, hp⟩ := (M.length_iff L).mp h
  refine le_trans ?_ (M.size_bound hn g hp)
  have hpos (i : Fin k) : 1 ≤ M.width (g i) := M.pos (g i)
  simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => hpos i)

end Secondgen.Admission.OddURH.WX03.BlockModel

end
