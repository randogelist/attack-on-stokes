import Mathlib

/-! The mixed-triple condition is pointwise on the full power set.
The carrier may have any cardinality. -/
set_option autoImplicit false
namespace RoyalCourtContinuum
noncomputable section
universe u

def MixedBits (a b c : Prop) : Prop :=
  ¬ (a ∧ b ∧ c) ∧ ¬ (¬ a ∧ ¬ b ∧ ¬ c)

variable {α : Type u}

def MixedTriple (A B C : Set α) : Prop :=
  ∀ i, MixedBits (i ∈ A) (i ∈ B) (i ∈ C)

def Admissible (c : Set α → Prop) : Prop :=
  ∀ A B C, MixedTriple A B C → MixedBits (c A) (c B) (c C)

structure Color (α : Type u) where
  bit : Set α → Prop
  zero : ¬ bit ∅
  admissible : Admissible bit

theorem mixed_repeat (a b : Prop) : MixedBits a a b ↔ (b ↔ ¬ a) := by
  constructor
  · intro h
    exact ⟨fun hb ha => h.1 ⟨ha, ha, hb⟩,
      fun hna => Classical.byContradiction fun hnb => h.2 ⟨hna, hna, hnb⟩⟩
  · intro h
    exact ⟨fun t => h.mp t.2.2 t.1, fun t => t.2.2 (h.mpr t.1)⟩

theorem Admissible.neg {c : Set α → Prop} (hc : Admissible c) (A : Set α) :
    c Aᶜ ↔ ¬ c A := by
  apply (mixed_repeat _ _).mp
  apply hc A A Aᶜ
  intro i
  exact (mixed_repeat _ _).mpr Iff.rfl

theorem Admissible.both {c : Set α → Prop} (hc : Admissible c)
    {A B : Set α} (ha : c A) (hb : c B) : c (A ∩ B) := by
  have hm : MixedTriple A B (A ∩ B)ᶜ :=
    fun _ => ⟨fun t => t.2.2 ⟨t.1,t.2.1⟩, fun t => t.2.2 (fun p => t.1 p.1)⟩
  by_contra hn
  exact (hc A B _ hm).1 ⟨ha,hb,(hc.neg _).mpr hn⟩

theorem Color.mono (c : Color α) {A B : Set α} (ha : c.bit A) (hab : A ⊆ B) :
    c.bit B := by
  by_contra hb
  have hi := c.admissible.both ha ((c.admissible.neg B).mpr hb)
  have he : A ∩ Bᶜ = ∅ :=
    Set.ext fun _ => ⟨fun h => h.2 (hab h.1), False.elim⟩
  rw [he] at hi
  exact c.zero hi

def Color.base (c : Color α) : Filter α where
  sets := {A | c.bit A}
  univ_sets := by
    have hu := (c.admissible.neg ∅).mpr c.zero
    rw [Set.compl_empty] at hu
    exact hu
  sets_of_superset := fun {_ _} ha hs => c.mono ha hs
  inter_sets := fun {_ _} ha hb => c.admissible.both ha hb

def Color.point (c : Color α) : Ultrafilter α :=
  Ultrafilter.ofComplNotMemIff c.base (by
    intro A
    change (¬ c.bit Aᶜ) ↔ c.bit A
    rw [c.admissible.neg A, not_not])

theorem large_inter {U : Ultrafilter α} {A B : Set α} (ha : A ∈ U) (hb : B ∈ U) :
    A ∩ B ∈ U := U.toFilter.inter_sets ha hb

theorem large_mono {U : Ultrafilter α} {A B : Set α} (ha : A ∈ U) (hab : A ⊆ B) :
    B ∈ U := U.toFilter.sets_of_superset ha hab

def readout (U : Ultrafilter α) : Color α where
  bit A := A ∈ U
  zero := Ultrafilter.empty_notMem
  admissible := by
    intro A B C hm
    constructor
    · intro t
      obtain ⟨i,hi⟩ := Ultrafilter.nonempty_of_mem (large_inter t.1 (large_inter t.2.1 t.2.2))
      exact (hm i).1 hi
    · intro t
      obtain ⟨i,hi⟩ := Ultrafilter.nonempty_of_mem (large_inter
        (Ultrafilter.compl_mem_iff_notMem.mpr t.1) (large_inter
          (Ultrafilter.compl_mem_iff_notMem.mpr t.2.1)
          (Ultrafilter.compl_mem_iff_notMem.mpr t.2.2)))
      exact (hm i).2 hi

@[simp] theorem point_readout (U : Ultrafilter α) : (readout U).point = U :=
  Ultrafilter.ext fun _ => Iff.rfl

@[simp] theorem readout_point (c : Color α) : readout c.point = c := by
  cases c
  rfl

def colorEquiv (α : Type u) : Color α ≃ Ultrafilter α where
  toFun := Color.point
  invFun := readout
  left_inv := readout_point
  right_inv := point_readout

/-- An admissible normalized bit is evaluation by a unique Mathlib ultrafilter. -/
theorem ROYAL_COURT_ULTRAFILTER_CLASSIFICATION (c : Set α → Prop) :
    (¬ c ∅ ∧ Admissible c) ↔ ∃! U : Ultrafilter α, ∀ A, c A ↔ A ∈ U := by
  constructor
  · rintro ⟨hz,ha⟩
    let d : Color α := ⟨c,hz,ha⟩
    exact ⟨d.point,fun _ => Iff.rfl,fun _ h => Ultrafilter.ext fun A => (h A).symm⟩
  · rintro ⟨U,hu,_⟩
    have he : c = (readout U).bit := funext fun A => propext (hu A)
    rw [he]
    exact ⟨(readout U).zero, (readout U).admissible⟩

end
end RoyalCourtContinuum
