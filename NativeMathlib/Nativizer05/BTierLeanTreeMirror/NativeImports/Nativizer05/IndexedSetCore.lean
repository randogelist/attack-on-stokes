import Init

set_option autoImplicit false

namespace BTierLeanTreeMirror.NativeImports.Nativizer05.IndexedSetCore

universe u v

abbrev Pred (α : Type u) := α → Prop

def range {ι : Sort v} {α : Type u} (f : ι → α) : Pred α :=
  fun x => ∃ y, f y = x

def sUnion {α : Type u} (S : Pred (Pred α)) : Pred α :=
  fun a => ∃ t, S t ∧ t a

def sInter {α : Type u} (S : Pred (Pred α)) : Pred α :=
  fun a => ∀ t, S t → t a

def iUnion {ι : Sort v} {α : Type u} (s : ι → Pred α) : Pred α :=
  sUnion (range s)

def iInter {ι : Sort v} {α : Type u} (s : ι → Pred α) : Pred α :=
  sInter (range s)

theorem mem_iUnion {ι : Sort v} {α : Type u} {x : α}
    {s : ι → Pred α} : iUnion s x ↔ ∃ i, s i x :=
  ⟨fun ⟨_, ⟨⟨a, t_eq⟩, h⟩⟩ => ⟨a, t_eq.symm ▸ h⟩,
    fun ⟨a, h⟩ => ⟨s a, ⟨⟨a, rfl⟩, h⟩⟩⟩

theorem mem_iInter {ι : Sort v} {α : Type u} {x : α}
    {s : ι → Pred α} : iInter s x ↔ ∀ i, s i x :=
  ⟨fun h a => h (s a) ⟨a, rfl⟩,
    fun h _ ⟨a, eq⟩ => eq ▸ h a⟩

theorem finiteTraces_exhaust {D : Type u} {W : Type v}
    (trace : W → D) (cost : W → Nat) :
    iUnion (fun k : Nat => fun a : D => ∃ x : W, trace x = a ∧ cost x ≤ k) =
      range trace := by
  apply funext
  intro a
  apply propext
  constructor
  · intro h
    cases mem_iUnion.mp h with
    | intro k hk =>
      cases hk with
      | intro x hx => exact ⟨x, hx.1⟩
  · intro h
    cases h with
    | intro x hx => exact mem_iUnion.mpr ⟨cost x, x, hx, Nat.le_refl _⟩

def subset {D : Type u} (A B : Pred D) : Prop :=
  ∀ ⦃x : D⦄, A x → B x

def union {D : Type u} (A B : Pred D) : Pred D :=
  fun x => A x ∨ B x

def diff {D : Type u} (A B : Pred D) : Pred D :=
  fun x => A x ∧ ¬ B x

def compl {D : Type u} (A : Pred D) : Pred D :=
  fun x => ¬ A x

def univ (D : Type u) : Pred D := fun _ => True

theorem subset_union_diff {D : Type u} (W A : Pred D) :
    subset W (union A (diff W A)) := by
  intro x hx
  classical
  by_cases ha : A x
  · exact Or.inl ha
  · exact Or.inr ⟨hx, ha⟩

theorem compl_subset_compl {D : Type u} {A R : Pred D}
    (h : subset A R) : subset (compl R) (compl A) :=
  fun {_} hx ha => hx (h ha)

theorem diff_subset_compl {D : Type u} (R A : Pred D) :
    subset (diff R A) (compl A) :=
  fun {_} hx => hx.2

theorem univ_diff_eq_compl {D : Type u} (A : Pred D) :
    diff (univ D) A = compl A := by
  apply funext
  intro x
  apply propext
  exact ⟨fun h => h.2, fun h => ⟨True.intro, h⟩⟩

theorem range_subset_of_lift {D : Type u} {X Y : Type v}
    (f : X → D) (g : Y → D)
    (lift : ∀ ⦃a : D⦄, (∃ x, f x = a) → ∃ y, g y = a) :
    subset (range f) (range g) :=
  fun {_} h => lift h

end BTierLeanTreeMirror.NativeImports.Nativizer05.IndexedSetCore
