import RoyalCourtWOB.Spine.Cylinders

/-! Resolve finitely many requirements at one level by shrinking only
the two affected cylinders. Previously met requirements persist. -/
namespace RoyalCourtWOB.Fusion

open FiniteRoute
set_option autoImplicit false

abbrev Boxes (n : ℕ) := Word n → Cell
abbrev Task (n : ℕ) := Word n × Word n × Fin n

variable {n : ℕ}

def Refines (Y X : Boxes n) : Prop :=
  ∀ i, body (Y i) ⊆ body (X i)

def Meets (R : ℕ → Set Edge) (X : Boxes n) (t : Task n) : Prop :=
  t.1 ≠ t.2.1 → Avoids (R t.2.2.val) (X t.1) (X t.2.1)

theorem Meets.restrict {R : ℕ → Set Edge} {X Y : Boxes n} {t : Task n}
    (h : Meets R X t) (sub : Refines Y X) : Meets R Y t := by
  intro hne x hx y hy
  exact h hne x (sub _ hx) y (sub _ hy)

variable {R : ℕ → Set Edge}

theorem one_task (hc : ∀ m, IsClosed (R m)) (hf : ∀ m, Functional (R m))
    (X : Boxes n) (t : Task n) : ∃ Y, Refines Y X ∧ Meets R Y t := by
  rcases t with ⟨i,j,k⟩
  by_cases hij : i = j
  · exact ⟨X, fun _ => Set.Subset.rfl, fun h => (h hij).elim⟩
  obtain ⟨u,v,hu,hv,ha⟩ := shrink_pair (hc k.val) (hf k.val) (X i) (X j)
  let Y : Boxes n := fun z => if z = i then u else if z = j then v else X z
  refine ⟨Y, ?_, ?_⟩
  · intro z
    by_cases h : z = i
    · subst z
      simpa [Y] using hu
    by_cases h' : z = j
    · subst z
      simpa [Y, Ne.symm hij] using hv
    · simp [Y, h, h']
  · intro _
    change Avoids (R k.val) (Y i) (Y j)
    simpa [Y, Ne.symm hij] using ha

theorem finite_tasks (hc : ∀ m, IsClosed (R m)) (hf : ∀ m, Functional (R m))
    (X : Boxes n) (ts : List (Task n)) :
    ∃ Y, Refines Y X ∧ ∀ t ∈ ts, Meets R Y t := by
  induction ts with
  | nil => exact ⟨X, fun _ => Set.Subset.rfl, by simp⟩
  | cons t ts ih =>
    obtain ⟨Y, hY, good⟩ := ih
    obtain ⟨Z, hZ, last⟩ := one_task hc hf Y t
    refine ⟨Z, fun i _ hh => hY i (hZ i hh), ?_⟩
    intro s hs
    rcases List.mem_cons.mp hs with he | hm
    · subst s
      exact last
    · exact (good s hm).restrict hZ

def parentWord (z : Word (n+1)) : Word n :=
  fun i => z ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩

def children (X : Boxes n) : Boxes (n+1) :=
  fun i => narrow (n+1) (X (parentWord i))

def Next (R : ℕ → Set Edge) (X : Boxes n) (Y : Boxes (n+1)) : Prop :=
  Refines Y (children X) ∧ ∀ t, Meets R Y t

theorem next_exists (hc : ∀ m, IsClosed (R m)) (hf : ∀ m, Functional (R m))
    (X : Boxes n) : ∃ Y, Next R X Y := by
  classical
  obtain ⟨Y, hy, h⟩ := finite_tasks hc hf (children X)
    (Finset.univ : Finset (Task (n+1))).toList
  exact ⟨Y, hy, fun t => h t (by simp)⟩

/-- All objects at one level have natural codes. Minimize over those
codes with a total fallback on an empty collection of solutions. -/
noncomputable def selectCode {α : Type} [Encodable α] (fallback : α)
    (P : α → Prop) : α := by
  classical
  let read : ℕ → α := fun k => (Encodable.decode k : Option α).getD fallback
  exact if h : ∃ k, P (read k) then read (Nat.find h) else fallback

theorem selectCode_spec {α : Type} [Encodable α] (fallback : α) (P : α → Prop)
    (h : ∃ a, P a) : P (selectCode fallback P) := by
  classical
  let read : ℕ → α := fun k => (Encodable.decode k : Option α).getD fallback
  have he : ∃ k, P (read k) := by
    obtain ⟨a, ha⟩ := h
    exact ⟨Encodable.encode a, by simpa [read] using ha⟩
  change P (if hh : ∃ k, P (read k) then read (Nat.find hh) else fallback)
  rw [dif_pos he]
  exact Nat.find_spec he

noncomputable def frames (R : ℕ → Set Edge) : (m : ℕ) → Boxes m
  | 0 => fun _ => stem 0 (fun _ => false)
  | m + 1 => selectCode (children (frames R m)) (Next R (frames R m))

theorem frames_step (hc : ∀ m, IsClosed (R m)) (hf : ∀ m, Functional (R m))
    (m : ℕ) : Next R (frames R m) (frames R (m+1)) := by
  change Next R (frames R m) (selectCode (children (frames R m)) (Next R (frames R m)))
  exact selectCode_spec _ _ (next_exists hc hf (frames R m))

end RoyalCourtWOB.Fusion
