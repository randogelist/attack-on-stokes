import SCBConservation.Spine.Deduction
import Mathlib.Data.Countable.Basic
import Mathlib.Data.Nat.Pairing

/-!
# Formula enumeration and fresh variables

The bound on names includes binders. It therefore supplies both a finite
support for the free variables and a safe variable for instantiation.
-/

set_option autoImplicit false

namespace SCBConservation.Unconditional

private def pack (a b : ℕ) : ℕ := Nat.pair a b

private theorem pack_eq {a b c d : ℕ} :
    pack a b = pack c d ↔ a = c ∧ b = d := by
  constructor
  · intro h
    have e : (a, b) = (c, d) := by
      simpa only [pack, Nat.unpair_pair] using congrArg Nat.unpair h
    exact ⟨congrArg Prod.fst e, congrArg Prod.snd e⟩
  · rintro ⟨rfl, rfl⟩
    rfl

/-- Injective numbering of the five constructors of the object language. -/
def formulaCode : F → ℕ
  | .bot => pack 0 0
  | .eqv i j => pack 1 (pack i j)
  | .mem i j => pack 2 (pack i j)
  | .imp p q => pack 3 (pack (formulaCode p) (formulaCode q))
  | .all i p => pack 4 (pack i (formulaCode p))

theorem formulaCode_injective : Function.Injective formulaCode := by
  suffices hi : ∀ p q : F, formulaCode p = formulaCode q → p = q from
    fun _ _ h => hi _ _ h
  intro p
  induction p with
  | bot =>
    intro q h
    cases q <;> simp [formulaCode, pack_eq] at h
    rfl
  | eqv i j =>
    intro q h
    cases q <;> simp [formulaCode, pack_eq] at h
    exact congrArg₂ F.eqv h.1 h.2
  | mem i j =>
    intro q h
    cases q <;> simp [formulaCode, pack_eq] at h
    exact congrArg₂ F.mem h.1 h.2
  | imp p q ip iq =>
    intro r h
    cases r <;> simp [formulaCode, pack_eq] at h
    exact congrArg₂ F.imp (ip _ h.1) (iq _ h.2)
  | all i p ih =>
    intro q h
    cases q <;> simp [formulaCode, pack_eq] at h
    exact congrArg₂ F.all h.1 (ih _ h.2)

theorem formula_countable : Countable F :=
  ⟨⟨formulaCode, formulaCode_injective⟩⟩

private def nameBound : F → ℕ
  | .bot => 0
  | .eqv i j => max i j
  | .mem i j => max i j
  | .imp p q => max (nameBound p) (nameBound q)
  | .all i p => max i (nameBound p)

private theorem above_names (p : F) (x y : ℕ) (h : nameBound p < y) :
    ¬ F.free y p ∧ F.safe x y p := by
  induction p with
  | bot => exact ⟨fun hf => hf, trivial⟩
  | eqv i j =>
    have hi : y ≠ i := ne_of_gt (lt_of_le_of_lt (le_max_left i j) h)
    have hj : y ≠ j := ne_of_gt (lt_of_le_of_lt (le_max_right i j) h)
    exact ⟨fun hf => Or.elim hf hi hj, trivial⟩
  | mem i j =>
    have hi : y ≠ i := ne_of_gt (lt_of_le_of_lt (le_max_left i j) h)
    have hj : y ≠ j := ne_of_gt (lt_of_le_of_lt (le_max_right i j) h)
    exact ⟨fun hf => Or.elim hf hi hj, trivial⟩
  | imp p q ip iq =>
    have hp := ip (lt_of_le_of_lt (le_max_left (nameBound p) (nameBound q)) h)
    have hq := iq (lt_of_le_of_lt (le_max_right (nameBound p) (nameBound q)) h)
    exact ⟨fun hf => Or.elim hf hp.1 hq.1, ⟨hp.2, hq.2⟩⟩
  | all i p ih =>
    have hi : y ≠ i := ne_of_gt (lt_of_le_of_lt (le_max_left i (nameBound p)) h)
    have hp := ih (lt_of_le_of_lt (le_max_right i (nameBound p)) h)
    exact ⟨fun hf => hp.1 hf.2, fun _ => ⟨fun _ => hi, hp.2⟩⟩

theorem free_support (p : F) : ∃ l : List ℕ, ∀ i, F.free i p → i ∈ l := by
  refine ⟨List.range (nameBound p + 1), ?_⟩
  intro i hi
  apply List.mem_range.mpr
  apply Nat.lt_succ_of_le
  exact le_of_not_gt fun h => (above_names p i i h).1 hi

private def listBound : List F → ℕ
  | [] => 0
  | p :: ps => max (nameBound p) (listBound ps)

private theorem bound_of_mem {a : F} {Γ : List F} (h : a ∈ Γ) :
    nameBound a ≤ listBound Γ := by
  induction Γ with
  | nil => cases h
  | cons p ps ih =>
    rcases List.mem_cons.mp h with e | he
    · subst a
      exact le_max_left (nameBound p) (listBound ps)
    · exact (ih he).trans (le_max_right (nameBound p) (listBound ps))

theorem fresh_for (Γ : List F) (p : F) (x : ℕ) :
    ∃ y : ℕ, y ≠ x ∧ (∀ a ∈ Γ, ¬ F.free y a) ∧ ¬ F.free y p ∧ F.safe x y p := by
  let m := max (listBound Γ) (nameBound p)
  let y := max x m + 1
  have hx : x < y := Nat.lt_succ_of_le (le_max_left x m)
  have hm : m < y := Nat.lt_succ_of_le (le_max_right x m)
  have hp := above_names p x y (lt_of_le_of_lt (le_max_right (listBound Γ) (nameBound p)) hm)
  refine ⟨y, ne_of_gt hx, ?_, hp⟩
  intro a ha
  have hΓ := lt_of_le_of_lt (le_max_left (listBound Γ) (nameBound p)) hm
  exact (above_names a x y (lt_of_le_of_lt (bound_of_mem ha) hΓ)).1

private theorem subVar_away {i x y j : ℕ} (hi : i ≠ y) (hj : i ≠ j) :
    i ≠ F.subVar x y j := by
  unfold F.subVar
  split
  · exact hi
  · exact hj

theorem free_sub_away {p : F} {i x y : ℕ} (hi : i ≠ y) (hf : ¬ F.free i p) :
    ¬ F.free i (F.sub x y p) := by
  induction p with
  | bot => exact hf
  | eqv a b =>
    rw [F.sub, F.free]
    exact fun h => Or.elim h
      (subVar_away (x := x) (j := a) hi (fun e => hf (Or.inl e)))
      (subVar_away (x := x) (j := b) hi (fun e => hf (Or.inr e)))
  | mem a b =>
    rw [F.sub, F.free]
    exact fun h => Or.elim h
      (subVar_away (x := x) (j := a) hi (fun e => hf (Or.inl e)))
      (subVar_away (x := x) (j := b) hi (fun e => hf (Or.inr e)))
  | imp p q ip iq =>
    rw [F.sub, F.free]
    exact fun h => Or.elim h
      (ip (fun e => hf (Or.inl e))) (iq (fun e => hf (Or.inr e)))
  | all j p ih =>
    rw [F.sub]
    split
    · exact hf
    · intro h
      exact ih (fun e => hf ⟨h.1, e⟩) h.2

private theorem unchangedVar {x y i : ℕ} (h : x ≠ i) : F.subVar x y i = i := by
  rw [F.subVar, if_neg (Ne.symm h)]

/-- Substitution for a name with no free occurrence is safe and inert. -/
theorem absent_sub {x y : ℕ} {p : F} (h : ¬ F.free x p) :
    F.safe x y p ∧ F.sub x y p = p := by
  induction p with
  | bot => exact ⟨trivial, rfl⟩
  | eqv i j =>
    have hi : x ≠ i := fun e => h (Or.inl e)
    have hj : x ≠ j := fun e => h (Or.inr e)
    exact ⟨trivial, congrArg₂ F.eqv (unchangedVar (y := y) hi) (unchangedVar (y := y) hj)⟩
  | mem i j =>
    have hi : x ≠ i := fun e => h (Or.inl e)
    have hj : x ≠ j := fun e => h (Or.inr e)
    exact ⟨trivial, congrArg₂ F.mem (unchangedVar (y := y) hi) (unchangedVar (y := y) hj)⟩
  | imp p q ip iq =>
    have hp := ip (fun e => h (Or.inl e))
    have hq := iq (fun e => h (Or.inr e))
    exact ⟨⟨hp.1, hq.1⟩, congrArg₂ F.imp hp.2 hq.2⟩
  | all i p ih =>
    by_cases hxi : x = i
    · refine ⟨fun hn => (hn hxi).elim, ?_⟩
      rw [F.sub, if_pos hxi]
    · have hp : ¬ F.free x p := fun e => h ⟨hxi, e⟩
      have hh := ih hp
      refine ⟨fun _ => ⟨fun e => (hp e).elim, hh.1⟩, ?_⟩
      rw [F.sub, if_neg hxi, hh.2]

private theorem reverseVar {x y i : ℕ} (h : y ≠ i) :
    F.subVar y x (F.subVar x y i) = i := by
  by_cases e : i = x
  · subst i
    simp [F.subVar]
  · simp [F.subVar, e, Ne.symm h]

/-- Recover the original formula after a safe instantiation by a fresh name.
The binder cases distinguish stopping at x and passing an unused binder y. -/
theorem reverse_sub {x y : ℕ} {p : F} (h : x ≠ y) (hf : ¬ F.free y p)
    (ok : F.safe x y p) :
    F.safe y x (F.sub x y p) ∧ F.sub y x (F.sub x y p) = p := by
  induction p with
  | bot => exact ⟨trivial, rfl⟩
  | eqv i j =>
    have hi : y ≠ i := fun e => hf (Or.inl e)
    have hj : y ≠ j := fun e => hf (Or.inr e)
    exact ⟨trivial, congrArg₂ F.eqv (reverseVar (x := x) hi) (reverseVar (x := x) hj)⟩
  | mem i j =>
    have hi : y ≠ i := fun e => hf (Or.inl e)
    have hj : y ≠ j := fun e => hf (Or.inr e)
    exact ⟨trivial, congrArg₂ F.mem (reverseVar (x := x) hi) (reverseVar (x := x) hj)⟩
  | imp p q ip iq =>
    have hp := ip (fun e => hf (Or.inl e)) ok.1
    have hq := iq (fun e => hf (Or.inr e)) ok.2
    exact ⟨⟨hp.1, hq.1⟩, congrArg₂ F.imp hp.2 hq.2⟩
  | all i p ih =>
    by_cases hxi : x = i
    · rw [F.sub, if_pos hxi]
      exact absent_sub hf
    by_cases hyi : y = i
    · subst i
      have hn : ¬ F.free x p := fun e => (ok h).1 e rfl
      rw [F.sub, if_neg h, (absent_sub (y := y) hn).2]
      exact absent_sub hf
    have hn : ¬ F.free y p := fun e => hf ⟨hyi, e⟩
    have hp := ih hn (ok hxi).2
    rw [F.sub, if_neg hxi]
    refine ⟨fun _ => ⟨fun _ => hxi, hp.1⟩, ?_⟩
    rw [F.sub, if_neg hyi, hp.2]

end SCBConservation.Unconditional
