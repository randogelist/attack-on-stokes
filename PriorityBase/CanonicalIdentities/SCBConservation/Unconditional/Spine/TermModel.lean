import SCBConservation.Spine.Deduction

/-!
# Realizing a Boolean diagram

Names denote their rows in the diagram's equality relation. Equal names
have identical rows and agree on both arguments of membership. Every row
has a safe name for each substitution, so universal instantiation loses
no elements of the domain. The truth lemma uses connective depth since
substitution changes names but preserves the depth.
-/

set_option autoImplicit false
namespace SCBConservation.Unconditional

structure Diagram (D : F → Prop) : Prop where
  bot : ¬ D .bot
  imp : ∀ p q : F, D (p.imp q) ↔ (D p → D q)
  all : ∀ (i : ℕ) (p : F), D (.all i p) ↔ ∀ j, F.safe i j p → D (F.sub i j p)
  refl : ∀ i, D (.eqv i i)
  subst : ∀ i j p, F.safe i j p → D (.eqv i j) → D p → D (F.sub i j p)
  cover : ∀ i j (p : F), ∃ k, F.safe i k p ∧ D (.eqv j k)

namespace Diagram
variable {D : F → Prop}

/-- Applying substitution also to the negated formula gives reflection. -/
private theorem relabel (d : Diagram D) (i j : ℕ) (p : F)
    (ok : F.safe i j p) (e : D (.eqv i j)) :
    D p ↔ D (F.sub i j p) := by
  classical
  refine ⟨d.subst i j p ok e, ?_⟩
  intro hs
  by_contra hn
  have hneg : D (.imp p .bot) :=
    (d.imp p .bot).mpr (fun hp => (hn hp).elim)
  have ho : F.safe i j (.imp p .bot) := ⟨ok, trivial⟩
  have hbad : D (.imp (F.sub i j p) .bot) := d.subst i j _ ho e hneg
  exact d.bot ((d.imp _ _).mp hbad hs)

private theorem source (i j : ℕ) : F.subVar i j i = j := by
  simp [F.subVar]

private theorem target (i j : ℕ) : F.subVar i j j = j := by
  by_cases h : j = i
  · subst j
    exact source i i
  · simp [F.subVar, h]

private def row (D : F → Prop) (i k : ℕ) : Prop := D (.eqv i k)

private theorem row_iff (d : Diagram D) (i j : ℕ) :
    row D i = row D j ↔ D (.eqv i j) := by
  constructor
  · intro he
    change row D i j
    rw [he]
    exact d.refl j
  · intro he
    funext k
    apply propext
    have a := d.relabel i j (.eqv i k) trivial he
    have b := d.relabel i j (.eqv j k) trivial he
    simp only [F.sub, source, target] at a b
    exact a.trans b.symm

private theorem mem_left (d : Diagram D) {i j : ℕ} (e : D (.eqv i j)) (k : ℕ) :
    D (.mem i k) ↔ D (.mem j k) := by
  have a := d.relabel i j (.mem i k) trivial e
  have b := d.relabel i j (.mem j k) trivial e
  simp only [F.sub, source, target] at a b
  exact a.trans b.symm

private theorem mem_right (d : Diagram D) {i j : ℕ} (e : D (.eqv i j)) (k : ℕ) :
    D (.mem k i) ↔ D (.mem k j) := by
  have a := d.relabel i j (.mem k i) trivial e
  have b := d.relabel i j (.mem k j) trivial e
  simp only [F.sub, source, target] at a b
  exact a.trans b.symm

private abbrev Rows (D : F → Prop) := { u : ℕ → Prop // ∃ i : ℕ, row D i = u }

private def name (D : F → Prop) (i : ℕ) : Rows D := ⟨row D i, i, rfl⟩

private def world (D : F → Prop) : World where
  carrier := Rows D
  point := name D 0
  rel a b := ∃ i j, row D i = a.val ∧ row D j = b.val ∧ D (.mem i j)

private theorem onto (D : F → Prop) : Function.Surjective (name D) := by
  intro a
  obtain ⟨i, hi⟩ := a.property
  exact ⟨i, Subtype.ext hi⟩

private theorem name_eq (d : Diagram D) (i j : ℕ) :
    name D i = name D j ↔ D (.eqv i j) := by
  constructor
  · intro h
    exact (d.row_iff i j).mp (congrArg (fun x : Rows D => x.val) h)
  · intro h
    exact Subtype.ext ((d.row_iff i j).mpr h)

private theorem name_mem (d : Diagram D) (i j : ℕ) :
    (world D).rel (name D i) (name D j) ↔ D (.mem i j) := by
  constructor
  · rintro ⟨k, l, hk, hl, hkl⟩
    have hki := (d.row_iff k i).mp hk
    have hlj := (d.row_iff l j).mp hl
    exact (d.mem_right hlj i).mp ((d.mem_left hki l).mp hkl)
  · intro h
    exact ⟨i, j, rfl, rfl, h⟩

private def depth : F → ℕ
  | .bot => 0
  | .eqv _ _ => 0
  | .mem _ _ => 0
  | .imp p q => (max (depth p) (depth q)).succ
  | .all _ p => (depth p).succ

private theorem depth_sub (i j : ℕ) (p : F) : depth (F.sub i j p) = depth p := by
  induction p with
  | bot => rfl
  | eqv _ _ => rfl
  | mem _ _ => rfl
  | imp p q ip iq => simp only [F.sub, depth, ip, iq]
  | all k p ih =>
    by_cases h : i = k
    · simp only [F.sub, if_pos h]
    · simp only [F.sub, if_neg h, depth, ih]

private theorem truth (d : Diagram D) (M : World) (ρ : Env M)
    (surj : Function.Surjective ρ)
    (heq : ∀ i j, ρ i = ρ j ↔ D (.eqv i j))
    (hmem : ∀ i j, M.rel (ρ i) (ρ j) ↔ D (.mem i j))
    (n : ℕ) : ∀ p, depth p < n → (eval M p ρ ↔ D p) := by
  induction n with
  | zero =>
    intro p hp
    exact (Nat.not_lt_zero _ hp).elim
  | succ n ih =>
    intro p hp
    cases p with
    | bot => exact ⟨fun h => False.elim h, fun h => (d.bot h).elim⟩
    | eqv i j => exact heq i j
    | mem i j => exact hmem i j
    | imp p q =>
      have h : max (depth p) (depth q) < n := Nat.lt_of_succ_lt_succ hp
      have ip := ih p (Nat.lt_of_le_of_lt (Nat.le_max_left _ _) h)
      have iq := ih q (Nat.lt_of_le_of_lt (Nat.le_max_right _ _) h)
      exact (imp_congr ip iq).trans (d.imp p q).symm
    | all i p =>
      have h : depth p < n := Nat.lt_of_succ_lt_succ hp
      have step (j : ℕ) (ok : F.safe i j p) :
          eval M p (Function.update ρ i (ρ j)) ↔ D (F.sub i j p) :=
        (eval_sub M ρ p i j ok).symm.trans
          (ih (F.sub i j p) (by rw [depth_sub]; exact h))
      constructor
      · intro hall
        apply (d.all i p).mpr
        intro j ok
        exact (step j ok).mp (hall (ρ j))
      · intro hall a
        obtain ⟨j, hj⟩ := surj a
        obtain ⟨k, ok, hjk⟩ := d.cover i j p
        have hka : ρ k = a := ((heq j k).mpr hjk).symm.trans hj
        rw [← hka]
        exact (step k ok).mpr ((d.all i p).mp hall k ok)

/-- The name assignment is onto even for diagrams with just one equality
class. The truth lemma applies also to formulas with free variables. -/
theorem model {D : F → Prop} (d : Diagram D) :
    ∃ (M : World) (ρ : Env M), Function.Surjective ρ ∧ ∀ p, eval M p ρ ↔ D p := by
  refine ⟨world D, name D, onto D, ?_⟩
  intro p
  exact d.truth (world D) (name D) (onto D) d.name_eq d.name_mem
    (depth p).succ p (Nat.lt_succ_self _)

end Diagram
end SCBConservation.Unconditional
