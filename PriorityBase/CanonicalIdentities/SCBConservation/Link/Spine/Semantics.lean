import Mathlib.SetTheory.ZFC.Basic
import SCBConservation.core

/-!
Semantic soundness in the universe of ZF sets. The project's World
requires a carrier in Type 0. ZFSet.{0} lives in Type 1. We interpret the
same syntax and proof rules at that larger type, without resizing either
universe or postulating a countable externally well-founded model.
-/
set_option autoImplicit false
namespace SCBConservation.Link.Universe

abbrev V := ZFSet.{0}
abbrev EnvV := ℕ → V

def AdjV (u : V) : Prop :=
  (∃ x : V, x ∈ u ∧ ∀ z : V, ¬ z ∈ x) ∧
  ∀ x y : V, x ∈ u ∧ y ∈ u → ∃ b : V, b ∈ u ∧ ∀ z : V, z ∈ b ↔ (z ∈ x ∨ z = y)

def sat : F → EnvV → Prop
  | .bot, _ => False
  | .eqv i j, ρ => ρ i = ρ j
  | .mem i j, ρ => ρ i ∈ ρ j
  | .imp p q, ρ => sat p ρ → sat q ρ
  | .all i p, ρ => ∀ a : V, sat p (Function.update ρ i a)

theorem sat_neg (ρ : EnvV) (p : F) :
    sat p.neg ρ ↔ ¬ sat p ρ := by
  change (sat p ρ → False) ↔ ¬ sat p ρ
  exact Iff.rfl

theorem sat_conj (ρ : EnvV) (p q : F) :
    sat (p.conj q) ρ ↔ (sat p ρ ∧ sat q ρ) := by
  classical
  rw [F.conj, sat_neg, sat, sat_neg]
  constructor
  · intro hn
    refine ⟨?_, ?_⟩
    · by_contra hp
      exact hn (fun h => (hp h).elim)
    · by_contra hq
      exact hn (fun _ => hq)
  · exact fun h k => k h.1 h.2

theorem sat_bi (ρ : EnvV) (p q : F) :
    sat (p.bi q) ρ ↔ (sat p ρ ↔ sat q ρ) := by
  rw [F.bi, sat_conj, sat, sat]
  exact ⟨fun h => ⟨h.1, h.2⟩, fun h => ⟨h.mp, h.mpr⟩⟩

theorem sat_ex (ρ : EnvV) (i : ℕ) (p : F) :
    sat (F.ex i p) ρ ↔ ∃ a : V, sat p (Function.update ρ i a) := by
  classical
  rw [F.ex, sat_neg, sat]
  constructor
  · intro hn
    by_contra h
    exact hn fun a => (sat_neg _ _).mpr (fun ha => h ⟨a, ha⟩)
  · rintro ⟨a, ha⟩ h
    exact (sat_neg _ _).mp (h a) ha

theorem sat_agree (p : F) (ρ σ : EnvV)
    (h : ∀ i, F.free i p → ρ i = σ i) : sat p ρ ↔ sat p σ := by
  induction p generalizing ρ σ with
  | bot => exact Iff.rfl
  | eqv i j =>
    have hi := h i (Or.inl rfl)
    have hj := h j (Or.inr rfl)
    simp only [sat, hi, hj]
  | mem i j =>
    have hi := h i (Or.inl rfl)
    have hj := h j (Or.inr rfl)
    simp only [sat, hi, hj]
  | imp p q ip iq =>
    exact imp_congr (ip ρ σ (fun i hi => h i (Or.inl hi))) (iq ρ σ (fun i hi => h i (Or.inr hi)))
  | all i p ih =>
    refine forall_congr' fun a => ih (Function.update ρ i a) (Function.update σ i a) ?_
    intro j hj
    by_cases he : j = i
    · subst j
      simp
    rw [Function.update_of_ne he, Function.update_of_ne he]
    exact h j ⟨he, hj⟩

theorem sat_disj (ρ : EnvV) (p q : F) :
    sat (p.disj q) ρ ↔ (sat p ρ ∨ sat q ρ) := by
  classical
  rw [F.disj, sat, sat_neg]
  constructor
  · intro h
    by_cases hp : sat p ρ
    · exact Or.inl hp
    · exact Or.inr (h hp)
  · rintro (hp | hq) hn
    · exact (hn hp).elim
    · exact hq

theorem update_swap (ρ : EnvV) (x i : ℕ) (a b : V)
    (hxi : x ≠ i) :
    Function.update (Function.update ρ x a) i b =
      Function.update (Function.update ρ i b) x a := by
  funext k
  by_cases hk : k = x
  · subst k
    simp [Function.update, hxi]
  · by_cases hki : k = i
    · subst k
      simp [Function.update, hk]
    · simp [Function.update, hk, hki]

private theorem read_subVar (ρ : EnvV) (x y i : ℕ) :
    ρ (F.subVar x y i) = Function.update ρ x (ρ y) i := by
  unfold F.subVar
  by_cases hi : i = x
  · subst i
    simp [Function.update]
  · simp [Function.update, hi]

/-- Changing the value assigned to a variable absent from the free
variables of a formula preserves its truth. -/
theorem sat_fresh (ρ : EnvV) (p : F) (x : ℕ) (a : V)
    (h : ¬ F.free x p) : sat p (Function.update ρ x a) ↔ sat p ρ := by
  apply sat_agree p (Function.update ρ x a) ρ
  intro i hi
  have hix : i ≠ x := by
    intro e
    subst i
    exact h hi
  rw [Function.update_of_ne hix]

/-- The semantics of capture-free variable substitution. -/
theorem sat_sub (ρ : EnvV) (p : F) (x y : ℕ)
    (h : F.safe x y p) :
    sat (F.sub x y p) ρ ↔ sat p (Function.update ρ x (ρ y)) := by
  induction p generalizing ρ with
  | bot => simp only [F.sub, sat]
  | eqv i j => simp only [F.sub, sat, read_subVar ρ x y]
  | mem i j => simp only [F.sub, sat, read_subVar ρ x y]
  | imp p q ihp ihq =>
    rw [F.safe] at h
    simp only [F.sub, sat, ihp ρ h.1, ihq ρ h.2]
  | all i p ih =>
    rw [F.sub]
    by_cases hxi : x = i
    · rw [if_pos hxi]
      have hf : ¬ F.free x (.all i p) := by
        rw [F.free]
        exact fun e => e.1 hxi
      exact (sat_fresh ρ (.all i p) x (ρ y) hf).symm
    · rw [if_neg hxi]
      rw [F.safe] at h
      obtain ⟨hc, hp⟩ := h hxi
      simp only [sat]
      refine forall_congr' fun a => ?_
      rw [update_swap ρ x i (ρ y) a hxi]
      have hs := ih (Function.update ρ i a) hp
      by_cases hy : y = i
      · have hn : ¬ F.free x p := fun e => hc e hy
        exact hs.trans ((sat_fresh (Function.update ρ i a) p x
          (Function.update ρ i a y) hn).trans
          (sat_fresh (Function.update ρ i a) p x (ρ y) hn).symm)
      · rw [Function.update_of_ne hy] at hs
        exact hs

/-- Soundness of the original finite Hilbert judgment at this carrier. -/
theorem valid {T : Theory} {p : F} (h : Proves T p)
    (hT : ∀ q : F, T q → ∀ ρ : EnvV, sat q ρ) (ρ : EnvV) : sat p ρ := by
  classical
  revert ρ
  induction h with
  | base h => exact hT _ h
  | k a b => exact fun _ ha _ => ha
  | s a b c => exact fun _ hab hac ha => hab ha (hac ha)
  | classicalDN a =>
    intro ρ
    change (¬ ¬ sat a ρ) → sat a ρ
    exact Classical.byContradiction
  | dist x a b => exact fun _ h₁ h₂ v => h₁ v (h₂ v)
  | constAll x a hf =>
    intro ρ ha v
    exact (sat_fresh ρ a x v hf).mpr ha
  | spec x y a ok =>
    intro ρ ha
    exact (sat_sub ρ a x y ok).mpr (ha (ρ y))
  | eqRefl x => exact fun _ => rfl
  | replaceEq x y a ok =>
    intro ρ he ha
    apply (sat_sub ρ a x y ok).mpr
    change ρ x = ρ y at he
    rw [← he, Function.update_eq_self]
    exact ha
  | mp _ _ h₁ h₂ => exact fun ρ => h₁ ρ (h₂ ρ)
  | gen x _ ih => exact fun ρ v => ih (Function.update ρ x v)

end SCBConservation.Link.Universe
