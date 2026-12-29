import Mathlib.Logic.Function.Basic
import Mathlib.Data.Set.Basic

/-!
First-order language with equality and membership. Variables are numbered.
Every free variable of an axiom scheme is implicitly universally quantified.
World.carrier can be a nonstandard model, even an externally ill-founded one.
-/
set_option autoImplicit false
namespace SCBConservation

inductive F where
  | bot
  | eqv (x y : ℕ)
  | mem (x y : ℕ)
  | imp (p q : F)
  | all (x : ℕ) (p : F)
  deriving DecidableEq

namespace F
def neg (p : F) : F := .imp p .bot
def disj (p q : F) : F := .imp p.neg q
def conj (p q : F) : F := (F.imp p q.neg).neg
def bi (p q : F) : F := (p.imp q).conj (q.imp p)
def ex (x : ℕ) (p : F) : F := (F.all x p.neg).neg

def free (x : ℕ) : F → Prop
  | .bot => False
  | .eqv i j => x = i ∨ x = j
  | .mem i j => x = i ∨ x = j
  | .imp p q => free x p ∨ free x q
  | .all i p => x ≠ i ∧ free x p

def Closed (p : F) : Prop := ∀ x, ¬ free x p
end F

abbrev Theory := F → Prop
structure World where
  carrier : Type
  point : carrier
  rel : carrier → carrier → Prop
abbrev Env (M : World) := ℕ → M.carrier

def eval (M : World) : F → Env M → Prop
  | .bot, _ => False
  | .eqv i j, ρ => ρ i = ρ j
  | .mem i j, ρ => M.rel (ρ i) (ρ j)
  | .imp p q, ρ => eval M p ρ → eval M q ρ
  | .all i p, ρ => ∀ a : M.carrier, eval M p (Function.update ρ i a)

def Holds (M : World) (p : F) : Prop := ∀ ρ : Env M, eval M p ρ
def Models (M : World) (T : Theory) : Prop := ∀ p : F, T p → Holds M p
def Entails (T : Theory) (p : F) : Prop := ∀ M : World, Models M T → Holds M p

theorem eval_neg (M : World) (ρ : Env M) (p : F) :
    eval M p.neg ρ ↔ ¬ eval M p ρ := by
  change (eval M p ρ → False) ↔ ¬ eval M p ρ
  exact Iff.rfl

theorem eval_conj (M : World) (ρ : Env M) (p q : F) :
    eval M (p.conj q) ρ ↔ (eval M p ρ ∧ eval M q ρ) := by
  classical
  rw [F.conj, eval_neg, eval, eval_neg]
  constructor
  · intro hn
    refine ⟨?_, ?_⟩
    · by_contra hp
      exact hn (fun h => (hp h).elim)
    · by_contra hq
      exact hn (fun _ => hq)
  · exact fun h k => k h.1 h.2

theorem eval_bi (M : World) (ρ : Env M) (p q : F) :
    eval M (p.bi q) ρ ↔ (eval M p ρ ↔ eval M q ρ) := by
  rw [F.bi, eval_conj, eval, eval]
  exact ⟨fun h => ⟨h.1, h.2⟩, fun h => ⟨h.mp, h.mpr⟩⟩

theorem eval_ex (M : World) (ρ : Env M) (i : ℕ) (p : F) :
    eval M (F.ex i p) ρ ↔ ∃ a : M.carrier, eval M p (Function.update ρ i a) := by
  classical
  rw [F.ex, eval_neg, eval]
  constructor
  · intro hn
    by_contra h
    exact hn fun a => (eval_neg _ _ _).mpr (fun ha => h ⟨a, ha⟩)
  · rintro ⟨a, ha⟩ h
    exact (eval_neg _ _ _).mp (h a) ha

theorem eval_agree (M : World) (p : F) (ρ σ : Env M)
    (h : ∀ i, F.free i p → ρ i = σ i) : eval M p ρ ↔ eval M p σ := by
  induction p generalizing ρ σ with
  | bot => exact Iff.rfl
  | eqv i j =>
    have hi := h i (Or.inl rfl)
    have hj := h j (Or.inr rfl)
    simp only [eval, hi, hj]
  | mem i j =>
    have hi := h i (Or.inl rfl)
    have hj := h j (Or.inr rfl)
    simp only [eval, hi, hj]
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

theorem holds_of_closed {M : World} {p : F} (hc : p.Closed) (ρ : Env M)
    (h : eval M p ρ) : Holds M p :=
  fun σ => (eval_agree M p ρ σ (fun i hi => (hc i hi).elim)).mp h

end SCBConservation
