import SCBConservation.Spine.Substitution
import SCBConservation.Spine.SetTheory
import SCBConservation.Spine.Continuum

/-!
A finite Hilbert derivation over a first-order membership theory.
Schemes have universally interpreted parameters, so generalization
does not act on an undischarged local assumption.
-/
set_option autoImplicit false
namespace SCBConservation

def extend (T : Theory) (a : F) : Theory := fun p => T p ∨ p = a
def ZFC_CH : Theory := extend ZFC CH
def ZFC_GCH : Theory := extend ZFC GCH

/-- This is a syntactic inductive judgment. No semantic consequence
or infinitary rule is a constructor. -/
inductive Proves (T : Theory) : F → Prop where
  | base {p : F} (h : T p) : Proves T p
  | k (p q : F) : Proves T (.imp p (.imp q p))
  | s (p q r : F) : Proves T
      (.imp (.imp p (.imp q r)) (.imp (.imp p q) (.imp p r)))
  | classicalDN (p : F) : Proves T (.imp p.neg.neg p)
  | dist (x : ℕ) (p q : F) : Proves T
      (.imp (.all x (.imp p q)) (.imp (.all x p) (.all x q)))
  | constAll (x : ℕ) (p : F) (fresh : ¬ F.free x p) :
      Proves T (.imp p (.all x p))
  | spec (x y : ℕ) (p : F) (ok : F.safe x y p) :
      Proves T (.imp (.all x p) (F.sub x y p))
  | eqRefl (x : ℕ) : Proves T (.eqv x x)
  | replaceEq (x y : ℕ) (p : F) (ok : F.safe x y p) :
      Proves T (.imp (.eqv x y) (.imp p (F.sub x y p)))
  | mp {p q : F} (h : Proves T (.imp p q)) (hp : Proves T p) : Proves T q
  | gen (x : ℕ) {p : F} (h : Proves T p) : Proves T (.all x p)

namespace Proves
variable {T U : Theory} {p : F}

theorem weaken (h : Proves T p) (inc : ∀ q, T q → U q) : Proves U p := by
  induction h with
  | base h => exact .base (inc _ h)
  | k a b => exact .k a b
  | s a b c => exact .s a b c
  | classicalDN a => exact .classicalDN a
  | dist x a b => exact .dist x a b
  | constAll x a hf => exact .constAll x a hf
  | spec x y a ok => exact .spec x y a ok
  | eqRefl x => exact .eqRefl x
  | replaceEq x y a ok => exact .replaceEq x y a ok
  | mp _ _ h₁ h₂ => exact .mp h₁ h₂
  | gen x _ ih => exact .gen x ih

theorem extendBy (h : Proves T p) (a : F) : Proves (extend T a) p :=
  h.weaken (fun _ hx => Or.inl hx)

/-- Proof terms for the canonical presentation, independent of completeness. -/
theorem identity (T : Theory) (p : F) : Proves T (p.imp p) :=
  .mp (.mp (.s p (p.imp p) p) (.k p (p.imp p))) (.k p p)

theorem pair {q : F} (hp : Proves T p) (hq : Proves T q) :
    Proves T (p.conj q) := by
  let a := p.imp q.neg
  have ap : Proves T (a.imp p) := .mp (.k p a) hp
  have aq : Proves T (a.imp q) := .mp (.k q a) hq
  have an : Proves T (a.imp q.neg) := .mp (.mp (.s a p q.neg) (identity T a)) ap
  exact .mp (.mp (.s a q .bot) an) aq

theorem selfBi (T : Theory) (p : F) : Proves T (p.bi p) :=
  pair (identity T p) (identity T p)

/-- Soundness, including the two rules that actually use substitution. -/
theorem sound (h : Proves T p) : Entails T p := by
  classical
  intro M hm
  induction h with
  | base h => exact hm _ h
  | k a b => exact fun _ ha _ => ha
  | s a b c => exact fun _ hab hac ha => hab ha (hac ha)
  | classicalDN a =>
    intro ρ
    change (¬ ¬ eval M a ρ) → eval M a ρ
    exact Classical.byContradiction
  | dist x a b => exact fun _ h₁ h₂ v => h₁ v (h₂ v)
  | constAll x a hf =>
    intro ρ ha v
    exact (eval_fresh M ρ a x v hf).mpr ha
  | spec x y a ok =>
    intro ρ ha
    exact (eval_sub M ρ a x y ok).mpr (ha (ρ y))
  | eqRefl x => exact fun _ => rfl
  | replaceEq x y a ok =>
    intro ρ he ha
    apply (eval_sub M ρ a x y ok).mpr
    change ρ x = ρ y at he
    rw [← he, Function.update_eq_self]
    exact ha
  | mp _ _ h₁ h₂ => exact fun ρ => h₁ ρ (h₂ ρ)
  | gen x _ ih => exact fun ρ v => ih (Function.update ρ x v)

end Proves

theorem models_extend {M : World} {T : Theory} {a : F} (h : Models M T)
    (ha : Holds M a) : Models M (extend T a) := by
  intro p hp
  rcases hp with ht | he
  · exact h p ht
  · exact he.symm ▸ ha

/-- Only the base-theory direction of first-order completeness is needed.
The package does not treat the syntactic judgment as semantic validity. -/
def BaseCompleteness : Prop := ∀ p : F, p.Closed → Entails ZFC p → Proves ZFC p

end SCBConservation
