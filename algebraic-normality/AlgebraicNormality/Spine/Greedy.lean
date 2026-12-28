import AlgebraicNormality.Spine.Core

/-! Greedy selection of disjoint intervals from finite sets of starts. -/
namespace AlgebraicNormality.Analytic
open Finset
set_option autoImplicit false

def separated (k i j : ℕ) : Prop := i + k ≤ j ∨ j + k ≤ i

/-- Each previously selected interval can exclude at most one candidate. -/
private theorem availableStart (k : ℕ) (Q A : Finset ℕ) (f : ℕ → ℕ)
    (hcard : Q.card < A.card)
    (hsep : ∀ i ∈ A, ∀ j ∈ A, i ≠ j → separated (2 * k) i j) :
    ∃ i ∈ A, ∀ p ∈ Q, separated k i (f p) := by
  classical
  by_contra h
  have hex : ∀ i : ℕ, ∃ p, i ∈ A → p ∈ Q ∧ ¬ separated k i (f p) := by
    intro i
    by_cases hi : i ∈ A
    · have hbad : ¬ ∀ p ∈ Q, separated k i (f p) :=
        fun hall => h ⟨i, hi, hall⟩
      obtain ⟨p, hp⟩ := not_forall.mp hbad
      have hpQ : p ∈ Q := by
        by_contra hp'
        exact hp (fun hmem => (hp' hmem).elim)
      exact ⟨p, fun _ => ⟨hpQ, fun hs => hp (fun _ => hs)⟩⟩
    · exact ⟨0, fun hi' => (hi hi').elim⟩
  choose g hg using hex
  apply (not_le_of_gt hcard)
  apply Finset.card_le_card_of_injOn g
  · intro i hi
    exact (hg i hi).1
  · intro i hi j hj he
    by_contra hne
    have hij := hsep i hi j hj hne
    have h₁ := (hg i hi).2
    have h₂ := (hg j hj).2
    rw [he] at h₁
    unfold separated at hij h₁ h₂
    omega

/-- Choose one start per label so that all length-`k` intervals are disjoint. -/
theorem chooseSeparated (k : ℕ) (Q : Finset ℕ) (S : ℕ → Finset ℕ)
    (hlarge : ∀ q ∈ Q, Q.card ≤ (S q).card)
    (hsep : ∀ q ∈ Q, ∀ i ∈ S q, ∀ j ∈ S q, i ≠ j → separated (2 * k) i j) :
    ∃ f : ℕ → ℕ, (∀ q ∈ Q, f q ∈ S q) ∧
      (∀ q ∈ Q, ∀ p ∈ Q, q ≠ p → separated k (f q) (f p)) := by
  classical
  induction Q using Finset.induction_on with
  | empty => exact ⟨fun _ => 0, by simp, by simp⟩
  | @insert q Q hq ih =>
    have hsize : ∀ p ∈ insert q Q, Q.card < (S p).card := by
      intro p hp
      have h := hlarge p hp
      rw [card_insert_of_notMem hq] at h
      exact h
    obtain ⟨f, hf, hd⟩ := ih
      (fun p hp => (hsize p (mem_insert.mpr (Or.inr hp))).le)
      (fun p hp => hsep p (mem_insert.mpr (Or.inr hp)))
    obtain ⟨i, hi, hs⟩ := availableStart k Q (S q) f
      (hsize q (mem_insert_self _ _)) (hsep q (mem_insert_self _ _))
    have hne : ∀ p ∈ Q, p ≠ q := by
      intro p hp he
      exact hq (he ▸ hp)
    refine ⟨fun p => if p = q then i else f p, ?_, ?_⟩
    · intro p hp
      rcases mem_insert.mp hp with he | hp'
      · subst p
        simpa using hi
      · simpa only [if_neg (hne p hp')] using hf p hp'
    · intro p hp r hr hpr
      rcases mem_insert.mp hp with he | hp'
      · subst p
        have hr' := (mem_insert.mp hr).resolve_left (Ne.symm hpr)
        simpa only [if_pos (rfl : q = q), if_neg (Ne.symm hpr)] using hs r hr'
      · rcases mem_insert.mp hr with he | hr'
        · subst r
          have hrev : separated k (f p) i := by
            rcases hs p hp' with h | h
            · exact Or.inr h
            · exact Or.inl h
          simpa only [if_neg hpr, if_pos (rfl : q = q)] using hrev
        · simpa only [if_neg (hne p hp'), if_neg (hne r hr')] using hd p hp' r hr' hpr

end AlgebraicNormality.Analytic
