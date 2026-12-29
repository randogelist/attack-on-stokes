import SCBConservation.Unconditional.Spine.Henkin

/-!
The truth lemma initially uses just one naming assignment. Every finite
list of free parameters can be universally closed by the Hilbert rule.
This step is needed for open separation and replacement axioms.
-/

set_option autoImplicit false
namespace SCBConservation.Unconditional

private theorem close_parameters {M : World} {ρ : Env M}
    (ht : ∀ p : F, Proves ZFC p → eval M p ρ)
    (l : List ℕ) :
    ∀ p : F, Proves ZFC p → (∀ i, F.free i p → i ∈ l) → Holds M p := by
  induction l with
  | nil =>
    intro p hp hf
    have hc : p.Closed := by
      intro i hi
      have h := hf i hi
      cases h
    exact holds_of_closed hc ρ (ht p hp)
  | cons i l ih =>
    intro p hp hf
    have ha : Holds M (.all i p) := by
      apply ih (.all i p) (.gen i hp)
      intro j hj
      exact (List.mem_cons.mp (hf j hj.2)).resolve_left hj.1
    intro σ
    have h : eval M p (Function.update σ i (σ i)) := ha σ (σ i)
    rw [Function.update_eq_self] at h
    exact h

theorem model_of_finite_context {Γ : List F} (hc : Cons Γ) :
    ∃ (M : World) (ρ : Env M), Function.Surjective ρ ∧ Models M ZFC ∧
      ∀ p ∈ Γ, eval M p ρ := by
  obtain ⟨D, hd, ht, hΓ⟩ := henkin hc
  obtain ⟨M, ρ, honto, htruth⟩ := hd.model
  have he (p : F) (hp : Proves ZFC p) : eval M p ρ :=
    (htruth p).mpr (ht p hp)
  refine ⟨M, ρ, honto, ?_, fun p hp => (htruth p).mpr (hΓ p hp)⟩
  intro p hp
  obtain ⟨l, hl⟩ := free_support p
  exact close_parameters he l p (.base hp) hl

/-- A nonderivable formula has a counterexample in a countable model.
No consistency assumption is needed. The witness assignment is onto. -/
theorem countable_countermodel {p : F} (hn : ¬ Proves ZFC p) :
    ∃ (M : World) (ρ : Env M), Function.Surjective ρ ∧ Models M ZFC ∧
      ¬ eval M p ρ := by
  have hc : Cons [p.neg] := by
    intro hb
    have hnn : Der [] p.neg.neg := Der.ded (Γ := []) (p := p.neg) (q := .bot) hb
    exact hn (Der.dne (Γ := []) (p := p) hnn)
  obtain ⟨M, ρ, he, hm, hf⟩ := model_of_finite_context hc
  have hneg : eval M p.neg ρ := hf p.neg (List.mem_cons.mpr (Or.inl rfl))
  exact ⟨M, ρ, he, hm, (eval_neg M ρ p).mp hneg⟩

theorem countable_complete {p : F}
    (h : ∀ M : World, Countable M.carrier → Models M ZFC → Holds M p) :
    Proves ZFC p := by
  classical
  by_contra hn
  obtain ⟨M, ρ, he, hm, hneg⟩ := countable_countermodel hn
  exact hneg (h M he.countable hm ρ)

/-- Completeness for the actual inductive proof predicate of the project. -/
theorem base_completeness : BaseCompleteness := by
  intro p _ h
  exact countable_complete (p := p) (fun M _ hm => h M hm)

end SCBConservation.Unconditional
