import SO3Transfer.Twist.Spine.Complex

/-!
# Twisted weak transfer in the compact SO(3) model

The rational classification and the positive direction use no external
hypotheses. The complex classification takes SixExponentials explicitly.
The target family is fixed. No quantification over arbitrary reductive
groups or identification with the full automorphic spectrum is intended.
-/
namespace SO3Transfer.Twist
set_option autoImplicit false

/-- Fixed s, one system, one finite exceptional set, local conjugacy. -/
theorem main (h : SixExponentials) (s : ℂ) :
    (∃ P : CompactSystem, ∃ S : Set ℕ, S.Finite ∧
      ∀ p : ℕ, p.Prime → p ∉ S →
        ∃ g : Matrix.SpecialLinearGroup (Fin 2) ℂ,
          P.param p = g * target s p * g⁻¹) ↔
    s = 1 / 2 ∨ s = -(1 / 2) :=
  statement_of_threePrime (threePrime_of_sixExponentials h) s

/-- The equivalent exact-equality version for this one family. -/
theorem catalogue_main (h : SixExponentials) (s : ℂ) :
    (∃ P : CompactSystem, Catalogue.IsTransfer family s P) ↔
    s = 1 / 2 ∨ s = -(1 / 2) :=
  (exact_iff_realizable s).trans (main h s)

/-- The square condition is maximal within this family of twists. -/
theorem classification (h : SixExponentials) : Classification := by
  intro s
  exact (catalogue_main h s).trans (allowed_iff_square s)

/-- Strengthening of the negative direction to finiteness of all hits. -/
theorem finite_main (h : SixExponentials) (s : ℂ)
    (hs : ¬ (s = 1 / 2 ∨ s = -(1 / 2))) (P : CompactSystem) :
    {p : ℕ | p.Prime ∧ MatchAt P s p}.Finite :=
  finite_of_threePrime (threePrime_of_sixExponentials h) s hs P

/-- Even the existence of infinitely many matching primes is equivalent
to agreement at every prime for some (possibly different) system. -/
theorem infinite_iff_all (h : SixExponentials) (s : ℂ) :
    (∃ P : CompactSystem, (Hits P s).Infinite) ↔
      ∃ P : CompactSystem, ∀ p : ℕ, p.Prime → P.param p = target s p := by
  constructor
  · rintro ⟨P, hi⟩
    have hs := allowed_of_infinite (threePrime_of_sixExponentials h) hi
    exact ⟨witness s hs, witness_all s hs⟩
  · rintro ⟨P, hm⟩
    refine ⟨P, infinite_hits ⟨∅, Set.finite_empty, ?_⟩⟩
    intro p hp _
    exact ⟨1, by simp only [one_mul, inv_one, mul_one, hm p hp]⟩

end SO3Transfer.Twist
