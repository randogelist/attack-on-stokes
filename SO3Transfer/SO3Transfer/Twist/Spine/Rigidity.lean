import SO3Transfer.Twist.Spine.Moments
import SO3Transfer.Twist.Frontend
import SO3Transfer.Twist.Spine.Weights

/-!
The entire rational case is independent of the transcendence input.
An infinite matching set suffices at every step.
-/
namespace SO3Transfer.Twist
set_option autoImplicit false
noncomputable section

/-- All good matches use the same coefficient field and degree bound. -/
theorem spectral_data {P : CompactSystem} {s : ℂ} (hi : (Hits P s).Infinite) :
    ∃ K : IntermediateField ℚ ℂ, FiniteDimensional ℚ K ∧
      {p : ℕ | p.Prime ∧ weight p (1 / 2 + s) ∈ K ∧
        ‖weight p (1 / 2 + s)‖ ≤ (p : ℝ) + 1}.Infinite := by
  obtain ⟨K, hK, hmem⟩ := fixed_field P
  refine ⟨K, hK, Set.Infinite.mono ?_ (hi.sdiff P.finite_exc)⟩
  rintro p ⟨⟨hp, hm⟩, he⟩
  refine ⟨hp, ?_, ?_⟩
  · rw [← match_value hp hm]
    exact hmem p hp he
  · rw [← match_value hp hm]
    exact eigen_bound P p hp he

theorem allowed_of_shifted_rational {P : CompactSystem} {s : ℂ}
    (hi : (Hits P s).Infinite) (r : ℚ) (hr : 1 / 2 + s = (r : ℂ)) :
    Allowed s := by
  obtain ⟨K, hK, hs⟩ := spectral_data hi
  letI : FiniteDimensional ℚ K := hK
  rw [hr] at hs
  have hw : {p : ℕ | p.Prime ∧ weight p (r : ℂ) ∈ K}.Infinite := by
    refine Set.Infinite.mono ?_ hs
    rintro p ⟨hp, hm, _⟩
    exact ⟨hp, hm⟩
  obtain ⟨k, hk⟩ := integral_of_weights K r hw
  obtain ⟨p, hp, _, hb⟩ := hs.nonempty
  rw [hk] at hb
  have he := hr.trans hk
  rcases integral_weight_bound hp k hb with h | h
  · right
    rw [h, Int.cast_zero] at he
    linear_combination he
  · left
    rw [h, Int.cast_one] at he
    linear_combination he

theorem allowed_of_rational_hits (q : ℚ) {P : CompactSystem}
    (hi : (Hits P (q : ℂ)).Infinite) : Allowed (q : ℂ) := by
  refine allowed_of_shifted_rational hi (1 / 2 + q) ?_
  push_cast <;> ring

theorem rational_finite (q : ℚ) (hq : ¬ Allowed (q : ℂ)) (P : CompactSystem) :
    (Hits P (q : ℂ)).Finite := by
  by_contra hi
  exact hq (allowed_of_rational_hits q hi)

theorem rational_iff (q : ℚ) : Realizable (q : ℂ) ↔ Allowed (q : ℂ) := by
  refine ⟨?_, allowed_realizable⟩
  rintro ⟨P, hP⟩
  exact allowed_of_rational_hits q (infinite_hits hP)

theorem algebraic_powers_of_hits {P : CompactSystem} {s : ℂ}
    (hi : (Hits P s).Infinite) :
    {p : ℕ | p.Prime ∧ IsAlgebraic ℚ ((p : ℂ) ^ ((1 : ℂ) / 2 + s))}.Infinite := by
  obtain ⟨K, hK, hs⟩ := spectral_data hi
  letI : FiniteDimensional ℚ K := hK
  refine Set.Infinite.mono ?_ hs
  rintro p ⟨hp, hw, _⟩
  exact ⟨hp, algebraic_first K hp hw⟩

/-- For rational exponents the corrected statement has no hypothesis. -/
theorem rational_main (q : ℚ) :
    (∃ P : CompactSystem, Transfers P (q : ℂ)) ↔
      (q : ℂ) = 1 / 2 ∨ (q : ℂ) = -(1 / 2) :=
  rational_iff q

/-- The same result in the catalogue's exact-equality predicate. -/
theorem rational_catalogue (q : ℚ) :
    (∃ P : CompactSystem, Catalogue.IsTransfer family (q : ℂ) P) ↔
      (q : ℂ) = 1 / 2 ∨ (q : ℂ) = -(1 / 2) :=
  (exact_iff_realizable _).trans (rational_iff q)

end
end SO3Transfer.Twist
