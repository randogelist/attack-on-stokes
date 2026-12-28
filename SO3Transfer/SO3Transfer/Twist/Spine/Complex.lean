import SO3Transfer.Twist.Spine.Rigidity
import SO3Transfer.Twist.Spine.ThreePrimes

/-!
The only external mathematical input in this module concerns powers of
three distinct primes. It contains no reference to systems or transfer.
-/
namespace SO3Transfer.Twist
set_option autoImplicit false
noncomputable section

/-- For an irrational complex twist there are at most two matching primes
outside the exceptional set of a fixed system. -/
theorem rational_of_three_good_matches (h : ThreePrimeInput)
    {P : CompactSystem} {s : ℂ} {p q r : ℕ}
    (hp : p ∈ Hits P s) (hq : q ∈ Hits P s) (hr : r ∈ Hits P s)
    (ep : p ∉ P.exc) (eq : q ∉ P.exc) (er : r ∉ P.exc)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) :
    ∃ t : ℚ, s = (t : ℂ) := by
  obtain ⟨K, hK, hmem⟩ := fixed_field P
  letI : FiniteDimensional ℚ K := hK
  have ha (l : ℕ) (hl : l ∈ Hits P s) (he : l ∉ P.exc) :
      IsAlgebraic ℚ ((l : ℂ) ^ ((1 : ℂ) / 2 + s)) := by
    apply algebraic_first K hl.1
    rw [← match_value hl.1 hl.2]
    exact hmem l hl.1 he
  obtain ⟨t, ht⟩ := h _ p q r hp.1 hq.1 hr.1 hpq hpr hqr
    (ha p hp ep) (ha q hq eq) (ha r hr er)
  refine ⟨t - 1 / 2, ?_⟩
  push_cast
  linear_combination ht

theorem allowed_of_infinite (h : ThreePrimeInput) {P : CompactSystem} {s : ℂ}
    (hi : (Hits P s).Infinite) : Allowed s := by
  obtain ⟨r, hr⟩ := rational_of_infinite h _ (algebraic_powers_of_hits hi)
  exact allowed_of_shifted_rational hi r hr

theorem finite_of_threePrime (h : ThreePrimeInput) : Finiteness := by
  intro s hs P
  by_contra hi
  exact hs (allowed_of_infinite h hi)

theorem statement_of_finite (hf : Finiteness) : Statement := by
  intro s
  refine ⟨?_, allowed_realizable⟩
  rintro ⟨P, hP⟩
  by_contra h
  exact infinite_hits hP (hf s h P)

theorem statement_of_threePrime (h : ThreePrimeInput) : Statement :=
  statement_of_finite (finite_of_threePrime h)

end
end SO3Transfer.Twist
