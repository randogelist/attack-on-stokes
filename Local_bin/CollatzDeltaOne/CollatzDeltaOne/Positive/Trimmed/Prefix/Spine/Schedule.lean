import CollatzDeltaOne.Positive.Trimmed.Prefix.Spine.Search

/-!
The first successful test is bounded by the first time capturing all hits.
The first time is searchable with a finite budget. The second uses the
unbounded hit set in its definition and carries no effective time guarantee.
-/
namespace CollatzDeltaOne.Positive.Trimmed.PrefixSchedule
set_option autoImplicit false

def Schedules (c : ℕ) (σ τ : ℕ → ℕ) : Prop :=
  First c σ ∧ Monotone τ ∧
  (∀ X T : ℕ, τ X ≤ T ↔ witnessed X T = Inverse.hits X) ∧
  (∀ X : ℕ, σ X ≤ τ X) ∧
  (∀ X B : ℕ, search c X B = if σ X ≤ B then some (σ X) else none) ∧
  ∀ X T : ℕ, τ X ≤ T → ∀ Y : ℕ, 0 < Y → Y ≤ X →
    witnessed Y T = Inverse.hits Y ∧ Y < c * (witnessed Y T).card

theorem schedules_iff (c : ℕ) :
    Counts c ↔ ∃ σ τ : ℕ → ℕ, Schedules c σ τ := by
  constructor
  · intro hc
    obtain ⟨σ,hσ,_⟩ := (first_iff c).mp hc
    obtain ⟨τ,hτ,he⟩ := exact_time
    refine ⟨σ,τ,hσ,hτ,he,?_,search_spec hσ,?_⟩
    · intro X
      apply (hσ.2 X (τ X)).mpr
      exact check_of_exact hc ((he X (τ X)).mp le_rfl)
    · intro X T ht Y hy hyx
      have hh := restrict_exact hyx ((he X T).mp ht)
      refine ⟨hh, ?_⟩
      rw [hh, hits_count]
      exact hc Y hy
  · rintro ⟨σ,τ,h⟩
    apply (counts_iff_check c).mpr
    intro X
    exact ⟨σ X, (h.1.2 X (σ X)).mp le_rfl⟩

theorem positive_iff_schedules :
    CollatzDensity.COLLATZ_POSITIVE_NATURAL_DENSITY ↔
      ∃ c : ℕ, 0 < c ∧ ∃ σ τ : ℕ → ℕ, Schedules c σ τ := by
  rw [positive_iff_counts]
  exact exists_congr fun c => and_congr_right fun _ => schedules_iff c

#print axioms exact_time
#print axioms positive_iff_schedules
end CollatzDeltaOne.Positive.Trimmed.PrefixSchedule
