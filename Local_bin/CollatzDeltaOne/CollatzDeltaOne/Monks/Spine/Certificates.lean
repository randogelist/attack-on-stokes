import CollatzDeltaOne.Monks.Spine.Contradiction

namespace CollatzDeltaOne.Monks

open CollatzDensity (OrdinaryTerminates)

set_option autoImplicit false

/-- Single-scale certificate. All numerical hypotheses are finite.
The conclusion is simultaneous for the indicated positive units modulo 3. -/
theorem finite_certificate {J u m T R : ℕ} (hj : 0 < J) (hum : u ≤ m)
    (hd : 4 * 16^m ≤ J * (indices (16^m) T).card)
    (he : 2^u * (exceptions J (16^m) T R).card < 2^m) :
    ∀ n : ℕ, 0 < n → n % 3 ≠ 0 → J*n ≤ 16^u → OrdinaryTerminates n := by
  intro n hn hu hx
  by_contra hb
  have hf : BadUnit n := ⟨hn, hu, hb⟩
  exact (not_lt_of_ge (obstruction hj hf hx hum hd R)) he

/-- Every length-g window contains a witnessed term. Since g^k ≤ M, this
is the finite gap condition from equation (29) in the progression note. -/
def GapWitnesses : Prop :=
  ∀ k : ℕ, 2 ≤ k → ∃ M T g : ℕ, k ≤ M ∧ 0 < g ∧ g^k ≤ M ∧
    ∀ b : ℕ, b + g ≤ M → ∃ i : ℕ, b ≤ i ∧ i < b + g ∧ hitBy T (apTerm i)

/-- Solving the progression supplies the gap witnesses with g=1. -/
theorem gaps_of_progression (h : Progression) : GapWitnesses := by
  intro k hk
  obtain ⟨T, ht⟩ := finite_deadline (Finset.range k) apTerm (fun i _ => h i)
  refine ⟨k, T, 1, le_rfl, Nat.zero_lt_one, ?_, ?_⟩
  · rw [one_pow]
    omega
  · intro b hb
    exact ⟨b, le_rfl, Nat.lt_succ_self b, ht b (Finset.mem_range.mpr hb)⟩

end CollatzDeltaOne.Monks
