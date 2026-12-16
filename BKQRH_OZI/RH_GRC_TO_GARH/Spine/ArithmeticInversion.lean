import Mathlib
namespace RH_GRC_TO_GARH

/-- Prime exclusion on a product, in indicator form. -/
theorem exclusion_indicator (p a b : ℕ) (hp : Nat.Prime p) :
    (if p ∣ a * b then (0 : ℝ) else 1) =
      (if p ∣ a then 0 else 1) * (if p ∣ b then 0 else 1) := by
  by_cases ha : p ∣ a <;> by_cases hb : p ∣ b <;> simp [hp.dvd_mul, ha, hb]

/-- Finite convolution exclusion on an arbitrary pair of finite carriers. -/
theorem finite_exclusion_mul
    (p : ℕ) (hp : Nat.Prime p) (S T : Finset ℕ)
    (A B : ℕ → ℝ) :
    (∑ a ∈ S, ∑ b ∈ T,
      (if p ∣ a * b then (0 : ℝ) else 1) * (A a * B b)) =
    (∑ a ∈ S, (if p ∣ a then (0 : ℝ) else 1) * A a) *
    (∑ b ∈ T, (if p ∣ b then (0 : ℝ) else 1) * B b) := by
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro a ha
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b hb
  rw [exclusion_indicator p a b hp]
  ring

/-- Inclusion-exclusion for two arbitrary cutoff predicates. -/
theorem cutoff_two (P Q : Prop) [Decidable P] [Decidable Q] :
    (if P ∧ Q then (1 : ℝ) else 0) =
      1 - (if ¬ P then 1 else 0) - (if ¬ Q then 1 else 0) +
      (if ¬ P ∧ ¬ Q then 1 else 0) := by
  by_cases hP : P <;> by_cases hQ : Q <;> simp [hP,hQ]

/-- Finite valuation boxes distinguish a point via coordinate differences.
The box evaluation is abstract; the actual summation adapter is separate. -/
theorem cutoff_difference (P Q : Prop) [Decidable P] [Decidable Q]
    (h : P → Q) :
    (if Q then (1 : ℝ) else 0) - (if P then 1 else 0) =
      (if Q ∧ ¬ P then 1 else 0) := by
  by_cases hp : P
  · simp [hp, h hp]
  · by_cases hq : Q <;> simp [hp,hq]

/-- Multiple-sum inversion receiver with the actual inversion identity
left as a hypothesis, not a claim of analytic inversion. -/
theorem multiples_inversion_receiver
    (A C : ℕ → ℝ) (mu : ℕ → ℝ)
    (hInv : ∀ n : ℕ, 0 < n → A n = ∑' d : ℕ, mu d * C (n*d))
    (hC : ∀ n : ℕ, 0 < n → C n = 0)
    (hmu : mu 0 = 0) :
    ∀ n : ℕ, 0 < n → A n = 0 := by
  intro n hn
  rw [hInv n hn]
  have hz : (fun d : ℕ => mu d * C (n*d)) = fun _ => 0 := by
    funext d
    by_cases hd : d = 0
    · simp [hd,hmu]
    · rw [hC (n*d) (Nat.mul_pos hn (Nat.pos_of_ne_zero hd)), mul_zero]
  rw [hz, tsum_zero]

theorem discrete_escape (f : ℕ → ℂ)
    (hEscape : ∃ n, f n ≠ 0)
    (hStable : ∀ n, f n = 0 → f (n+1) = 0) : f 0 ≠ 0 := by
  intro hz
  have hall : ∀ n : ℕ, f n = 0 := by
    intro n
    induction n with
    | zero => exact hz
    | succ n ih => exact hStable n ih
  obtain ⟨n, hn⟩ := hEscape
  exact hn (hall n)

#print axioms exclusion_indicator
#print axioms finite_exclusion_mul
#print axioms cutoff_two
#print axioms cutoff_difference
#print axioms multiples_inversion_receiver
#print axioms discrete_escape
end RH_GRC_TO_GARH
