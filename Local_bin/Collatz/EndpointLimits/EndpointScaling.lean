import EndpointFinite

set_option autoImplicit false

noncomputable section

namespace AdaptiveEndpoint

open scoped BigOperators
attribute [local instance] Classical.propDecidable

theorem fibreMoment_smul (s : Finset ℕ) (w : ℕ → ℝ) (e : ℕ → ℕ)
    (f : ℕ → ℝ) (z : ℕ) (a : ℝ) :
    fibreMoment s w e (fun i => a * f i) z = a * fibreMoment s w e f z := by
  unfold fibreMoment
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem fibreMean_smul (s : Finset ℕ) (w : ℕ → ℝ) (e : ℕ → ℕ)
    (f : ℕ → ℝ) (z : ℕ) (a : ℝ) :
    fibreMean s w e (fun i => a * f i) z = a * fibreMean s w e f z := by
  unfold fibreMean
  rw [fibreMoment_smul]
  ring

theorem positivePart_smul_nonneg (a b : ℝ) (ha : 0 ≤ a) :
    max (a * b) 0 = a * max b 0 := by
  by_cases hb : 0 ≤ b
  · rw [max_eq_left (mul_nonneg ha hb), max_eq_left hb]
  · have hb' : b ≤ 0 := le_of_not_ge hb
    rw [max_eq_right (mul_nonpos_of_nonneg_of_nonpos ha hb'),
      max_eq_right hb', mul_zero]

theorem endpointSquare_smul_nonneg (s : Finset ℕ) (w : ℕ → ℝ)
    (e : ℕ → ℕ) (f : ℕ → ℝ) (a : ℝ) (ha : 0 ≤ a) :
    endpointSquare s w e (fun i => a * f i) = a ^ 2 * endpointSquare s w e f := by
  unfold endpointSquare
  simp_rw [fibreMean_smul, positivePart_smul_nonneg a _ ha]
  have hsum :
      (∑ z ∈ s.image e,
        fibreMass s w e z * (a * max (fibreMean s w e f z) 0) ^ 2) =
      a ^ 2 * (∑ z ∈ s.image e,
        fibreMass s w e z * (max (fibreMean s w e f z) 0) ^ 2) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro z _
    ring
  rw [hsum]
  ring

/-- Positive homogeneity of the exact normalized endpoint certificate,
including the zero total-mass case. -/
theorem endpointEpsilon_smul_nonneg (s : Finset ℕ) (w : ℕ → ℝ)
    (e : ℕ → ℕ) (f : ℕ → ℝ) (a : ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (ha : 0 ≤ a) :
    endpointEpsilon s w e (fun i => a * f i) = a * endpointEpsilon s w e f := by
  have hscaled := endpointEpsilon_sq s w e (fun i => a * f i) hw
  have horiginal := endpointEpsilon_sq s w e f hw
  have hsquare := endpointSquare_smul_nonneg s w e f a ha
  have hleft := endpointEpsilon_nonneg s w e (fun i => a * f i)
  have hright : 0 ≤ a * endpointEpsilon s w e f :=
    mul_nonneg ha (endpointEpsilon_nonneg s w e f)
  have heq : endpointEpsilon s w e (fun i => a * f i) ^ 2 =
      (a * endpointEpsilon s w e f) ^ 2 := by
    rw [hscaled, hsquare, mul_pow, horiginal]
  nlinarith

end AdaptiveEndpoint
