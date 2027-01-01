import CollatzDeltaOne.PrimeTransfer.Prices.Harmonic

/-! Terminal source envelopes. Each piece of the rejection interval
has width w, slope b and normalized surviving fraction u. The positive
number v is an upper bound on the inverse 32nd root of b. -/
noncomputable section
namespace CollatzDeltaOne.PrimeTransfer.Prices
open Filter Finset Topology
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 50000

private theorem tangent {x v b : ℝ} (hx : 0 ≤ x) (hv : 0 < v) (hb : 1 ≤ b*v^32) :
    33*x - 32*v ≤ b*x^33 := by
  have aux (y : ℝ) (hy : 0 ≤ y) (n : ℕ) : 1 + (n:ℝ)*(y-1) ≤ y^n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, Nat.cast_succ]
      nlinarith only [mul_le_mul_of_nonneg_right ih hy,
        mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (sq_nonneg (y-1))]
  have h := aux (x/v) (div_nonneg hx hv.le) 33
  have h' := mul_le_mul_of_nonneg_left h hv.le
  have ht : v * (x/v)^33 = x^33 / v^32 := by rw [div_pow, pow_succ v 32]; field_simp
  rw [ht] at h'
  have he : v * (1 + (↑(33:ℕ):ℝ) * (x / v - 1)) = 33*x - 32*v := by
    push_cast
    field_simp
    ring
  rw [he] at h'
  exact h'.trans ((div_le_iff₀ (by positivity)).mpr
    ((le_mul_of_one_le_right (by positivity : 0 ≤ x^33) hb).trans_eq (by ring)))

/-- Finite form of the envelope bound. With s = X/H, a normalized
surviving mass of at least X pays at least X*(X/H)^32. -/
theorem layers {ι : Type*} (I : Finset ι) (w u v b : ι → ℝ)
    {s X H : ℝ} (hs : 0 < s) (hX : X = s*H)
    (hw : ∀ i ∈ I, 0 ≤ w i) (hu : ∀ i ∈ I, 0 ≤ u i)
    (hv : ∀ i ∈ I, 0 < v i) (hb : ∀ i ∈ I, 1 ≤ b i * (v i)^32)
    (hH : ∑ i ∈ I, w i * v i ≤ H) (hU : X ≤ ∑ i ∈ I, w i * u i) :
    X*s^32 ≤ ∑ i ∈ I, w i * (b i * (u i)^33) := by
  have ht (i : ι) (hi : i ∈ I) :
      s^32 * (33 * (w i * u i) - 32*s * (w i * v i)) ≤
        w i * (b i * (u i)^33) := by
    have h := tangent (div_nonneg (hu i hi) hs.le) (hv i hi) (hb i hi)
    have h' := mul_le_mul_of_nonneg_left h (mul_nonneg (hw i hi) (pow_nonneg hs.le 33))
    rw [div_pow] at h'
    calc
      _ = (w i * s^33) * (33 * (u i / s) - 32 * v i) := by
        rw [pow_succ s 32]
        (try field_simp) <;> ring
      _ ≤ (w i * s^33) * (b i * ((u i)^33 / s^33)) := h'
      _ = _ := by (try field_simp) <;> ring
  have hsum := sum_le_sum ht
  rw [← mul_sum, sum_sub_distrib, ← mul_sum, ← mul_sum] at hsum
  refine le_trans ?_ hsum
  rw [mul_comm X]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  linarith only [hX, hU, mul_le_mul_of_nonneg_left hH hs.le]

#print axioms layers

end CollatzDeltaOne.PrimeTransfer.Prices
end
