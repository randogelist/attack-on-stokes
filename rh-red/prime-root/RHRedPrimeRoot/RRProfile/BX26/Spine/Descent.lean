import RHRedPrimeRoot.RRProfile.BX26.Spine.Limit
import RHRedPrimeRoot.RRProfile.BX26.Spine.Doubling
import RHRedPrimeRoot.RRProfile.BX26.Spine.Riesz

/-! A converse using the integer premise. No import of radial arithmetic. -/
set_option autoImplicit false
noncomputable section

namespace RHRedPrimeRoot.RRProfile.BX26

def loss (K : ℝ) (j : ℕ) : ℝ :=
  (j : ℝ)^4 / 2 - logV (j^2) - K * (j : ℝ)^3

variable {K : ℝ}

theorem loss_double (h : DoubleBound K) (j : ℕ) (hj : 2 ≤ j) :
    16 * loss K j ≤ loss K (2*j) := by
  have hd := h j hj
  unfold loss
  push_cast
  linarith only [hd]

/-- A positive quartic excess persists at arbitrarily large doubled indices. -/
theorem propagate (h : DoubleBound K) (j : ℕ) (hj : 2 ≤ j)
    (ε : ℝ) (he : ε * (j : ℝ)^4 ≤ loss K j) (N : ℕ) :
    ∃ k : ℕ, N ≤ k ∧ 2 ≤ k ∧ ε * (k : ℝ)^4 ≤ loss K k := by
  induction N with
  | zero => exact ⟨j, Nat.zero_le _, hj, he⟩
  | succ N ih =>
      obtain ⟨k, hk, hk2, hl⟩ := ih
      refine ⟨2*k, by omega, by omega, ?_⟩
      calc
        ε * ((↑(2*k) : ℝ)^4) = 16 * (ε * (k : ℝ)^4) := by push_cast; ring
        _ ≤ 16 * loss K k := by linarith only [hl]
        _ ≤ loss K (2*k) := loss_double h k hk2

theorem loss_nonpos (hk₁ : 1 ≤ K) (h : DoubleBound K) (j : ℕ) (hj : 2 ≤ j) : loss K j ≤ 0 := by
  by_contra! hpos
  have hj' : 0 < (j : ℝ) := by exact_mod_cast (show 0 < j by omega)
  let ε := loss K j / (j : ℝ)^4
  have hε : 0 < ε := div_pos hpos (pow_pos hj' _)
  have he : ε * (j : ℝ)^4 ≤ loss K j :=
    le_of_eq (div_mul_cancel₀ _ (ne_of_gt (pow_pos hj' _)))
  obtain ⟨N, hN⟩ := eventual_lower ε hε
  obtain ⟨k, hk, hk2, hl⟩ := propagate h j hj ε he N
  have hk' : 0 < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hsq : k ≤ k^2 := by
    simpa only [one_mul, pow_two] using Nat.mul_le_mul_right k (show 1 ≤ k by omega)
  have hb := hN (k^2) (hk.trans hsq)
  push_cast at hb
  unfold loss at hl
  linarith only [hl, hb, mul_pos (zero_lt_one.trans_le hk₁) (pow_pos hk' 3)]

theorem square_lower_of_double (hk₁ : 1 ≤ K) (h : DoubleBound K) : RHRed.PrimeSquareLower := by
  refine ⟨K, zero_le_one.trans hk₁, ?_⟩
  intro j hj
  rw [← logV_eq_primeSum]
  by_cases hj1 : j = 1
  · subst j
    have hv : V 1 = 1 := by decide
    norm_num [logV, hv] <;> linarith
  · have hl := loss_nonpos hk₁ h j (by omega)
    unfold loss at hl
    linarith only [hl]

theorem square_lower (h : IntegerTest 4) : RHRed.PrimeSquareLower := by
  apply square_lower_of_double (K := 75) (by norm_num)
  intro j hj
  have hd := doubling h j hj
  norm_num at hd ⊢
  exact hd

theorem rh_of_four (h : IntegerTest 4) : _root_.RiemannHypothesis :=
  RHRed.fromPrimeSquares (square_lower h)

theorem iff_of_envelope (h : _root_.RiemannHypothesis → Envelope) :
    IntegerTest 4 ↔ _root_.RiemannHypothesis :=
  ⟨rh_of_four, fun hr => four_of_envelope (h hr)⟩

end RHRedPrimeRoot.RRProfile.BX26
end
