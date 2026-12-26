import RHRedPrimeRoot.RRProfile.BX26.Spine.Descent

/-! R05 T5(iv). An eventual upper bound at odd squares suffices.
The finite prefix is absorbed into a free cubic coefficient. -/
set_option autoImplicit false

namespace RHRedPrimeRoot.RRProfile.BX26

def OddCubic : Prop :=
  ∃ D : ℝ, ∃ N : ℕ, ∀ j : ℕ, N ≤ j → j % 2 = 1 →
    logV (2 * j ^ 2) - 4 * logV (j ^ 2) ≤ D * (j : ℝ)^3

theorem odd_cubic_of_eventual (h : EventuallyOddFour) : OddCubic := by
  obtain ⟨N, hN⟩ := h
  refine ⟨Real.log (4 : ℕ), N, ?_⟩
  intro j hj ho
  rw [mul_comm (Real.log (4 : ℕ))]
  exact ((log_test_iff 4 j (by decide)).mp (hN j hj ho)).le

private theorem logV_nonneg (m : ℕ) : 0 ≤ logV m := by
  rw [logV_eq_psi]
  exact Finset.sum_nonneg fun _ _ => Chebyshev.psi_nonneg _

theorem cubic_of_odd (h : OddCubic) : ∃ D : ℝ, 0 ≤ D ∧ Cubic D := by
  obtain ⟨d, N, hd⟩ := h
  let C := max d 0
  let D := max (448 + 8*C) (logV (2 * N^2))
  have hc : 0 ≤ C := le_max_right _ _
  have hD : 448 + 8*C ≤ D := le_max_left _ _
  have hn : 0 ≤ D := by linarith
  refine ⟨D, hn, ?_⟩
  intro j hj
  have hj' : 1 ≤ (j:ℝ) := by exact_mod_cast (show 1 ≤ j by omega)
  rcases lt_or_ge j N with hsmall | hlarge
  · have h₁ := logV_le_of_le _ _ (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left hsmall.le 2))
    have h₂ : logV (2 * N^2) ≤ D := le_max_right _ _
    have h₃ := mul_le_mul_of_nonneg_left (show 1 ≤ (j:ℝ)^3 from one_le_pow₀ hj') hn
    linarith only [h₁, h₂, h₃, logV_nonneg (j^2)]
  · obtain ⟨k, hjk, hkj, ho⟩ : ∃ k : ℕ, j ≤ k ∧ k ≤ j+1 ∧ k % 2 = 1 := by
      by_cases he : j % 2 = 1
      · exact ⟨j, le_rfl, by omega, he⟩
      · exact ⟨j + 1, by omega, le_rfl, by omega⟩
    have hu : k ≤ 2*j := by omega
    have hl := Nat.pow_le_pow_left hjk 2
    have hup := Nat.pow_le_pow_left hkj 2
    have gap : k^2 ≤ j^2 + 4*j := by nlinarith only [hup, hj]
    have top : k^2 ≤ 4 * j^2 := by nlinarith only [Nat.pow_le_pow_left hu 2]
    have h₁ := logV_le_of_le _ _ (Nat.mul_le_mul_left 2 hl)
    have h₂ := hd k (hlarge.trans hjk) ho
    have h₃ := short_gap _ _ j hl gap top
    have h₄ : (k : ℝ)^3 ≤ 8 * (j : ℝ)^3 := by
      have hh : (k:ℝ) ≤ 2 * (j:ℝ) := by exact_mod_cast hu
      exact (pow_le_pow_left₀ (Nat.cast_nonneg _) hh 3).trans_eq (by ring)
    have h₅ := mul_le_mul_of_nonneg_right (show d ≤ C from le_max_left _ _)
      (by positivity : 0 ≤ (k:ℝ)^3)
    have h₆ := mul_le_mul_of_nonneg_left h₄ hc
    have h₇ := mul_le_mul_of_nonneg_right hD (by positivity : 0 ≤ (j:ℝ)^3)
    linarith only [h₁, h₂, h₃, h₅, h₆, h₇]

theorem rh_of_odd_cubic (h : OddCubic) : _root_.RiemannHypothesis := by
  obtain ⟨D, hd, hc⟩ := cubic_of_odd h
  have hb : DoubleBound (56 + 2 * D) := double_of_cubic hd hc (by linarith)
  exact RHRed.fromPrimeSquares (square_lower_of_double (K := 56 + 2 * D) (by linarith) hb)

theorem rh_of_eventual (h : EventuallyOddFour) : _root_.RiemannHypothesis :=
  rh_of_odd_cubic (odd_cubic_of_eventual h)

theorem odd_iff_of_envelope (h : _root_.RiemannHypothesis → Envelope) :
    OddCubic ↔ _root_.RiemannHypothesis :=
  ⟨rh_of_odd_cubic, fun hr => odd_cubic_of_eventual (four_to_eventual (four_of_envelope (h hr)))⟩

end RHRedPrimeRoot.RRProfile.BX26
