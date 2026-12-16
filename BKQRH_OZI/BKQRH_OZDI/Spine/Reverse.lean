import BKQRH_OZDI.Spine.Transport
namespace BKQRH_OZDI
open BKQ BKQ.RHRamanujan
-- Isolate the real-axis identity from the polynomial argument.
theorem rational_coordinate_impossible (h : OZDI.Statement)
    (i : ℕ × ℕ) (q : ℚ) : OZDI.jet i ≠ (q : ℂ) := by
  intro he
  have hi := h.transcendental i
  apply hi
  rw [he]
  exact (isIntegral_algebraMap : IsIntegral ℚ (algebraMap ℚ ℂ q)).isAlgebraic
-- The real-axis identity is a separate analytic bridge, not an arithmetic CX.
theorem reverse_of_real_axis (h : OZDI.Statement)
    (real_axis : ∀ k : ℕ, 1 ≤ k →
      (riemannZeta ((2 * k + 1 : ℕ) : ℂ)).im = 0) :
    AllOddIrrational := by
  intro k hk
  intro hn
  obtain ⟨q, hq⟩ := hn
  apply rational_coordinate_impossible h (k - 1, 0) q
  have hidx : 2 * (k - 1) + 3 = 2 * k + 1 := by omega
  have hz : OZDI.jet (k - 1, 0) =
      riemannZeta ((2 * k + 1 : ℕ) : ℂ) := by
    simp [OZDI.jet, iteratedDeriv_zero]
    congr 1
    exact_mod_cast hidx
  rw [hz]
  apply Complex.ext
  · simpa using hq.symm
  · simpa using real_axis k hk
end BKQRH_OZDI
