import CX_01_RR_OZDI.main

noncomputable section
namespace BKQRHDualHB
open CX01OZDI

theorem native_real_axis : RRRealAxis riemannZeta := by
  intro x hx
  have hx' : 1 < (x : ℂ).re := by simpa using hx
  rw [zeta_eq_tsum_one_div_nat_add_one_cpow hx']
  let a : ℕ → ℂ := fun n => 1 / (n + 1 : ℂ) ^ (x : ℂ)
  have ha (n : ℕ) : star (a n) = a n := by
    have hn : 0 ≤ (n : ℝ) + 1 := by positivity
    have hb : (n + 1 : ℂ) = (((n : ℝ) + 1 : ℝ) : ℂ) := by push_cast; rfl
    have hp : (n + 1 : ℂ) ^ (x : ℂ) = (((n : ℝ) + 1) ^ x : ℝ) :=
      hb ▸ (Complex.ofReal_cpow hn x).symm
    dsimp [a]
    rw [hp, ← Complex.ofReal_one, ← Complex.ofReal_div]
    simp
  change (∑' n, a n).im = 0
  have hc : star (∑' n, a n) = ∑' n, a n := by
    calc
      star (∑' n, a n) = ∑' n, star (a n) := Complex.conj_tsum _
      _ = ∑' n, a n := tsum_congr ha
  have hi := congrArg Complex.im hc
  change -(∑' n, a n).im = (∑' n, a n).im at hi
  linarith

end BKQRHDualHB
