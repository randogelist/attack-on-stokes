import CX_01_RR_OZDI.main

noncomputable section
namespace BKQRHDualHB
open CX01OZDI

theorem native_real_axis : RRRealAxis riemannZeta := by
  intro x hx
  have hx' : 1 < (x : ℂ).re := by simpa using hx
  rw [zeta_eq_tsum_one_div_nat_add_one_cpow hx']
  have h : (∑' n : ℕ, 1 / (n + 1 : ℂ) ^ (x : ℂ)) =
      (∑' n : ℕ, ((1 / (((n : ℝ) + 1) ^ x) : ℝ) : ℂ)) := by
    apply tsum_congr
    intro n
    have hn : 0 ≤ (n : ℝ) + 1 := by positivity
    rw [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_cpow hn]
    push_cast
  rw [h]
  have hc := Complex.conj_tsum (fun n : ℕ => ((1 / (((n : ℝ) + 1) ^ x) : ℝ) : ℂ))
  simp at hc
  have hi := congrArg Complex.im hc
  simp at hi
  linarith

end BKQRHDualHB
