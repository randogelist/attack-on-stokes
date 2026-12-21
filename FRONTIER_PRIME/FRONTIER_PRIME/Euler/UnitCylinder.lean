import FRONTIER_PRIME.Euler.OrbitIntegral

/-! A logarithmic unit lattice can be integrated on a fundamental cylinder.
All translates are summed with their individual integrals. -/
namespace FrontierPrime.Expanded
open MeasureTheory
set_option autoImplicit false

theorem log_cell_ne_zero (r c : ℕ) (δ : ℝ) {N : ℕ} (hN : N ≠ 0)
    {x : ℝ} (hx : 2 ≤ x) : logCell r c δ N x ≠ 0 := by
  have h1 : 0 < (x : ℂ).re := by rw [Complex.ofReal_re]; linarith
  have h2 : 0 < ((x : ℂ) / 2).re := by
    rw [Complex.div_ofNat_re]
    exact half_pos h1
  apply Complex.ofReal_ne_zero.mp
  rw [log_cell_at r c δ hN hx]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (Complex.exp_ne_zero _)
    (pow_ne_zero _ (Complex.Gamma_ne_zero_of_re_pos h2)))
    (pow_ne_zero _ (Complex.Gamma_ne_zero_of_re_pos h1)))
    (Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne')

variable {r c : ℕ} {G : Type} [AddGroup G] [Countable G]
  [AddAction G (LogSpace r c)] [MeasurableConstVAdd G (LogSpace r c)]
  [VAddInvariantMeasure G (LogSpace r c) volume]

theorem orbit_hasSum {S : Set (LogSpace r c)} (hS : IsAddFundamentalDomain G S volume)
    (δ : ℝ) {N : ℕ} (hN : N ≠ 0)
    (v : LogSpace r c) (hv : weightedLog v = Real.log (N : ℝ) - δ / 2)
    {x : ℝ} (hx : 2 ≤ x) :
    HasSum (fun g : G => ∫ u in S, orbitWeight v x (g +ᵥ u)) (logCell r c δ N x) := by
  have hn := log_cell_ne_zero r c δ hN hx
  have he := orbit_integral δ hN v hv x
  have hi : Integrable (orbitWeight v x) := by
    by_contra h
    exact hn (he.symm.trans (integral_undef h))
  have hs := (hS.integral_eq_tsum'' (orbitWeight v x) hi).symm.trans he
  have hsum : Summable (fun g : G => ∫ u in S, orbitWeight v x (g +ᵥ u)) := by
    by_contra hu
    exact hn (hs.symm.trans (tsum_eq_zero_of_not_summable hu))
  rw [← hs]
  exact hsum.hasSum

end FrontierPrime.Expanded