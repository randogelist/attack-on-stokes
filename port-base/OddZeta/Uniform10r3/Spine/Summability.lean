import OddZeta.Uniform10r3.Spine.Expansion

/-! No default value of tsum is needed to interpret the Hankel moments. -/
noncomputable section
namespace UniformOddZeta

def summand (r t e m : ℕ) : ℝ :=
  iteratedDeriv (r - 1) (fun x : ℝ => weight r t x * (x ^ 2) ^ e)
    (↑(M t + 1 + m) : ℝ) / (Nat.factorial (r - 1) : ℝ)

theorem summable_monomial (r t e : ℕ) (hr : Odd r) (h3 : 3 ≤ r)
    (he : e ≤ 2 * halfDegree r t) : Summable (summand r t e) := by
  obtain ⟨S, P, b, _, hs, _, h⟩ :=
    poles_of_raw (raw_of_fractions hr h3 (actual_fractions r t e hr h3 he))
  have heq : summand r t e = fun m => ∑ s ∈ S, ∑ p ∈ P,
      (b s p : ℝ) * reciprocal s (m + p) := funext h
  rw [heq]
  have hsum : HasSum (fun m : ℕ => ∑ s ∈ S, ∑ p ∈ P,
      (b s p : ℝ) * reciprocal s (m + p))
      (∑ s ∈ S, (((∑ p ∈ P, b s p : ℚ) : ℝ) * OddZeta.zetaR s -
        ((∑ p ∈ P, b s p * harmonic s p : ℚ) : ℝ))) :=
    hasSum_sum fun s hS => sum_poles s (hs s hS) P (b s)
  exact hsum.summable

theorem hasSum_moment (r t e : ℕ) (hr : Odd r) (h3 : 3 ≤ r)
    (he : e ≤ 2 * halfDegree r t) :
    HasSum (summand r t e) (moment r t e) :=
  (summable_monomial r t e hr h3 he).hasSum

theorem hasSum_linear_combination (r t : ℕ) (hr : Odd r) (h3 : 3 ≤ r)
    (S : Finset ℕ) (c : ℕ → ℝ) (hS : ∀ e ∈ S, e ≤ 2 * halfDegree r t) :
    HasSum (fun m => ∑ e ∈ S, c e * summand r t e m)
      (∑ e ∈ S, c e * moment r t e) :=
  hasSum_sum fun e he => (hasSum_moment r t e hr h3 (hS e he)).mul_left (c e)

end UniformOddZeta
