import Intermediate.Bridge03
import Intermediate.Bridge06

/-! B07 closes the lacunary family by joining the abstract irrationality
equivalence to the concrete analytic provider. The only hypotheses are
the stated parameter inequalities and subexponential weight growth.
Native build evidence is separate from this source. -/

open Filter Topology

namespace IrrationalityOperator.Intermediate

private theorem b07_scaled_cofinal_support (e : ℕ) (w : ℕ → ℕ)
    (he : 0 < e) : CofinalSupport (lacunaryA e w) ↔ CofinalSupport w := by
  constructor
  · intro h n
    obtain ⟨j, hj, hpos⟩ := h n
    refine ⟨j, hj, Nat.pos_of_ne_zero ?_⟩
    intro hz
    simpa [lacunaryA, hz] using hpos
  · intro h n
    obtain ⟨j, hj, hpos⟩ := h n
    exact ⟨j, hj, Nat.mul_pos he hpos⟩

/-- The scaled integer-denominator series is irrational exactly when the
weights have cofinal positive support. No analytic provider is assumed. -/
theorem B07_lacunary_scaled_irrational_iff_cofinal_support
    (b d c e : ℕ) (w : ℕ → ℕ)
    (hb : 2 ≤ b) (hd : 3 ≤ d) (he : 0 < e)
    (hgrowth : Tendsto
      (fun j : ℕ => Real.log (1 + (w j : ℝ)) / (d : ℝ)^j)
      atTop (𝓝 0)) :
    Irrational (seriesValue (lacunaryA e w) (lacunaryB b d c e)) ↔
      CofinalSupport w := by
  obtain ⟨hs, inputs⟩ := B06_lacunary_analytic_inputs b d c e w hb hd he hgrowth
  have hbpos : 0 < b := lt_of_lt_of_le (by decide : 0 < 2) hb
  have hB : ∀ j : ℕ, 0 < lacunaryB b d c e j := by
    intro j
    unfold lacunaryB
    positivity
  exact (B03_series_irrational_iff_cofinal_support
    (lacunaryA e w) (lacunaryB b d c e)
    (lacunaryU b d c e) (lacunaryV b d) hB hs inputs).trans
      (b07_scaled_cofinal_support e w he)

private theorem b07_rational_shift_term_eq (b d c e : ℕ) (w : ℕ → ℕ)
    (hb : 2 ≤ b) (he : 0 < e) (j : ℕ) :
    seriesTerm (lacunaryA e w) (lacunaryB b d c e) j =
      (w j : ℝ) / ((b : ℝ)^(d^j) + (c : ℝ) / (e : ℝ)) := by
  have hbR : (2 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
  have hbpos : 0 < (b : ℝ) := by linarith
  have heR : (0 : ℝ) < (e : ℝ) := by exact_mod_cast he
  have hden : 0 < (e : ℝ) * (b : ℝ)^(d^j) + (c : ℝ) := by positivity
  have hshift : 0 < (b : ℝ)^(d^j) + (c : ℝ) / (e : ℝ) := by positivity
  simp only [seriesTerm, lacunaryA, lacunaryB, Nat.cast_mul,
    Nat.cast_add, Nat.cast_pow]
  field_simp [heR.ne', hden.ne', hshift.ne']
  <;> ring

/-- Convergence of the original rationally shifted lacunary series. -/
theorem B07_lacunary_rational_shift_summable (b d c e : ℕ) (w : ℕ → ℕ)
    (hb : 2 ≤ b) (hd : 3 ≤ d) (he : 0 < e)
    (hgrowth : Tendsto
      (fun j : ℕ => Real.log (1 + (w j : ℝ)) / (d : ℝ)^j)
      atTop (𝓝 0)) :
    Summable (fun j : ℕ =>
      (w j : ℝ) / ((b : ℝ)^(d^j) + (c : ℝ) / (e : ℝ))) := by
  have hs := (B06_lacunary_analytic_inputs b d c e w hb hd he hgrowth).1
  exact hs.congr (fun j => b07_rational_shift_term_eq b d c e w hb he j)

/-- Exact family endpoint for H = sum_j w_j / (b^(d^j) + c/e). -/
theorem B07_lacunary_irrational_iff_cofinal_support
    (b d c e : ℕ) (w : ℕ → ℕ)
    (hb : 2 ≤ b) (hd : 3 ≤ d) (he : 0 < e)
    (hgrowth : Tendsto
      (fun j : ℕ => Real.log (1 + (w j : ℝ)) / (d : ℝ)^j)
      atTop (𝓝 0)) :
    Irrational (∑' j : ℕ,
      (w j : ℝ) / ((b : ℝ)^(d^j) + (c : ℝ) / (e : ℝ))) ↔
        ∀ n : ℕ, ∃ j : ℕ, n ≤ j ∧ 0 < w j := by
  have hvalue : seriesValue (lacunaryA e w) (lacunaryB b d c e) =
      ∑' j : ℕ, (w j : ℝ) / ((b : ℝ)^(d^j) + (c : ℝ) / (e : ℝ)) := by
    unfold seriesValue
    exact tsum_congr (fun j => b07_rational_shift_term_eq b d c e w hb he j)
  rw [← hvalue]
  exact B07_lacunary_scaled_irrational_iff_cofinal_support b d c e w hb hd he hgrowth

end IrrationalityOperator.Intermediate
