import OddZeta.Uniform10r3.Spine.ResidueBlocks

/-! Completing the squares before passing to full residue counts removes
the class mean and its variance from the arithmetic estimate. -/
namespace UniformOddZeta
variable {k p : ℕ} [Fact p.Prime] {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem block_charge (A : Matrix (Fin k) (Fin k) ℚ) (w : ι → ℤ)
    (h : BlockForm p w A) (ha : A.det ≠ 0) (r : ℝ) :
    -r * k - (∑ c, ((w c:ℝ) + r)^2) / 4 ≤ (padicValRat p A.det:ℝ) := by
  obtain ⟨m,hm,ho⟩ := block_allocation A w h ha
  have he : (∑ a, ((m a:ℝ)^2 + (m a:ℝ)*(w a:ℝ))) ≤ (padicValRat p A.det:ℝ) := by
    exact_mod_cast ho
  have hs : ∑ c, (m c:ℝ) = k := by exact_mod_cast hm
  refine le_trans ?_ he
  rw [← hs, Finset.mul_sum, Finset.sum_div, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun c _ => ?_
  linarith only [sq_nonneg ((m c:ℝ) + ((w c:ℝ) + r)/2)]

theorem full_charge (A : Matrix (Fin k) (Fin k) ℚ) (w : ι → ℤ)
    (h : BlockForm p w A) (ha : A.det ≠ 0) (r E E₀ : ℝ)
    (he : 2 * (∑ c, ((w c:ℝ) + r)^2) = r^2 * (E+E₀)) :
    -r * k - r^2 * E/8 - r^2 * E₀/8 ≤ (padicValRat p A.det:ℝ) := by
  linarith only [block_charge A w h ha r, he]

#print axioms UniformOddZeta.block_charge
end UniformOddZeta
