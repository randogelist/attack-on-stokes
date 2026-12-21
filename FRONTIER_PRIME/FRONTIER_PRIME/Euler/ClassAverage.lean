import FRONTIER_PRIME.Euler.BoxReflection

/-! Average Poisson summation over ideal classes. Duality permutes the
classes and reverses the unit coordinate up to a class-dependent translation. -/
namespace FrontierPrime.Expanded
open MeasureTheory
set_option autoImplicit false

theorem class_average_reflection {ι J : Type} [Fintype ι] [Fintype J]
    {L : Submodule ℤ (ι → ℝ)} [Countable L]
    {S : Set (ι → ℝ)} (hS : IsAddFundamentalDomain L S volume)
    (μ : Measure (ι → ℝ)) [IsFiniteMeasure μ]
    (hμ : ∃ c : NNReal, μ = c • (volume.restrict S))
    (Θ : ℝ → J → (ι → ℝ) → ℝ) (P : J ≃ J) (b : J → (ι → ℝ))
    (hi : ∀ t j, Integrable (Θ t j) μ)
    (hp : ∀ t j (g : L) y, Θ t j (g +ᵥ y) = Θ t j y)
    (ht : ∀ t : ℝ, 0 < t → ∀ j y,
      Θ (-t) j y = Real.exp t * Θ t (P j) (b j - y))
    {a : ℝ} (ha : 0 ≤ a) (k : ℝ → ℝ)
    (hk : ∀ t, k t = a * (∫ y, ∑ j, (Θ t j y - 1) ∂μ)) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ t : ℝ, 0 < t →
      k (-t) = Real.exp t * k t + c * (Real.exp t - 1) := by
  let T (t : ℝ) (j : J) := ∫ y, Θ t j y ∂μ
  have he (t : ℝ) : k t = a * ((∑ j, T t j) - (Fintype.card J : ℝ) * μ.real Set.univ) := by
    rw [hk, integral_finsetSum _ (fun j _ => (hi t j).sub (integrable_const _))]
    simp_rw [fun j => integral_sub (hi t j) (integrable_const (1 : ℝ))]
    simp only [T, integral_const, smul_eq_mul, mul_one, Finset.sum_sub_distrib,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hbox (t : ℝ) (j : J) : (∫ y, Θ t (P j) (b j - y) ∂μ) = T t (P j) := by
    unfold T
    obtain ⟨c,hc⟩ := hμ
    rw [hc, integral_smul_nnreal_measure, integral_smul_nnreal_measure,
      box_reflection hS _ (hp t (P j)) (b j)]
  refine ⟨a * ((Fintype.card J : ℝ) * μ.real Set.univ),
    mul_nonneg ha (mul_nonneg (Nat.cast_nonneg _) measureReal_nonneg), ?_⟩
  intro t ht'
  have htj (j : J) : T (-t) j = Real.exp t * T t (P j) := by
    change (∫ y, Θ (-t) j y ∂μ) = _
    simp_rw [ht t ht', integral_const_mul, hbox]
  rw [he, he]
  simp_rw [htj]
  rw [← Finset.mul_sum, Equiv.sum_comp P (T t)]
  ring

end FrontierPrime.Expanded
