import WalkJensen
import Holder

/-!
# Coupling the shifts in one window

The endpoint distribution of the walk is finitely supported on positive
integers. This lets us apply the cubic autocorrelation estimate just on
that support. The 3/2 mass on the other side of Hölder is controlled by
the Jensen estimate for the explicit mixture of paths.
-/

noncomputable section

namespace Peng

open Finset Function

theorem autocorr_nonneg {Z : ℤ → ℝ} (hZ₀ : ∀ i, 0 ≤ Z i) (n : ℤ) :
    0 ≤ autocorr Z n :=
  finsum_nonneg fun i => mul_nonneg (hZ₀ i) (hZ₀ (i + n))

/-- The pairwise window condition puts all increments in [lo, 2 lo). -/
private theorem window_interval {I : Finset ℕ}
    (hI : ∀ i ∈ I, ∀ j ∈ I, i < j + j) :
    ∃ lo : ℕ, ∀ i ∈ I, lo ≤ i ∧ i < 2 * lo := by
  by_cases h : I.Nonempty
  · refine ⟨I.min' h, fun i hi => ⟨I.min'_le i hi, ?_⟩⟩
    rw [two_mul]
    exact hI i hi _ (I.min'_mem h)
  · exact ⟨1, fun i hi => (h ⟨i, hi⟩).elim⟩

/-- Coupling estimate for one window, conditional on the step mass bound
and the positive-shift cubic inequality. Both empty windows and zero mass
are included. The pairwise condition with i = j forces positive steps. -/
theorem coupling (I : Finset ℕ) (y : ℕ → ℝ) (Z : ℤ → ℝ) (J : Finset ℕ) (w : ℕ → ℝ)
    {γ D P B z : ℝ} (hZ : HasFiniteSupport Z) (hZ₀ : ∀ i, 0 ≤ Z i)
    (hy : ∀ i ∈ I, 0 ≤ y i) (hI : ∀ i ∈ I, ∀ j ∈ I, i < j + j)
    (hJ : ∀ j ∈ J, 0 < j) (hw₀ : ∀ j ∈ J, 0 ≤ w j) (hw : ∑ j ∈ J, w j = 1)
    (hD : 0 ≤ D) (hP : 0 ≤ P) (hB : 0 ≤ B) (hz : 0 < z)
    (hmass : (∑ i ∈ I, y i * Real.sqrt (y i)) ≤ Real.sqrt D)
    (hshift : ∀ S : Finset ℤ, (∀ n ∈ S, 0 < n) →
      (∑ n ∈ S, (autocorr Z n) ^ 3) ≤ γ * P ^ 2)
    (hscale : B ^ 3 = γ * (∑ j ∈ J, w j * Real.sqrt (w j)) ^ 2) :
    walkMoment J w * ∑ i ∈ I, y i * autocorr Z i ≤
      (walkMoment J w - 1) * (∑ i ∈ I, y i) * autocorr Z 0 +
      B * (z ^ 2 * D + 2 * P / z) / 3 := by
  let Y := ∑ i ∈ I, y i
  let p := fun i : I => y i / Y
  let a := fun i : I => (i.val : ℤ)
  let Q := walkMixture p a J w
  have hY : 0 ≤ Y := sum_nonneg hy
  have hp (i : I) : 0 ≤ p i := div_nonneg (hy i i.property) hY
  have ha (i : I) : 0 < a i := by
    have := hI i i.property i i.property
    unfold a
    omega
  have hQ : HasFiniteSupport Q := walkMixture_finite p a J w
  let S := hQ.toFinset
  have hS (n : ℤ) (hn : n ∈ S) : 0 < n := by
    have hne : Q n ≠ 0 := hQ.mem_toFinset.mp hn
    exact lt_of_not_ge fun h => hne (walkMixture_eq_zero_of_nonpos p a ha hJ w h)
  have he : (∑ᶠ n, Q n * autocorr Z n) = ∑ n ∈ S, Q n * autocorr Z n := by
    refine finsum_eq_sum_of_support_subset _ ?_
    intro n hn
    exact hQ.mem_toFinset.mpr (support_mul_subset_left Q (autocorr Z) hn)
  obtain ⟨lo, hlo⟩ := window_interval hI
  have hwalk : (∑ n ∈ S, (Y * Q n) * Real.sqrt (Y * Q n)) ≤
      (∑ j ∈ J, w j * Real.sqrt (w j)) * Real.sqrt D :=
    (walkMixture_jensen S hlo hy hJ hw₀).trans (mul_le_mul_of_nonneg_left hmass
      (sum_nonneg fun j hj => mul_nonneg (hw₀ j hj) (Real.sqrt_nonneg _)))
  refine (autocorr_window_le hZ I y hy hw₀ hw).trans (add_le_add le_rfl ?_)
  change Y * (∑ᶠ n, Q n * autocorr Z n) ≤ _
  rw [he]
  exact holder_window S J Q (autocorr Z) w hY
    (fun n _ => walkMixture_nonneg hp a hw₀ n) (fun n _ => autocorr_nonneg hZ₀ n)
    hD hP hB hz hwalk (hshift S hS) hscale

end Peng
