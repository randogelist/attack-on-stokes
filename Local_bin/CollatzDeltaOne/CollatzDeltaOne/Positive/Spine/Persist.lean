import CollatzDeltaOne.Positive.Spine.Errors

/-!
Select a single level where the mean is large and the remaining loss is
small. The conclusion applies to every site with the same initial value.
-/

namespace CollatzDeltaOne.Positive

open Filter Finset Topology
set_option autoImplicit false
set_option maxHeartbeats 800000

theorem persist (G : ℕ → ℕ → ℝ) (q : ℕ → ℕ) (L : ℝ)
    (hm : ∀ᶠ n in atTop, (3 : ℝ)^(q n) / 2 ≤ ∑ y ∈ range (3^(q n)), G n y)
    (hd : ∀ᶠ n in atTop, ∀ y : ℕ, G n y - G (n+1) y ≤ cost L n) :
    ∃ N a : ℕ, ∀ y : ℕ, G N a = G N y → ∀ n : ℕ, N ≤ n → (1 : ℝ)/4 ≤ G n y := by
  let S : ℕ → ℝ := fun n => ∑ i ∈ range n, cost L i
  have ht : Tendsto S atTop (𝓝 (∑' i, cost L i)) :=
    (cost_summable L).hasSum.tendsto_sum_nat
  obtain ⟨M, hM⟩ := Metric.tendsto_atTop.mp ht (1/8) (by norm_num)
  obtain ⟨D, hD⟩ := eventually_atTop.1 hd
  obtain ⟨N, hmean, hMN, hDN⟩ :=
    (hm.and ((eventually_ge_atTop M).and (eventually_ge_atTop D))).exists
  have hsum : (∑ _y ∈ range (3^(q N)), (1 : ℝ)/2) ≤ ∑ y ∈ range (3^(q N)), G N y := by
    rw [sum_const, card_range, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat,
      ← mul_div_assoc, mul_one]
    exact hmean
  have hne : (range (3^(q N))).Nonempty := ⟨0, mem_range.mpr (by positivity)⟩
  obtain ⟨a, _, ha⟩ := exists_le_of_sum_le hne hsum
  refine ⟨N, a, ?_⟩
  intro y hy n hn
  have hstep : G N y + S N ≤ G n y + S n := by
    induction n, hn using Nat.le_induction with
    | base => exact le_rfl
    | succ k hk ih =>
      have hs : S (k+1) = S k + cost L k := sum_range_succ _ _
      have hdrop := hD k (hDN.trans hk) y
      linarith only [ih, hs, hdrop]
  have hnear := hM N hMN
  have hlate := hM n (hMN.trans hn)
  rw [Real.dist_eq, abs_lt] at hnear hlate
  linarith only [ha, hy, hstep, hnear.1, hlate.2]

end CollatzDeltaOne.Positive
