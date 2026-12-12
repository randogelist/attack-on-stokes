import OddZeta.Uniform10r3.Spine.HighLimit

/-! Express both lengths and the cutoff contribution as sums on the
same interval, retaining the endpoint in the Chebyshev difference. -/
namespace UniformOddZeta.Distance

private theorem high_tail_interval (A N T : ℕ) (hnt : N ≤ T) :
    tail A 1 N = ∑ p ∈ Finset.Ioc A T,
      ArithmeticFunction.vonMangoldt p * max ((N : ℝ) - p) 0 := by
  let s := (Finset.range N).filter (fun p => A < p)
  have hs : s ⊆ Finset.Ioc A T := by
    intro p hp
    obtain ⟨hl, ha⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_Ioc.mpr ⟨ha, (Finset.mem_range.mp hl).le.trans hnt⟩
  calc
    tail A 1 N = ∑ p ∈ s, ((N : ℝ) - p) * ArithmeticFunction.vonMangoldt p := by
      simp only [tail, s, one_mul, one_dvd, and_true, Nat.div_one, Finset.sum_filter,
        mul_ite, mul_zero]
    _ = ∑ p ∈ s, ArithmeticFunction.vonMangoldt p * max ((N : ℝ) - p) 0 := by
      refine Finset.sum_congr rfl fun p hp => ?_
      have hn := Finset.mem_range.mp (Finset.mem_filter.mp hp).1
      have hh : (p : ℝ) ≤ N := by exact_mod_cast hn.le
      rw [max_eq_left (sub_nonneg.mpr hh), mul_comm]
    _ = _ := by
      refine Finset.sum_subset hs ?_
      intro p hp hnot
      have hn : N ≤ p := le_of_not_gt fun h =>
        hnot (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr h, (Finset.mem_Ioc.mp hp).1⟩)
      have hh : (N : ℝ) ≤ p := by exact_mod_cast hn
      rw [max_eq_right (sub_nonpos.mpr hh), mul_zero]

private theorem high_psi_interval (A N T : ℕ) (han : A ≤ N) (hnt : N ≤ T) :
    Chebyshev.psi (N : ℝ) - Chebyshev.psi (A : ℝ) =
      ∑ p ∈ Finset.Ioc A T, if p ≤ N then ArithmeticFunction.vonMangoldt p else 0 := by
  have hs : (Finset.Ioc A T).filter (fun p => p ≤ N) = Finset.Ioc A N := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_Ioc]
    omega
  simp only [Chebyshev.psi, Nat.floor_natCast]
  rw [← Finset.sum_filter, hs, ← Finset.sum_Ioc_consecutive _ (Nat.zero_le A) han,
    add_sub_cancel_left]

theorem high_expansion (t : ℕ) (x : ℝ) :
    highSum t x = ∑ p ∈ Finset.Ioc (poleEnd t) (28 * t),
      ArithmeticFunction.vonMangoldt p * highCost x (poleEnd t) (↑(17 * t : ℕ)) p := by
  have ha : poleEnd t ≤ 17 * t := by unfold poleEnd; omega
  have hb : 17 * t ≤ 28 * t := by omega
  have hc : (↑(28 * t : ℕ) : ℝ) = 2 * (poleEnd t : ℝ) := by
    exact_mod_cast (show 28 * t = 2 * poleEnd t by unfold poleEnd; omega)
  unfold highSum
  rw [high_tail_interval (poleEnd t) (28 * t) (28 * t) le_rfl,
    high_tail_interval (poleEnd t) (17 * t) (28 * t) hb,
    high_psi_interval (poleEnd t) (17 * t) (28 * t) ha hb]
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  unfold highCost
  rw [hc]
  by_cases hp : p ≤ 17 * t
  · have hr : (p : ℝ) ≤ (↑(17 * t : ℕ) : ℝ) := by exact_mod_cast hp
    rw [if_pos hp, if_pos hr]
    ring
  · have hr : ¬ (p : ℝ) ≤ (↑(17 * t : ℕ) : ℝ) := by exact_mod_cast hp
    rw [if_neg hp, if_neg hr]
    ring

end UniformOddZeta.Distance
