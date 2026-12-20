import AttackOnTPC.RHTPC.Spine.EulerCompare
import AttackOnTPC.RHTPC.Spine.AbelCoefficient
import AttackOnTPC.RHTPC.Spine.OddSummable
import Mathlib.NumberTheory.EulerProduct.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Common limit of the truncated odd series and the odd Euler product

For each positive shift the series is absolutely summable. At a prime
only the exponents zero and one contribute, and the factor at two is one.
Both truncations include their upper endpoint K.
-/

set_option autoImplicit false
noncomputable section
open Filter Topology

namespace AttackOnTPC.RHTPC

private theorem oddEuler_zero (s : ℝ) : oddTerm s 0 = 0 := by
  simp [oddTerm, show ¬ Odd (0 : ℕ) by decide]

private theorem oddEuler_one (s : ℝ) : oddTerm s 1 = 1 := by
  simp [oddTerm, show Odd (1 : ℕ) by decide, mob,
    ArithmeticFunction.moebius_apply_one, Nat.totient_one, Real.one_rpow]

private theorem oddEuler_series_prefix (K : ℕ) (s : ℝ) :
    oddSeries K s = ∑ d ∈ Finset.range (K+1), oddTerm s d := by
  calc
    _ = ∑ d ∈ Finset.Icc 1 K, oddTerm s d := by
      simp only [oddSeries, Finset.sum_filter, oddTerm]
    _ = _ := by
      refine Finset.sum_subset ?_ ?_
      · intro d hd
        exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_Icc.mp hd).2)
      · intro d hd hout
        have hK : d ≤ K := Nat.le_of_lt_succ (Finset.mem_range.mp hd)
        have hd0 : d = 0 := by
          by_contra hne
          exact hout (Finset.mem_Icc.mpr ⟨by omega, hK⟩)
        rw [hd0, oddEuler_zero]

private theorem oddEuler_prime_sum (s : ℝ) {p : ℕ} (hp : p.Prime) :
    (∑' e : ℕ, oddTerm s (p^e)) = 1 + oddTerm s p := by
  calc
    _ = ∑ e ∈ Finset.range 2, oddTerm s (p^e) := by
      refine tsum_eq_sum ?_
      intro e he
      have he2 : 2 ≤ e := le_of_not_gt (fun h => he (Finset.mem_range.mpr h))
      have hμ : ArithmeticFunction.moebius (p^e) = 0 := by
        rw [ArithmeticFunction.moebius_apply_prime_pow hp (by omega : e ≠ 0),
          if_neg (by omega : e ≠ 1)]
      simp [oddTerm, mob, hμ]
    _ = _ := by simp [Finset.sum_range_succ, oddEuler_one]

private theorem oddEuler_factor (s : ℝ) {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) :
    (∑' e : ℕ, oddTerm s (p^e)) = 1 - (p : ℝ)^(-s) / ((p : ℝ) - 1) := by
  have ho : Odd p := hp.odd_of_ne_two (by omega)
  rw [oddEuler_prime_sum s hp, oddTerm, if_pos ho, mob,
    ArithmeticFunction.moebius_apply_prime hp, Nat.totient_prime hp,
    Nat.cast_sub hp.one_lt.le, Nat.cast_one, Int.cast_neg, Int.cast_one]
  simp only [div_eq_mul_inv]
  ring

private theorem oddEuler_product_prefix (K : ℕ) (s : ℝ) :
    oddProd K s = ∏ p ∈ Nat.primesBelow (K+1), ∑' e : ℕ, oddTerm s (p^e) := by
  have hsub : (Finset.Icc 3 K).filter Nat.Prime ⊆ Nat.primesBelow (K+1) := by
    intro p hp
    obtain ⟨hi, hpr⟩ := Finset.mem_filter.mp hp
    exact Nat.mem_primesBelow.mpr ⟨Nat.lt_succ_of_le (Finset.mem_Icc.mp hi).2, hpr⟩
  calc
    _ = ∏ p ∈ (Finset.Icc 3 K).filter Nat.Prime, ∑' e : ℕ, oddTerm s (p^e) := by
      unfold oddProd
      refine Finset.prod_congr rfl fun p hp => ?_
      obtain ⟨hi, hpr⟩ := Finset.mem_filter.mp hp
      exact (oddEuler_factor s hpr (Finset.mem_Icc.mp hi).1).symm
    _ = _ := by
      refine Finset.prod_subset hsub ?_
      intro p hp hout
      obtain ⟨hlt, hpr⟩ := Nat.mem_primesBelow.mp hp
      have he : p = 2 := by
        have h2 := hpr.two_le
        by_contra hne
        exact hout (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hpr⟩)
      subst p
      rw [oddEuler_prime_sum s hpr, oddTerm, if_neg (by decide : ¬ Odd (2 : ℕ)), add_zero]

/-- At every positive real shift, the finite sum and finite product
converge to the same value of the odd Dirichlet series. -/
theorem oddProd_limit : ∃ F : ℝ → ℝ, ∀ s : ℝ, 0 < s →
    Tendsto (fun K => oddSeries K s) atTop (𝓝 (F s)) ∧
    Tendsto (fun K => oddProd K s) atTop (𝓝 (F s)) := by
  refine ⟨fun s => ∑' d : ℕ, oddTerm s d, ?_⟩
  intro s hs
  have hu : Tendsto (fun K : ℕ => K+1) atTop atTop := by
    refine tendsto_atTop.2 fun N => ?_
    filter_upwards [eventually_ge_atTop N] with K hK
    exact hK.trans (Nat.le_succ K)
  have hsum := oddTerm_summable hs
  have hmul : ∀ {a b : ℕ}, Nat.Coprime a b →
      oddTerm s (a*b) = oddTerm s a * oddTerm s b := by
    intro a b hab
    exact oddTerm_mult s hab
  have he := EulerProduct.eulerProduct (f := oddTerm s) (oddEuler_one s)
    hmul hsum.norm (oddEuler_zero s)
  constructor
  · simp_rw [oddEuler_series_prefix]
    exact hsum.hasSum.tendsto_sum_nat.comp hu
  · simp_rw [oddEuler_product_prefix]
    exact he.comp hu

end AttackOnTPC.RHTPC
