import Mathlib.Analysis.PSeries
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.Tactic

/-! The Dirichlet series and an explicit tail bound at each integer weight `p + 2`. -/

namespace ZetaNatSeries

open Finset

noncomputable def reciprocal (p n : ℕ) : ℝ := 1 / ((n : ℝ) + 1) ^ (p + 2)

noncomputable def value (p : ℕ) : ℝ := ∑' n, reciprocal p n

theorem reciprocal_nonneg (p n : ℕ) : 0 ≤ reciprocal p n := by
  unfold reciprocal
  positivity

theorem summable_reciprocal (p : ℕ) : Summable (reciprocal p) := by
  have h : Summable (fun n : ℕ => 1 / (n : ℝ) ^ (p + 2)) :=
    Real.summable_one_div_nat_pow.mpr (by omega)
  change Summable (fun n : ℕ => 1 / ((n : ℝ) + 1) ^ (p + 2))
  simpa only [Nat.cast_add_one] using (summable_nat_add_iff 1).2 h

private theorem inverse_square_tail_partial_le (N K : ℕ) (hN : 1 ≤ N) :
    (∑ i ∈ range K, (((i + N + 1 : ℕ) : ℝ) ^ 2)⁻¹) ≤ 1 / (N : ℝ) := by
  have h := (sum_Ioc_inv_sq_le_sub (α := ℝ) (k := N) (n := K + N)
    (by omega) (by omega)).trans (sub_le_self _ (by positivity))
  rw [← Ico_add_one_add_one_eq_Ioc, sum_Ico_eq_sum_range] at h
  have hlen : K + N + 1 - (N + 1) = K := by omega
  rw [hlen] at h
  simpa only [one_div, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h

private theorem reciprocal_tail_comparison (p N n : ℕ) :
    reciprocal p (n + N) ≤ (1 / ((N : ℝ) + 1) ^ p) *
      (((n + N + 1 : ℕ) : ℝ) ^ 2)⁻¹ := by
  let x : ℝ := ((n + N + 1 : ℕ) : ℝ)
  have hx : (N : ℝ) + 1 ≤ x := by
    dsimp [x]
    push_cast
    linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have hp := pow_le_pow_left₀ (by positivity : 0 ≤ (N : ℝ) + 1) hx p
  have hden := mul_le_mul_of_nonneg_right hp (sq_nonneg x)
  rw [← pow_add] at hden
  calc
    reciprocal p (n + N) = 1 / x ^ (p + 2) := by simp only [reciprocal, x, Nat.cast_add_one]
    _ ≤ 1 / (((N : ℝ) + 1) ^ p * x ^ 2) := one_div_le_one_div_of_le (by dsimp [x]; positivity) hden
    _ = _ := by simp only [one_div, mul_inv, x]

/-- At cutoff `N`, bound the inverse-square tail and the remaining `p` powers separately. -/
theorem tail_from_cutoff_le (p N : ℕ) (hN : 1 ≤ N) :
    (∑' n : ℕ, reciprocal p (n + N)) ≤ 1 / ((N : ℝ) * ((N : ℝ) + 1) ^ p) := by
  have hs := (summable_nat_add_iff N).2 (summable_reciprocal p)
  apply hs.tsum_le_of_sum_range_le
  intro K
  calc
    (∑ i ∈ range K, reciprocal p (i + N)) ≤
        ∑ i ∈ range K, (1 / ((N : ℝ) + 1) ^ p) * (((i + N + 1 : ℕ) : ℝ) ^ 2)⁻¹ :=
      sum_le_sum fun i _ => reciprocal_tail_comparison p N i
    _ = _ := (Finset.mul_sum _ _ _).symm
    _ ≤ (1 / ((N : ℝ) + 1) ^ p) * (1 / (N : ℝ)) :=
      mul_le_mul_of_nonneg_left (inverse_square_tail_partial_le N K hN) (by positivity)
    _ = _ := by simp [one_div, mul_comm]

theorem enclosure_at (p N : ℕ) (hN : 1 ≤ N) :
    (∑ i ∈ range N, reciprocal p i) ≤ value p ∧
    value p ≤ (∑ i ∈ range N, reciprocal p i) + 1 / ((N : ℝ) * ((N : ℝ) + 1) ^ p) := by
  refine ⟨Summable.sum_le_tsum _ (fun i _ => reciprocal_nonneg p i) (summable_reciprocal p), ?_⟩
  rw [value, ← (summable_reciprocal p).sum_add_tsum_nat_add N]
  exact add_le_add (le_refl _) (tail_from_cutoff_le p N hN)

/-- Identify the real series with Mathlib's analytically continued Riemann zeta. -/
theorem zeta_eq_ofReal (p : ℕ) : riemannZeta ((p + 2 : ℕ) : ℂ) = (value p : ℂ) := by
  have hk : 1 < p + 2 := by omega
  have hs : 1 < ((p + 2 : ℕ) : ℂ).re := by
    rw [← Complex.ofReal_natCast, Complex.ofReal_re]
    exact_mod_cast hk
  rw [zeta_eq_tsum_one_div_nat_add_one_cpow hs, value, Complex.ofReal_tsum]
  exact tsum_congr fun n => by rw [Complex.cpow_natCast]; simp [reciprocal]

theorem zeta_re_eq (p : ℕ) : (riemannZeta ((p + 2 : ℕ) : ℂ)).re = value p := by
  rw [zeta_eq_ofReal, Complex.ofReal_re]

end ZetaNatSeries

