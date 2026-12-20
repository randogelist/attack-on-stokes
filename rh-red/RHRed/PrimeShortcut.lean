import IdentityClosure
import ProductTransfer
import RHNative.ZeroExclusion

/-!
Ordinary RH from one signed estimate for the actual prime powers.
This module does not import the compact arithmetic estimate. None of
the bounds below is assumed as an axiom or provided by an RH theorem.
-/

namespace RHRed
open GRHReorg.SignedLandau NativeGRHCyclotomic

/-- Only the trivial character at modulus one is needed. -/
private theorem zeta_ne_of_primitive {σ : ℝ} (hσ : 0 < σ)
    (h : BoundedPrimitive 1 σ) (s : ℂ) (hs : σ < s.re) (ht : s.re < 1) :
    riemannZeta s ≠ 0 := by
  have h1 : s ≠ 1 := by
    intro he
    rw [he, Complex.one_re] at ht
    exact (lt_irrefl _ ht)
  have hn := right_nonvanishing hσ.le (PNTPolar.polarIdentity 1 hσ) h
    (1 : DirichletCharacter ℂ 1) s hs h1
  simpa only [DirichletCharacter.LFunction_modOne_eq] using hn

/-- A single one-sided bound on the signed primitive at the critical exponent. -/
theorem fromHalfPrimitive (h : BoundedPrimitive 1 (1 / 2)) : _root_.RiemannHypothesis :=
  RHNative.riemannHypothesis_of_zeroFreeRightStrip (zeta_ne_of_primitive (by norm_num) h)

/-- The unweighted integral only needs a one-sided error of order X^(3/2).
Choose the transform exponent inside the gap to a hypothetical zero. -/
theorem fromProductLower (h : ProductLower 1 (1 / 2)) : _root_.RiemannHypothesis := by
  have hh : (0 : ℝ) ≤ 1 / 2 := by norm_num
  obtain ⟨K, hK, hE⟩ := integratedDeficit_of_productLower 1 hh h
  apply RHNative.riemannHypothesis_of_zeroFreeRightStrip
  intro s hs ht
  let σ := (s.re + 1 / 2) / 2
  have hσ : 1 / 2 < σ := by dsimp [σ]; linarith
  have hσ1 : σ < 1 := by dsimp [σ]; linarith
  have hr := NativeGRHRate.normalizedRate_of_integratedDeficit 1 hh hσ hσ hσ1 hK hE
  have hp := (NativePrimeBridge.normalizedRate_iff_boundedPrimitive 1 hσ hσ1).mp hr
  exact zeta_ne_of_primitive (hh.trans_lt hσ) hp s (by dsimp [σ]; linarith) ht

/-- The first Riesz sum at level one. -/
noncomputable def primeSum (N : ℕ) : ℝ :=
  ∑ j ∈ Finset.Icc 0 N, ((N : ℝ) - j) * ArithmeticFunction.vonMangoldt j

theorem primeSum_mono : Monotone primeSum := by
  intro A B h
  unfold primeSum
  calc
    _ ≤ ∑ j ∈ Finset.Icc 0 A, ((B : ℝ) - j) * ArithmeticFunction.vonMangoldt j := by
      exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right
        (sub_le_sub (Nat.cast_le.mpr h) (le_refl (j : ℝ))) ArithmeticFunction.vonMangoldt_nonneg
    _ ≤ _ := by
      apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc le_rfl h)
      intro j hj _
      have hjB := (Finset.mem_Icc.mp hj).2
      exact mul_nonneg (sub_nonneg.mpr (by exact_mod_cast hjB)) ArithmeticFunction.vonMangoldt_nonneg

/-- This is the entire outstanding arithmetic input. No characters,
auxiliary primes, progression parameters or real powers are needed. -/
def PrimeSquareLower : Prop :=
  ∃ K : ℝ, 0 ≤ K ∧ ∀ n : ℕ, 1 ≤ n →
    (n : ℝ)^4 / 2 - K * (n : ℝ)^3 ≤ primeSum (n^2)

/-- The gap to the preceding square costs at most 2 N √N. -/
theorem productLower_of_squares (h : PrimeSquareLower) : ProductLower 1 (1 / 2) := by
  obtain ⟨K, hK, lower⟩ := h
  refine ⟨K + 2, by positivity, ?_⟩
  intro N hN
  let n := Nat.sqrt N
  have hn : 1 ≤ n := Nat.sqrt_pos.mpr hN
  have hnN : n^2 ≤ N := Nat.sqrt_le' N
  have gap : N ≤ n^2 + 2*n := by
    have hu : N < (n + 1)^2 := Nat.lt_succ_sqrt' N
    rw [show (n + 1)^2 = n^2 + 2*n + 1 by ring] at hu
    omega
  have hsq : (n : ℝ)^2 ≤ N := by exact_mod_cast hnN
  have hg : (N : ℝ) ≤ (n : ℝ)^2 + 2*n := by exact_mod_cast gap
  have hs : (n : ℝ) ≤ Real.sqrt N := Real.le_sqrt_of_sq_le hsq
  have hcube : (n : ℝ)^3 ≤ (N : ℝ) * Real.sqrt N := by
    rw [pow_succ]
    exact mul_le_mul hsq hs (by positivity) (by positivity)
  have hdiff : (N : ℝ)^2 - (n : ℝ)^4 ≤ 4 * ((N : ℝ) * Real.sqrt N) := by
    calc
      _ = ((N : ℝ) - (n : ℝ)^2) * ((N : ℝ) + (n : ℝ)^2) := by ring
      _ ≤ (2 * Real.sqrt N) * (2 * (N : ℝ)) :=
        mul_le_mul (by linarith only [hg, hs]) (by linarith only [hsq])
          (by positivity) (by positivity)
      _ = _ := by ring
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N from hN)
  have log_eq : Real.log (product 1 N) = primeSum N := by
    simp [log_product_eq_sum, primeSum]
  rw [log_eq, Nat.totient_one, Nat.cast_one, mul_one, Real.rpow_add hN0,
    Real.rpow_one, ← Real.sqrt_eq_rpow]
  apply le_trans _ ((lower n hn).trans (primeSum_mono hnN))
  linarith only [hdiff, mul_le_mul_of_nonneg_left hcube hK]

theorem fromPrimeSquares (h : PrimeSquareLower) : _root_.RiemannHypothesis :=
  fromProductLower (productLower_of_squares h)

end RHRed
