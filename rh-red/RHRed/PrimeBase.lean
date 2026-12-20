import IdentityClosure
import RateTransfer
import RHNative.ZeroExclusion

/-!
Ordinary RH from one signed estimate for the actual prime powers.
This module does not import the compact arithmetic estimate. None of
the bounds below is assumed as an axiom or provided by an RH theorem.
-/

namespace RHRed
open GRHReorg.SignedLandau

/-- Only the trivial character at modulus one is needed. -/
theorem zeta_ne_of_primitive {σ : ℝ} (hσ : 0 < σ)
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

/-- The first Riesz sum at level one. -/
noncomputable def primeSum (N : ℕ) : ℝ :=
  ∑ j ∈ Finset.Icc 0 N, ((N : ℝ) - j) * ArithmeticFunction.vonMangoldt j

/-- This is the entire outstanding arithmetic input. No characters,
auxiliary primes, progression parameters or real powers are needed. -/
def PrimeSquareLower : Prop :=
  ∃ K : ℝ, 0 ≤ K ∧ ∀ n : ℕ, 1 ≤ n →
    (n : ℝ)^4 / 2 - K * (n : ℝ)^3 ≤ primeSum (n^2)

end RHRed
