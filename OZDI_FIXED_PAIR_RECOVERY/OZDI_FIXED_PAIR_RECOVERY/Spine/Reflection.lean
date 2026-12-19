import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Local reflection at a negative even integer

Absorb all constant factors and the finite gamma shift into a polynomial
whose value at the origin is nonzero. The remaining factors have no
dependence on the integer shift except for the positive zeta argument.
-/

open Filter Polynomial
open scoped Topology

namespace OZDI.FixedPair

local notation "πc" => (Real.pi : ℂ)

private theorem gamma_polynomial (n : ℕ) :
    ∃ Q : Polynomial ℂ, Q.eval 0 ≠ 0 ∧ (∀ σ : ℂ ≃+* ℂ, Q.map σ.toRingHom = Q) ∧ ∀ z : ℂ, z.re < 1 →
      Complex.Gamma ((n : ℂ) + 1 - z) = Q.eval z * Complex.Gamma (1 - z) := by
  induction n with
  | zero =>
    refine ⟨1, by simp, by intro σ; simp, ?_⟩
    intro z _
    simp
  | succ n ih =>
    obtain ⟨Q, hQ, hfix, hΓ⟩ := ih
    refine ⟨(C ((n : ℂ) + 1) - X) * Q, ?_, ?_, ?_⟩
    · rw [eval_mul, eval_sub, eval_C, eval_X, sub_zero]
      refine mul_ne_zero ?_ hQ
      rw [← Nat.cast_add_one]
      exact Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
    · intro σ
      rw [Polynomial.map_mul, hfix σ]
      simp
    · intro z hz
      have hn : (n : ℂ) + 1 - z ≠ 0 := by
        intro he
        have hr := congrArg Complex.re he
        simp only [Complex.sub_re, Complex.add_re, Complex.natCast_re, Complex.one_re,
          Complex.zero_re] at hr
        linarith [show (0 : ℝ) ≤ n by positivity]
      rw [show ((n + 1 : ℕ) : ℂ) + 1 - z = ((n : ℂ) + 1 - z) + 1 by push_cast; ring,
        Complex.Gamma_add_one _ hn, hΓ z hz, eval_mul, eval_sub, eval_C, eval_X,
        mul_assoc]

theorem reflection_shape_fixed (k : ℕ) (hk : 0 < k) :
    ∃ P : Polynomial ℂ, P.eval 0 ≠ 0 ∧
      (∀ σ : ℂ ≃+* ℂ, σ (πc^2) = πc^2 →
        ∀ z : ℂ, (P.map σ.toRingHom).eval z * Complex.sin (z / 2 * σ πc) =
          P.eval z * Complex.sin (z / 2 * πc)) ∧ ∀ᶠ z : ℂ in 𝓝 (0 : ℂ),
      riemannZeta (-(2 * (k : ℂ)) + z) =
        P.eval z * (2 * πc) ^ z * Complex.Gamma (1 - z) *
          Complex.sin (z / 2 * πc) * riemannZeta (2 * (k : ℂ) + 1 - z) := by
  obtain ⟨Q, hQ, hfix, hΓ⟩ := gamma_polynomial (2 * k)
  let c : ℂ := 2 * (2 * πc) ^ (-(2 * (k : ℂ) + 1)) * (-1 : ℂ) ^ k
  have hbase : 2 * πc ≠ 0 :=
    mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  have hc : c ≠ 0 := mul_ne_zero
    (mul_ne_zero (by norm_num) (Complex.cpow_ne_zero_iff.mpr (Or.inl hbase)))
    (pow_ne_zero _ (by norm_num))
  refine ⟨C c * Q, ?_, ?_, ?_⟩
  · rw [eval_mul, eval_C]
    exact mul_ne_zero hc hQ
  · intro σ he z
    have hc' : c = 2 * ((2 * πc) ^ (2*k+1 : ℕ))⁻¹ * (-1 : ℂ)^k := by
      dsimp only [c]
      have hn : (2 * (k : ℂ) + 1) = ((2*k+1 : ℕ) : ℂ) := by push_cast <;> rfl
      rw [Complex.cpow_neg, hn, Complex.cpow_natCast]
    have hsign : σ πc = πc ∨ σ πc = -πc := by
      rw [map_pow] at he
      exact sq_eq_sq_iff_eq_or_eq_neg.mp he
    rw [Polynomial.map_mul, Polynomial.map_C, hfix σ, eval_mul, eval_C,
      eval_mul, eval_C, hc']
    change σ (2 * ((2 * πc) ^ (2*k+1 : ℕ))⁻¹ * (-1 : ℂ)^k) * _ * _ = _
    rw [map_mul, map_mul, map_inv₀, map_pow, map_mul, map_ofNat, map_pow, map_neg, map_one]
    rcases hsign with hs | hs
    · rw [hs]
    · have hpow : (2 * -πc) ^ (2*k+1 : ℕ) = -(2 * πc) ^ (2*k+1 : ℕ) := by
        rw [mul_neg, pow_succ, pow_succ, pow_mul, neg_sq, ← pow_mul, mul_neg]
      rw [hs, hpow, inv_neg, mul_neg (z / 2), Complex.sin_neg]
      ring
  · have hn : ∀ᶠ z : ℂ in 𝓝 (0 : ℂ), z.re < 1 :=
      Complex.continuous_re.tendsto 0 (gt_mem_nhds (by simp))
    filter_upwards [hn] with z hz
    let s : ℂ := 2 * (k : ℂ) + 1 - z
    have hs : 1 < s.re := by
      have hr : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
      simp [s, Complex.sub_re, Complex.add_re, Complex.mul_re] <;> linarith
    have hneg : ∀ j : ℕ, s ≠ -(j : ℂ) := by
      intro j he
      have hr := congrArg Complex.re he
      simp only [Complex.neg_re, Complex.natCast_re] at hr
      linarith [show (0 : ℝ) ≤ j by positivity]
    have hone : s ≠ 1 := by
      intro he
      rw [he, Complex.one_re] at hs
      exact lt_irrefl _ hs
    have hcos : Complex.cos ((k : ℂ) * πc) = (-1 : ℂ) ^ k := by
      simpa only [Complex.ofReal_cos, Complex.ofReal_mul, Complex.ofReal_natCast,
        Complex.ofReal_pow, Complex.ofReal_neg, Complex.ofReal_one] using
        congrArg Complex.ofReal (Real.cos_nat_mul_pi k)
    have htrig : Complex.cos (πc * s / 2) =
        Complex.sin (z / 2 * πc) * (-1 : ℂ) ^ k := by
      rw [show πc * s / 2 = πc / 2 - (z / 2 * πc - (k : ℂ) * πc) by
        dsimp only [s]; ring, Complex.cos_pi_div_two_sub, Complex.sin_sub,
        Complex.sin_nat_mul_pi, hcos, mul_zero, sub_zero]
    have hgamma : Complex.Gamma s = Q.eval z * Complex.Gamma (1 - z) := by
      simpa only [s, Nat.cast_mul, Nat.cast_ofNat] using hΓ z hz
    have hpow : (2 * πc) ^ (-s) = (2 * πc) ^ (-(2 * (k : ℂ) + 1)) * (2 * πc) ^ z := by
      rw [show -s = -(2 * (k : ℂ) + 1) + z by dsimp only [s]; ring,
        Complex.cpow_add _ _ hbase]
    rw [show -(2 * (k : ℂ)) + z = 1 - s by dsimp only [s]; ring,
      riemannZeta_one_sub hneg hone, htrig, hgamma, hpow, eval_mul, eval_C]
    dsimp only [c, s]
    ring

theorem reflection_shape_at_zero (k : ℕ) (hk : 0 < k) :
    ∃ P : Polynomial ℂ, P.eval 0 ≠ 0 ∧ ∀ᶠ z : ℂ in 𝓝 (0 : ℂ),
      riemannZeta (-(2 * (k : ℂ)) + z) =
        P.eval z * (2 * πc) ^ z * Complex.Gamma (1 - z) *
          Complex.sin (z / 2 * πc) * riemannZeta (2 * (k : ℂ) + 1 - z) := by
  obtain ⟨P,hP,_,h⟩ := reflection_shape_fixed k hk
  exact ⟨P,hP,h⟩

theorem reflection_shape (k : ℕ) (hk : 0 < k) :
    ∃ P : Polynomial ℂ, P ≠ 0 ∧ ∀ᶠ z : ℂ in 𝓝 (0 : ℂ),
      riemannZeta (-(2 * (k : ℂ)) + z) =
        P.eval z * (2 * πc) ^ z * Complex.Gamma (1 - z) *
          Complex.sin (z / 2 * πc) * riemannZeta (2 * (k : ℂ) + 1 - z) := by
  obtain ⟨P, hp, h⟩ := reflection_shape_at_zero k hk
  refine ⟨P, ?_, h⟩
  intro he
  apply hp
  rw [he, eval_zero]

end OZDI.FixedPair
