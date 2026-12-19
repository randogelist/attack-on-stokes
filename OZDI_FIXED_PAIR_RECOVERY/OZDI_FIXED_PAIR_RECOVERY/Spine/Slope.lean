import Mathlib.Algebra.Field.Subfield.Basic
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Reflection at order one

The reflection conditions and slope proof are taken from shakatol/Shakatol.lean
at attack-on-stokes revision a1addf35aa24c4f12689815bd0fc333185d9376f.
Only the analytic part of that proof is needed here.
-/

open Filter
open scoped Topology

namespace OZDI.FixedPair

local notation "πc" => (Real.pi : ℂ)

private theorem reflection_conditions (z : ℂ) (hz : z.re < 0) :
    (∀ n : ℕ, 1 - z ≠ -(n : ℂ)) ∧ (1 - z ≠ 1) := by
  constructor
  · intro n h
    have hr := congrArg Complex.re h
    simp only [Complex.sub_re, Complex.one_re, Complex.neg_re, Complex.natCast_re] at hr
    linarith [show (0 : ℝ) ≤ (n : ℝ) by positivity]
  · intro h
    have hr := congrArg Complex.re h
    simp only [Complex.sub_re, Complex.one_re] at hr
    linarith

/-- Slope at each negative even integer, from the functional equation on a neighborhood. -/
theorem zeta_slope (k : ℕ) (hk : 0 < k) :
    deriv riemannZeta (-(2 * (k : ℂ))) =
      (-1 : ℂ)^k * ((2 * k).factorial : ℂ) * riemannZeta (2 * (k : ℂ) + 1) /
        (2 * (2 * πc)^(2 * k)) := by
  let w : ℂ := -(2 * (k : ℂ))
  let H : ℂ → ℂ := fun z =>
    2 * (2 * πc)^(z - 1) * Complex.Gamma (1 - z) * riemannZeta (1 - z)
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have hw : w.re < 0 := by
    norm_num [w, Complex.mul_re] <;> linarith
  have hpi : πc ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hbase : (2 * πc) ≠ 0 := mul_ne_zero (by norm_num) hpi
  have germ : riemannZeta =ᶠ[𝓝 w] (fun z => H z * Complex.sin ((πc / 2) * z)) := by
    have hn : ∀ᶠ z : ℂ in 𝓝 w, z.re < 0 := Complex.continuous_re.tendsto w (gt_mem_nhds hw)
    filter_upwards [hn] with z hz
    obtain ⟨hnat, hone⟩ := reflection_conditions z hz
    have hf := riemannZeta_one_sub hnat hone
    rw [show (1 : ℂ) - (1 - z) = z by ring,
        show -(1 - z) = z - 1 by ring,
        show πc * (1 - z) / 2 = πc / 2 - (πc / 2) * z by ring,
        Complex.cos_pi_div_two_sub] at hf
    calc
      riemannZeta z = _ := hf
      _ = H z * Complex.sin ((πc / 2) * z) := by dsimp only [H]; ring
  obtain ⟨hnat, hone⟩ := reflection_conditions w hw
  have hsub : DifferentiableAt ℂ (fun z : ℂ => 1 - z) w := by fun_prop
  have hpow : DifferentiableAt ℂ (fun z : ℂ => (2 * πc)^(z - 1)) w := by
    apply DifferentiableAt.const_cpow _ (Or.inl hbase)
    fun_prop
  have hG : DifferentiableAt ℂ (fun z : ℂ => Complex.Gamma (1 - z)) w :=
    (Complex.differentiableAt_Gamma _ hnat).comp w hsub
  have hZ : DifferentiableAt ℂ (fun z : ℂ => riemannZeta (1 - z)) w :=
    (differentiableAt_riemannZeta hone).comp w hsub
  have hH : DifferentiableAt ℂ H w := by
    dsimp only [H]
    exact (((differentiableAt_const (2 : ℂ)).mul hpow).mul hG).mul hZ
  have hlin : HasDerivAt (fun z : ℂ => (πc / 2) * z) (πc / 2) w := by
    simpa only [mul_one] using (hasDerivAt_id' w).const_mul (πc / 2)
  have harg : (πc / 2) * w = -((k : ℂ) * πc) := by dsimp only [w]; ring
  have hs : Complex.sin ((πc / 2) * w) = 0 := by
    rw [harg, Complex.sin_neg, Complex.sin_nat_mul_pi, neg_zero]
  have hc : Complex.cos ((πc / 2) * w) = (-1 : ℂ)^k := by
    rw [harg, Complex.cos_neg]
    simpa only [Complex.ofReal_cos, Complex.ofReal_mul, Complex.ofReal_natCast,
      Complex.ofReal_pow, Complex.ofReal_neg, Complex.ofReal_one] using
      congrArg Complex.ofReal (Real.cos_nat_mul_pi k)
  have hd := ((hH.hasDerivAt.mul hlin.csin).congr_of_eventuallyEq germ).deriv
  have hexp : w - 1 = -((2 * k + 1 : ℕ) : ℂ) := by dsimp only [w]; push_cast; ring
  have href : 1 - w = ((2 * k : ℕ) : ℂ) + 1 := by dsimp only [w]; push_cast; ring
  change deriv riemannZeta w = _
  calc
    deriv riemannZeta w = H w * ((-1 : ℂ)^k * (πc / 2)) := by
      simpa only [hs, hc, mul_zero, zero_add] using hd
    _ = _ := by
      dsimp only [H]
      rw [hexp, Complex.cpow_neg, Complex.cpow_natCast, pow_succ, href,
        Complex.Gamma_nat_eq_factorial]
      push_cast
      field_simp [hbase, hpi] <;> ring

theorem zeta_value_ne_zero (k : ℕ) (hk : 0 < k) :
    riemannZeta (2 * (k : ℂ) + 1) ≠ 0 := by
  apply riemannZeta_ne_zero_of_one_lt_re
  have hr : (2*(k : ℂ)+1).re = 2*(k : ℝ)+1 := by simp [Complex.add_re, Complex.mul_re]
  rw [hr]
  linarith [show 0 < (k : ℝ) by exact_mod_cast hk]

theorem zeta_slope_ne_zero (k : ℕ) (hk : 0 < k) :
    deriv riemannZeta (-(2 * (k : ℂ))) ≠ 0 := by
  rw [zeta_slope k hk]
  have hp : πc ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hf : ((2 * k).factorial : ℂ) ≠ 0 := by
    exact_mod_cast Nat.factorial_ne_zero (2 * k)
  exact div_ne_zero (mul_ne_zero
    (mul_ne_zero (pow_ne_zero _ (by norm_num)) hf) (zeta_value_ne_zero k hk))
    (mul_ne_zero (by norm_num) (pow_ne_zero _ (mul_ne_zero (by norm_num) hp)))

/-- The order-zero value and reflected slope recover the corresponding even power of π. -/
theorem pi_pow_mem_of_pair (K : Subfield ℂ) (k : ℕ) (hk : 0 < k)
    (ha : riemannZeta (2 * (k : ℂ) + 1) ∈ K)
    (hb : deriv riemannZeta (-(2 * (k : ℂ))) ∈ K) :
    πc ^ (2 * k) ∈ K := by
  have hp : πc ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hden : 2 * (2 * πc) ^ (2 * k) ≠ 0 :=
    mul_ne_zero (by norm_num) (pow_ne_zero _ (mul_ne_zero (by norm_num) hp))
  have hs := (eq_div_iff hden).mp (zeta_slope k hk)
  have hc : (2 : ℂ) * 2 ^ (2 * k) ≠ 0 :=
    mul_ne_zero (by norm_num) (pow_ne_zero _ (by norm_num))
  have he : πc ^ (2 * k) =
      ((-1 : ℂ) ^ k * ((2 * k).factorial : ℂ) * riemannZeta (2 * (k : ℂ) + 1)) /
        (deriv riemannZeta (-(2 * (k : ℂ))) * (2 * 2 ^ (2 * k))) := by
    apply (eq_div_iff (mul_ne_zero (zeta_slope_ne_zero k hk) hc)).2
    rw [← hs, mul_pow]
    ring
  have htwo : (2 : ℂ) ∈ K := by simpa using (natCast_mem K 2)
  rw [he]
  exact K.div_mem
    (K.mul_mem (K.mul_mem (pow_mem (K.neg_mem K.one_mem) k)
      (natCast_mem K (2 * k).factorial)) ha)
    (K.mul_mem hb (K.mul_mem htwo (pow_mem htwo (2 * k))))

theorem pi_sq_mem_of_three (K : Subfield ℂ) (ha : riemannZeta 3 ∈ K)
    (hb : deriv riemannZeta (-2) ∈ K) : πc ^ 2 ∈ K := by
  have h := pi_pow_mem_of_pair K 1 (by decide)
  norm_num at h
  exact h ha hb

end OZDI.FixedPair
