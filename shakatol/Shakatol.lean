import Mathlib
import LeanPaper.ExternalPi.PiTranscendental

/-!
# SHAKATOL — odd-zeta transcendence alternative

The public integer-indexed theorem is `Shakatol.SHAKATOL`.
The slope proof uses the reflection formula near the negative even integer.
The arithmetic argument imports Lindemann's theorem from the pinned π proof.
-/

open Filter
open scoped Topology

namespace Shakatol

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

/-- Arithmetic consequence of the quotient identity at a trivial zero. -/
theorem alternative_of_quotient {z d : ℂ} {n : ℕ} (hn : 0 < n)
    (q : ℚ) (hq : q ≠ 0)
    (hr : z / d = (q : ℂ) * (Real.pi : ℂ) ^ n) :
    Transcendental ℚ z ∨ Transcendental ℚ d := by
  have hp : Transcendental ℚ (Real.pi : ℂ) :=
    (transcendental_algebraMap_iff (R := ℚ)
      (algebraMap ℝ ℂ).injective).2
      LeanFormalizations.Transcendence.transcendental_pi_axiomClean
  by_cases hz : IsAlgebraic ℚ z
  · right
    intro hd
    have hquot : IsAlgebraic ℚ (z / d) := by
      simpa only [div_eq_mul_inv] using hz.mul hd.inv
    rw [hr] at hquot
    have hcoeff : IsAlgebraic ℚ (q : ℂ) := isAlgebraic_algebraMap q
    have hqC : (q : ℂ) ≠ 0 := by exact_mod_cast hq
    apply hp.pow hn
    simpa [← mul_assoc, hqC] using hcoeff.inv.mul hquot
  · exact Or.inl hz

/-- At odd weight 2k+1 the zeta value or the derivative at the
corresponding trivial zero is transcendental over the rationals. -/
theorem SHAKATOL_nat (k : ℕ) (hk : 0 < k) :
    Transcendental ℚ (riemannZeta (2 * (k : ℂ) + 1)) ∨
    Transcendental ℚ (deriv riemannZeta (-(2 * (k : ℂ)))) := by
  let z := riemannZeta (2 * (k : ℂ) + 1)
  let d := deriv riemannZeta (-(2 * (k : ℂ)))
  let p : ℂ := Real.pi
  let f : ℂ := (2 * k).factorial
  let a := (-1 : ℂ)^k * f
  let q : ℚ := (2 * (2 : ℚ) ^ (2*k)) / ((-1 : ℚ)^k * (2*k).factorial)
  have hp : p ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hf : f ≠ 0 := by
    dsimp [f]
    exact_mod_cast Nat.factorial_ne_zero (2*k)
  have ha : a ≠ 0 := mul_ne_zero (pow_ne_zero _ (by norm_num)) hf
  have hden : 2 * (2*p)^(2*k) ≠ 0 := by
    exact mul_ne_zero (by norm_num) (pow_ne_zero _ (mul_ne_zero (by norm_num) hp))
  have hz : z ≠ 0 := by
    apply riemannZeta_ne_zero_of_one_lt_re
    have hr : (2*(k : ℂ)+1).re = 2*(k : ℝ)+1 := by simp [Complex.add_re, Complex.mul_re]
    rw [hr]
    linarith [show 0 < (k : ℝ) by exact_mod_cast hk]
  have hs : d = a*z / (2 * (2*p)^(2*k)) := zeta_slope k hk
  have hd : d ≠ 0 := by rw [hs]; exact div_ne_zero (mul_ne_zero ha hz) hden
  have hmul := (eq_div_iff hden).mp hs
  have hq : q ≠ 0 := by
    dsimp [q]
    apply div_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ (by norm_num)))
    apply mul_ne_zero (pow_ne_zero _ (by norm_num))
    exact_mod_cast Nat.factorial_ne_zero (2*k)
  have hc : (q : ℂ) = (2 * (2 : ℂ)^(2*k)) / a := by
    dsimp [q,a,f]
    push_cast <;> ring
  apply alternative_of_quotient (n := 2*k) (by omega) q hq
  change z / d = (q : ℂ) * p ^ (2*k)
  calc
    z / d = (2 * (2 : ℂ)^(2*k) * p^(2*k)) / a := by
      apply (div_eq_div_iff hd ha).2
      calc
        z*a = a*z := mul_comm _ _
        _ = d * (2 * (2*p)^(2*k)) := hmul.symm
        _ = (2 * (2 : ℂ)^(2*k) * p^(2*k)) * d := by rw [mul_pow]; ring
    _ = _ := by rw [hc]; ring

/-- The integer-indexed form of SHAKATOL (SK12 in the B-Tier proof). -/
theorem SHAKATOL (k : ℤ) (hk : 1 ≤ k) :
    Transcendental ℚ (riemannZeta (2 * (k : ℂ) + 1)) ∨
    Transcendental ℚ (deriv riemannZeta (-(2 * (k : ℂ)))) := by
  have hn : 0 < k.toNat := by omega
  have he : (k.toNat : ℤ) = k := Int.toNat_of_nonneg (by omega)
  have heC : (k.toNat : ℂ) = (k : ℂ) := by exact_mod_cast he
  simpa only [heC] using SHAKATOL_nat k.toNat hn

end Shakatol
