import ZETA7_GDMRH_CONDITIONAL.Spine.Core
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Rat.Cast.Lemmas
import Lean.Elab.Tactic.Omega
import Lean.Elab.Tactic.NormCast

set_option autoImplicit false
noncomputable section
open Set Filter Topology AttackOnZetaSeriousCandidateKGRH
open scoped Topology

namespace Zeta7GDMRH

def phaseAt (k n : ℕ) (α : ℝ) : ℂ :=
  Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (α : ℂ) * (kingsPolynomial k n : ℂ))

theorem phaseAt_norm (k n : ℕ) (α : ℝ) : ‖phaseAt k n α‖ = 1 := by
  unfold phaseAt
  rw [Complex.norm_exp]
  simp [Complex.mul_re]

theorem phaseAt_continuous (k n : ℕ) : Continuous (phaseAt k n) := by
  unfold phaseAt
  fun_prop

theorem complex_exp_rat_phase_eq_one (r : ℚ) (m : ℕ) (hm : r.den ∣ m) :
    Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (r : ℂ) * (m : ℂ)) = 1 := by
  obtain ⟨t, ht⟩ := hm
  have hden : (r.den : ℂ) ≠ 0 := by exact_mod_cast r.den_pos.ne'
  have harg : 2 * (Real.pi : ℂ) * Complex.I * (r : ℂ) * (m : ℂ) =
      ((r.num * t : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
    rw [Rat.cast_def, ht]
    push_cast
    field_simp [hden] <;> ring
  rw [harg, Complex.exp_int_mul_two_pi_mul_I]

theorem phase_one_on_progression (k L n : ℕ) (hL : 2 ≤ L) (r : ℚ)
    (hr : oddZeta k = (r : ℝ)) (hqL : r.den ∣ L)
    (hclass : (n : ZMod L) = 1) : phaseAt k n (oddZeta k) = 1 := by
  letI : NeZero L := ⟨by omega⟩
  have hclass' : (n : ZMod L) = ((1 : ℕ) : ZMod L) := by
    simpa only [Nat.cast_one] using hclass
  have hLdiv : L ∣ n - 1 :=
    ((ZMod.natCast_eq_natCast_iff n 1 L).mp hclass').symm.dvd'
  have hqdiv : r.den ∣ n - 1 := Nat.dvd_trans hqL hLdiv
  have hqQ : r.den ∣ kingsPolynomial k n :=
    dvd_mul_of_dvd_right hqdiv (n ^ (3 * k - 1))
  unfold phaseAt
  rw [hr]
  simpa only [Complex.ofReal_ratCast] using complex_exp_rat_phase_eq_one r (kingsPolynomial k n) hqQ

def rationalPhasePrimeSeries (k L : ℕ) (α σ : ℝ) : ℂ :=
  (L.totient : ℂ) * ∑' n : ℕ, (primeTerm L n σ : ℂ) * phaseAt k n α

theorem rationalPhasePrimeSeries_continuous (k L : ℕ) (hL : 2 ≤ L)
    (σ : ℝ) (hσ : 1 < σ) : Continuous (fun α : ℝ => rationalPhasePrimeSeries k L α σ) := by
  unfold rationalPhasePrimeSeries
  apply continuous_const.mul
  apply continuous_tsum (u := fun n => primeTerm L n σ)
  · intro n
    exact continuous_const.mul (phaseAt_continuous k n)
  · exact primeSeries_summable L hL σ hσ
  · intro n α
    rw [norm_mul, phaseAt_norm, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (primeTerm_nonneg_local L n σ)]

theorem rationalPhasePrimeSeries_collapse {k L : ℕ} (hL : 2 ≤ L)
    (r : ℚ) (hr : oddZeta k = (r : ℝ)) (hqL : r.den ∣ L) (σ : ℝ) :
    rationalPhasePrimeSeries k L (oddZeta k) σ =
      (L.totient : ℂ) * (primeSeries L σ : ℂ) := by
  unfold rationalPhasePrimeSeries primeSeries
  rw [Complex.ofReal_tsum]
  congr 1
  apply tsum_congr
  intro n
  by_cases hn : n.Prime ∧ (n : ZMod L) = 1
  · rw [phase_one_on_progression k L n hL r hr hqL hn.2, mul_one]
  · simp [primeTerm, progressionPrimeWeight_eq_conjunction, hn]

end Zeta7GDMRH
