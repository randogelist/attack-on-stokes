import PreLean.Spine.Admission.AHVRDifferential.Spine.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.Tactic.NormNum

/-!
# Positive masses for the principal AHVR moments

AX01 supplies the common half-plane. AX02 estimates the norms of the
summands and AX03 identifies their sum. Both use the same termwise
conversion, including the L-series convention at index zero.
-/

set_option autoImplicit false

namespace Secondgen.Admission.AHVRDifferential

open AHVR.PrimeReconstruction

theorem logArg_nonneg (n : ℕ) : 0 ≤ logArg n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [logArg]
  · exact Real.log_nonneg (Nat.one_le_cast.mpr hn)

theorem mass_nonneg (i : Index) (n : ℕ) : 0 ≤ mass i n :=
  div_nonneg
    (mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (pow_nonneg (logArg_nonneg n) _))
    (pow_nonneg (Nat.cast_nonneg n) _)

/-- Move the mass to ℂ before turning any division into multiplication by an inverse. -/
theorem ofReal_mass (i : Index) (n : ℕ) :
    (mass i n : ℂ) = (ArithmeticFunction.vonMangoldt n : ℂ) * (logArg n : ℂ) ^ i.2 /
      (n : ℂ) ^ exponent i := by
  simp only [mass, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_pow,
    Complex.ofReal_natCast]

/-- Every fixed logarithmic cutoff has a prime of positive mass beyond it. -/
theorem mass_large (i : Index) (B : ℝ) :
    ∃ n : ℕ, B < logArg n ∧ 0 < mass i n := by
  obtain ⟨m, hm⟩ := exists_nat_gt (Real.exp B)
  obtain ⟨p, hmp, hp⟩ := Nat.exists_infinite_primes m
  have hpos : (0 : ℝ) < p := Nat.cast_pos.mpr hp.pos
  have hw : 0 < ArithmeticFunction.vonMangoldt p :=
    ArithmeticFunction.vonMangoldt_pos_iff.mpr hp.prime.isPrimePow
  refine ⟨p, (Real.lt_log_iff_exp_lt hpos).mpr (hm.trans_le (Nat.cast_le.mpr hmp)), ?_⟩
  have hl : 0 < logArg p := Real.log_pos (Nat.one_lt_cast.mpr hp.one_lt)
  exact div_pos (mul_pos hw (pow_pos hl i.2)) (pow_pos hpos (exponent i))

private theorem moment_half_plane (i : Index) : 1 < (exponent i : ℂ).re := by
  simpa only [zero_add, exponent] using
    AHVRInputs.AX01 (0 : ℂ) (by norm_num [Complex.zero_re]) i

private theorem moment_term_eq (i : Index) (N n : ℕ) :
    LSeries.term (logWeightedCoeff (1 : DirichletCharacter ℂ 1) (N + i.2))
      (exponent i : ℂ) n = ((mass i n * logArg n ^ N : ℝ) : ℂ) := by
  by_cases hn : n = 0
  · subst n
    have hne : exponent i ≠ 0 := by unfold exponent; omega
    simp only [LSeries.term_zero, mass, Nat.cast_zero, zero_pow hne, div_zero,
      zero_mul, Complex.ofReal_zero]
  have ht : twistCoeff (1 : DirichletCharacter ℂ 1) n =
      (ArithmeticFunction.vonMangoldt n : ℂ) := by
    rw [twistCoeff, MulChar.one_apply (isUnit_of_subsingleton _), one_mul]
  rw [LSeries.term_of_ne_zero hn, logWeightedCoeff, ht, Complex.cpow_natCast,
    pow_add (Complex.log (n : ℂ)) N i.2]
  rw [Complex.ofReal_mul (mass i n) (logArg n ^ N), ofReal_mass i n,
    Complex.ofReal_pow (logArg n) N]
  simp only [logArg, Complex.natCast_log, div_eq_mul_inv]
  ac_rfl

/-- The unsigned real summands are precisely the norms in AX02. -/
theorem mass_summable (i : Index) (N : ℕ) :
    Summable (fun n : ℕ => mass i n * logArg n ^ N) := by
  have h := AHVRInputs.AX02 (1 : DirichletCharacter ℂ 1) (N + i.2)
    (moment_half_plane i)
  refine h.congr ?_
  intro n
  have hnonneg : 0 ≤ mass i n * logArg n ^ N :=
    mul_nonneg (mass_nonneg i n) (pow_nonneg (logArg_nonneg n) N)
  rw [moment_term_eq i N n, Complex.norm_of_nonneg hnonneg]

/-- Raising the logarithmic order by N keeps the odd argument fixed. -/
theorem moment_hasSum (i : Index) (N : ℕ) :
    HasSum (fun n : ℕ => ((mass i n * logArg n ^ N : ℝ) : ℂ))
      (moment (N + i.2) (exponent i)) := by
  unfold moment
  refine (AHVRInputs.AX03 (1 : DirichletCharacter ℂ 1) (N + i.2)
    (moment_half_plane i)).congr_fun ?_
  exact fun n => (moment_term_eq i N n).symm

theorem moment_eq_tsum (i : Index) (N : ℕ) :
    moment (N + i.2) (exponent i) =
      ((∑' n : ℕ, mass i n * logArg n ^ N : ℝ) : ℂ) := by
  rw [Complex.ofReal_tsum]
  exact (moment_hasSum i N).tsum_eq.symm

end Secondgen.Admission.AHVRDifferential
