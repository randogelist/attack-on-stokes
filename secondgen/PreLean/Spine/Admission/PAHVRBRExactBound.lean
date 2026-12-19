import PreLean.Spine.Admission.PAHVRBRFactorial
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Quantitative bounds for the exact shifted response

The surviving terms share a factorial denominator. When N is at most
(d + 2)^3, even the elementary bound 4^(-d) on the factors suffices
for geometric decay in the shift order d.
-/

noncomputable section

namespace Secondgen.Admission

/-- Total absolute mass of the weighted Dirichlet coefficients. -/
def brMass (p : Poly) : ℝ := ∑' n, ‖mangoldtBeta p.vars p n‖

theorem brMass_nonneg (p : Poly) : 0 ≤ brMass p := tsum_nonneg fun _ => norm_nonneg _

theorem brShift_exact_hasSum (p : Poly) (d N : ℕ) :
    HasSum (fun n => mangoldtBeta p.vars p n * brFactor d n * brBase n ^ N)
      (brShift d (brExact p) N) := by
  induction d generalizing N with
  | zero =>
    simpa only [brFactor, Finset.range_zero, Finset.prod_empty, mul_one, brBase, brShift,
      brExact] using ahvrBinomial_hasSum p.vars p N
  | succ d ih =>
    rw [brShift]
    refine ((ih (N + 1)).sub ((ih N).mul_left (brBase (d + 1)))).congr_fun ?_
    intro n
    rw [brFactor_succ, pow_succ]
    ring

private theorem brShift_exact_majorant (p : Poly) (d N : ℕ) (F : ℝ)
    (hF : 0 ≤ F) (hf : ∀ m : ℕ, d < m → ‖brFactor d m‖ ≤ F) :
    ‖brShift d (brExact p) N‖ ≤ brMass p * F * Real.exp ((N : ℝ) * point (d + 1)) := by
  have hs : HasSum (fun n => ‖mangoldtBeta p.vars p n‖) (brMass p) := by
    apply Summable.hasSum
    apply summable_norm_iff.mpr
    simpa only [pow_zero, mul_one] using (ahvr_even_hasSum p.vars p 0).summable
  refine (brShift_exact_hasSum p d N).norm_le_of_bounded
    ((hs.mul_right F).mul_right (Real.exp ((N : ℝ) * point (d + 1)))) ?_
  intro m
  rcases lt_or_ge d m with h | h
  · rw [norm_mul, norm_mul]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (hf m h) (norm_nonneg _))
      (brBase_exp_bound h N) (norm_nonneg _) (mul_nonneg (norm_nonneg _) hF)
  by_cases hm : m = 0
  · subst m
    simp [mangoldtBeta, ArithmeticFunction.vonMangoldt_apply_one]
  rw [brFactor_zero (Nat.pos_of_ne_zero hm) h, mul_zero, zero_mul, norm_zero]
  exact mul_nonneg (mul_nonneg (norm_nonneg _) hF) (Real.exp_pos _).le

theorem brShift_exact_factorial (p : Poly) (d N : ℕ) :
    ‖brShift d (brExact p) N‖ ≤ brMass p * (1 / (Nat.factorial (d + 1) : ℝ) ^ 2) *
      Real.exp ((N : ℝ) * point (d + 1)) :=
  brShift_exact_majorant p d N _ (by positivity) (fun _ hm => brFactor_bound hm)

/-- A convenient bound with a fixed geometric base for the cubic range. -/
theorem brShift_exact_cube (p : Poly) (d N : ℕ) (h : N ≤ (d + 2) ^ 3) :
    ‖brShift d (brExact p) N‖ ≤ 9 * brMass p * (3 / 4 : ℝ) ^ d := by
  have hm := brMass_nonneg p
  have he : (N : ℝ) * point (d + 1) ≤ (d : ℝ) + 2 := by
    rw [point, Nat.cast_add, Nat.cast_one, show (d : ℝ) + 1 + 1 = d + 2 by ring,
      ← mul_div_assoc, mul_one, div_le_iff₀ (by positivity), ← pow_succ']
    exact_mod_cast h
  have hex : Real.exp ((N : ℝ) * point (d + 1)) ≤ 3 ^ (d + 2) := by
    refine (Real.exp_le_exp.mpr he).trans ?_
    rw [show (d : ℝ) + 2 = ((d + 2 : ℕ) : ℝ) * 1 by push_cast; ring, Real.exp_nat_mul]
    exact pow_le_pow_left₀ (Real.exp_pos _).le Real.exp_one_lt_three.le _
  refine (brShift_exact_majorant p d N ((1 / 4 : ℝ) ^ d) (by positivity)
    (fun _ hn => brFactor_four_bound hn)).trans ?_
  calc
    _ ≤ brMass p * (1 / 4 : ℝ) ^ d * 3 ^ (d + 2) := mul_le_mul_of_nonneg_left hex (by positivity)
    _ = _ := by rw [pow_add, div_pow, one_pow, div_pow]; ring

end Secondgen.Admission
