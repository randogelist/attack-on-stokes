import PreLean.Spine.Admission.AHVRDifferential.Spine.Extraction
import Mathlib.Tactic.NormNum

/-!
# Arithmetic and Euler representations of the same ratio

The GP atom at n refers to the integer n + 1. Logarithmic moments use
positive logarithms, while a derivative of order m contributes sign (-1)^m.
All representations below hold for arbitrary polynomials.
-/

set_option autoImplicit false
noncomputable section

namespace Secondgen.Admission.AHVRDifferential

open Filter
open scoped Topology

private theorem feature_eq_atom (i : Index) (n : ℕ) :
    ((GP.weight n * GP.feature i.1 i.2 n : ℝ) : ℂ) = atom i ((n + 1 : ℕ) : ℝ) := by
  have hg := AHVRInputs.AX04 i.1 i.2 0 n
  rw [pow_zero, mul_one, LSeries.term_of_ne_zero (Nat.succ_ne_zero n),
    Complex.cpow_natCast, Nat.add_zero] at hg
  have hn : 0 ≤ ((n + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
  rw [hg, atom, exponent, Complex.ofReal_log hn, Complex.ofReal_natCast,
    neg_eq_neg_one_mul (Complex.log ((n + 1 : ℕ) : ℂ)), mul_pow, mul_div_assoc]

/-- The pointwise reading is the normalized GP arithmetic row. -/
theorem reading_eq_beta (P : Poly) (a : Index) (n : ℕ) :
    reading P a (n + 1) = scale a ((n + 1 : ℕ) : ℝ) * beta P.vars P n := by
  unfold reading beta
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro i _
  rw [feature_eq_atom i n]
  exact mul_left_comm _ _ _

theorem reading_eq_mangoldtBeta (P : Poly) (a : Index) (n : ℕ) :
    (ArithmeticFunction.vonMangoldt (n + 1) : ℂ) * reading P a (n + 1) =
      scale a ((n + 1 : ℕ) : ℝ) * mangoldtBeta P.vars P n := by
  rw [reading_eq_beta, mangoldtBeta, mul_left_comm]

/-- The GP rows see the same partial as the high moments. -/
theorem beta_limit (P : Poly) (a : Index) (ha : IsLead P.vars a) :
    Tendsto (fun n : ℕ => scale a ((n + 1 : ℕ) : ℝ) * beta P.vars P n)
      atTop (𝓝 (gradient P a)) := by
  have h := (reading_limit P a ha).comp (tendsto_add_atTop_nat 1)
  exact h.congr' (Eventually.of_forall fun n => reading_eq_beta P a n)

/-- The Dirichlet series equals the correction pairing minus the germ pairing. -/
theorem eulerPairing_hasSum (I : Finset Index) (P : Poly) (s : ℂ) (hs : -2 < s.re) :
    HasSum (fun n : ℕ => mangoldtBeta I P n / (((n + 1 : ℕ) : ℂ) ^ s))
      (PFunctional I P (ahvrCorrectionJet s) - PFunctional I P (ahvrGermJet s)) := by
  rw [← AHVRInputs.AX10 I P s hs]
  exact AHVRInputs.AX05 I P s hs

/-- Raise only the order of the Euler derivatives at each fixed odd argument. -/
def raisedEuler (N : ℕ) (i : Index) : ℂ :=
  ahvrCorrectionJet 0 (i.1, N + i.2) - ahvrGermJet 0 (i.1, N + i.2)

theorem raisedEuler_eq (N : ℕ) (i : Index) :
    raisedEuler N i = (-1 : ℂ) ^ (N + i.2) * moment (N + i.2) (exponent i) := by
  have h := AHVRInputs.AX06 (0 : ℂ) (by norm_num [Complex.zero_re]) (i.1, N + i.2)
  rw [raisedEuler, h, sub_sub_cancel]
  simp only [ahvrTangent, zero_add, moment, exponent]

theorem raisedEuler_denominator (a : Index) (N : ℕ) :
    raisedEuler N a = (-1 : ℂ) ^ (N + a.2) * denominator a N :=
  raisedEuler_eq N a

theorem raisedEuler_ne_zero (a : Index) (N : ℕ) : raisedEuler N a ≠ 0 := by
  rw [raisedEuler_denominator]
  have hs : (-1 : ℂ) ≠ 0 := neg_ne_zero.mpr one_ne_zero
  exact mul_ne_zero (pow_ne_zero (N + a.2) hs) (denominator_ne_zero a N)

private theorem sign_pair (N m k : ℕ) :
    (-1 : ℂ) ^ (N + m) * (-1 : ℂ) ^ (m + k) = (-1 : ℂ) ^ (N + k) := by
  rw [← pow_add, show N + m + (m + k) = N + k + 2 * m by omega, pow_add, pow_mul]
  norm_num

/-- A single common sign converts the whole raised pairing into the numerator. -/
theorem raisedEuler_numerator (P : Poly) (a : Index) (N : ℕ) :
    PFunctional P.vars P (raisedEuler N) = (-1 : ℂ) ^ (N + a.2) * numerator P a N := by
  unfold PFunctional numerator
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro i _
  rw [raisedEuler_eq, ← sign_pair N a.2 i.2]
  ac_rfl

def eulerRatio (P : Poly) (a : Index) (N : ℕ) : ℂ :=
  PFunctional P.vars P (raisedEuler N) / raisedEuler N a

theorem eulerRatio_eq (P : Poly) (a : Index) (N : ℕ) :
    eulerRatio P a N = ratio P a N := by
  have hsign : (-1 : ℂ) ^ (N + a.2) ≠ 0 := pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)
  rw [eulerRatio, raisedEuler_numerator P a N, raisedEuler_denominator, ratio,
    mul_div_mul_left _ _ hsign]

theorem eulerRatio_limit (P : Poly) (a : Index) (ha : IsLead P.vars a) :
    Tendsto (eulerRatio P a) atTop (𝓝 (gradient P a)) :=
  (moment_ratio_limit P a ha).congr'
    (Eventually.of_forall fun N => (eulerRatio_eq P a N).symm)

/-- At order zero the unshifted arithmetic sum reads the ratio directly. -/
theorem ratio_zero_hasSum (P : Poly) (a : Index) :
    HasSum (fun n : ℕ => mangoldtBeta P.vars P n / raisedEuler 0 a)
      (ratio P a 0) := by
  have h := eulerPairing_hasSum P.vars P (0 : ℂ) (by norm_num [Complex.zero_re])
  have he : PFunctional P.vars P (raisedEuler 0) =
      PFunctional P.vars P (ahvrCorrectionJet 0) - PFunctional P.vars P (ahvrGermJet 0) := by
    unfold PFunctional
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl ?_
    intro i _
    rw [← mul_sub, raisedEuler, Nat.zero_add]
  rw [← he] at h
  simp only [Complex.cpow_zero, div_one] at h
  rw [← eulerRatio_eq P a 0, eulerRatio]
  simpa only [div_eq_mul_inv] using h.mul_right (raisedEuler 0 a)⁻¹

end Secondgen.Admission.AHVRDifferential

end
