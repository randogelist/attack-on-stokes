import HLChan.Composite194.Spine.Harmonic

/-!
A finite rational approximation to the signed Chan residual. Only the
logarithmic weights require approximation. The divisor coefficients and
the finite Euler product are represented exactly.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section

open MasterPackage.ChallengerDefinitions
open MasterPackage.HardyLittlewood.ChanEndpoints
open scoped Classical BigOperators

namespace MasterPackage.HardyLittlewood.Composite194

def ratCrossing (z N : ℕ) : ℚ :=
  if N.minFac ≤ z then
    ∑ r ∈ (Finset.Icc 1 z).filter
      (fun r => r ∣ N ∧ ¬ (N.minFac ∣ r) ∧ z < N.minFac * r),
        ((ArithmeticFunction.moebius r : ℤ) : ℚ)
  else 0

def ratSmallMain (s : Finset ℕ) (x : ℕ) : ℚ :=
  ∑ q ∈ Finset.Icc 1 (cut x),
    ((ArithmeticFunction.moebius q : ℤ) : ℚ) * (rootCount s q : ℚ) / (q : ℚ)

def ratSingularFactor (A : FiniteAffineSystem) (p : ℕ) : ℚ :=
  if p.Prime then
    (1 - (A.localRootCount p : ℚ) / (p : ℚ)) / (1 - 1 / (p : ℚ)) ^ A.forms.card
  else 1

def ratLocalMain (s : Finset ℕ) (x : ℕ) : ℚ :=
  ∏ p ∈ Finset.range (cut x + 1), ratSingularFactor (ShiftPattern.mk s).toAffineSystem p

def rowPrecision (k x : ℕ) : ℕ :=
  x * (k * (2 * x) ^ k) * (2 * cut x + 1)

/-- Combine the two coefficients of each weight before summation. -/
def ratResidual (k x : ℕ) (s : Finset ℕ) : ℚ :=
  (∑ n ∈ Finset.Icc 1 x, ratWeight (rowPrecision k x) s x n *
    (ratCrossing (cut x) (tupleProduct s n) - ratSmallMain s x)) +
    (x : ℚ) * ratLocalMain s x

private theorem castQ_sum (S : Finset ℕ) (f : ℕ → ℚ) :
    ((∑ a ∈ S, f a : ℚ) : ℝ) = ∑ a ∈ S, (f a : ℝ) :=
  map_sum (Rat.castHom ℝ) f S

private theorem castQ_prod (S : Finset ℕ) (f : ℕ → ℚ) :
    ((∏ a ∈ S, f a : ℚ) : ℝ) = ∏ a ∈ S, (f a : ℝ) :=
  map_prod (Rat.castHom ℝ) f S

theorem cast_ratCrossing (z N : ℕ) :
    (ratCrossing z N : ℝ) = crossing z N := by
  by_cases hp : N.minFac ≤ z
  · simp only [ratCrossing, crossing, if_pos hp, castQ_sum, Rat.cast_intCast, muR]
  · simp only [ratCrossing, crossing, if_neg hp, Rat.cast_zero]

theorem cast_ratSmallMain (s : Finset ℕ) (x : ℕ) :
    (ratSmallMain s x : ℝ) = smallMain s x := by
  simp only [ratSmallMain, smallMain, castQ_sum, Rat.cast_div, Rat.cast_mul,
    Rat.cast_intCast, Rat.cast_natCast, muR]

theorem cast_ratSingularFactor (A : FiniteAffineSystem) (p : ℕ) :
    (ratSingularFactor A p : ℝ) = A.singularFactor p := by
  by_cases hp : p.Prime
  · simp only [ratSingularFactor, FiniteAffineSystem.singularFactor, if_pos hp,
      Rat.cast_div, Rat.cast_sub, Rat.cast_one, Rat.cast_pow, Rat.cast_natCast]
  · simp only [ratSingularFactor, FiniteAffineSystem.singularFactor, if_neg hp, Rat.cast_one]

theorem cast_ratLocalMain (s : Finset ℕ) (x : ℕ) :
    (ratLocalMain s x : ℝ) = localMain s x := by
  simp only [ratLocalMain, localMain, castQ_prod, cast_ratSingularFactor]

private theorem row_mu_bound (q : ℕ) : |muR q| ≤ 1 := by
  by_cases hs : Squarefree q
  · simp [muR, ArithmeticFunction.moebius_apply_of_squarefree hs, abs_pow]
  · simp [muR, ArithmeticFunction.moebius_eq_zero_of_not_squarefree hs]

private theorem row_cross_bound (z N : ℕ) : |crossing z N| ≤ (z : ℝ) := by
  let S := (Finset.Icc 1 z).filter
    (fun r => r ∣ N ∧ ¬ (N.minFac ∣ r) ∧ z < N.minFac * r)
  have hc : S.card ≤ z := by
    have hsub : S ⊆ Finset.Icc 1 z := Finset.filter_subset _ _
    simpa [Nat.card_Icc] using Finset.card_le_card hsub
  by_cases hp : N.minFac ≤ z
  · simp only [crossing, if_pos hp]
    change |∑ r ∈ S, muR r| ≤ (z : ℝ)
    calc
      _ ≤ ∑ r ∈ S, |muR r| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _r ∈ S, (1 : ℝ) := Finset.sum_le_sum (fun r _ => row_mu_bound r)
      _ ≤ _ := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_one]
        exact_mod_cast hc
  · simp only [crossing, if_neg hp, abs_zero]
    exact Nat.cast_nonneg _

private theorem row_small_bound (s : Finset ℕ) (x : ℕ) :
    |smallMain s x| ≤ (cut x : ℝ) := by
  unfold smallMain
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _q ∈ Finset.Icc 1 (cut x), (1 : ℝ) := by
      apply Finset.sum_le_sum
      intro q hq
      have hq0 : 0 < (q : ℝ) := by
        exact_mod_cast (show 0 < q from (Finset.mem_Icc.mp hq).1)
      have hr : rootCount s q ≤ q := by
        have hsub : (Finset.range q).filter (fun a => q ∣ tupleProduct s a) ⊆ Finset.range q :=
          Finset.filter_subset _ _
        exact (Finset.card_le_card hsub).trans_eq (Finset.card_range q)
      have hr' : (rootCount s q : ℝ) ≤ q := by exact_mod_cast hr
      have hn : 0 ≤ (rootCount s q : ℝ) := Nat.cast_nonneg _
      rw [abs_div, abs_mul, abs_of_nonneg hn, abs_of_pos hq0]
      exact (div_le_one hq0).mpr ((mul_le_of_le_one_left hn (row_mu_bound q)).trans hr')
    _ = _ := by simp [Nat.card_Icc]

private theorem row_coeff_bound (s : Finset ℕ) (x n : ℕ) :
    |crossing (cut x) (tupleProduct s n) - smallMain s x| ≤ 2 * (cut x : ℝ) + 1 := by
  rw [sub_eq_add_neg]
  refine (abs_add_le _ _).trans ?_
  rw [abs_neg]
  linarith only [row_cross_bound (cut x) (tupleProduct s n), row_small_bound s x]

private theorem ratResidual_difference {k x : ℕ} (hx : 1 ≤ x) (s : Finset ℕ) :
    (ratResidual k x s : ℝ) - residual s x =
      ∑ n ∈ Finset.Icc 1 x, ((ratWeight (rowPrecision k x) s x n : ℝ) - weight s x n) *
        (crossing (cut x) (tupleProduct s n) - smallMain s x) := by
  rw [residual_eq s hx, totalMain]
  simp only [ratResidual, Rat.cast_add, castQ_sum, Rat.cast_mul, Rat.cast_sub,
    Rat.cast_natCast, cast_ratCrossing, cast_ratSmallMain, cast_ratLocalMain]
  simp only [sub_mul, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul] <;> ring

/-- Uniform error over the full box, including locally obstructed patterns. -/
theorem ratResidual_error {k x : ℕ} (hk : 2 ≤ k) (hx : 1 ≤ x)
    {s : Finset ℕ} (hs : s ∈ box k x) :
    |(ratResidual k x s : ℝ) - ChanEndpoints.residual s x| ≤ 1 := by
  let R := rowPrecision k x
  let E := (k : ℝ) * (2 * (x : ℝ)) ^ k
  let D := 2 * (cut x : ℝ) + 1
  have hR : 0 < R := by
    have hk0 : 0 < k := by omega
    have hx0 : 0 < x := hx
    unfold R rowPrecision
    positivity
  have hR' : 0 < (R : ℝ) := by exact_mod_cast hR
  have hscale : (R : ℝ) = (x : ℝ) * E * D := by
    unfold R rowPrecision E D
    push_cast <;> ring
  have hE : 0 ≤ E / (R : ℝ) := by unfold E; positivity
  rw [ratResidual_difference hx s]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _n ∈ Finset.Icc 1 x, E / (R : ℝ) * D := by
      apply Finset.sum_le_sum
      intro n hn
      rw [abs_mul]
      exact mul_le_mul (ratWeight_error hR hx hn hs) (row_coeff_bound s x n)
        (abs_nonneg _) hE
    _ = (x : ℝ) * (E / (R : ℝ) * D) := by
      rw [Finset.sum_const, nsmul_eq_mul, show (Finset.Icc 1 x).card = x by
        simp [Nat.card_Icc]]
    _ = (x : ℝ) * E * D / (R : ℝ) := by ring
    _ = 1 := by rw [← hscale, div_self hR'.ne']

end MasterPackage.HardyLittlewood.Composite194
