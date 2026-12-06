import OddZetaConditional.Zeta3Native.SharpWeights
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Elementary estimates for the literal moving sharp weights

Once `16 ≤ log X`, the source exponent `1/2 + 1/sqrt(log X)` lies in
`[1/2,3/4]`. Its finite weight mass is at least `X^(1/4)`, hence at least
`(log X)^2 / 32` by the quadratic Taylor term of the exponential.

An Archimedean natural cutoff then makes this mass exceed any prescribed
nonnegative logarithmic error and constant. The proof uses no prime-counting
estimate, logarithmic little-o theorem, or power-asymptotic endpoint.
-/

set_option autoImplicit false
noncomputable section

open scoped BigOperators
open Zeta3Native.SharpWeights

namespace Zeta3Native.MovingWeight

/-- The literal exponent stays a fixed distance below one at the stated
explicit logarithmic threshold. -/
theorem movingExponent_bounds {X : ℕ}
    (hlog : 16 ≤ Real.log (X : ℝ)) :
    1 / 2 ≤ movingExponent X ∧ movingExponent X ≤ 3 / 4 := by
  have hroot : 4 ≤ Real.sqrt (Real.log (X : ℝ)) :=
    Real.le_sqrt_of_sq_le (by nlinarith only [hlog])
  have hrootpos : 0 < Real.sqrt (Real.log (X : ℝ)) := by
    linarith
  have hinv : 0 ≤ (Real.sqrt (Real.log (X : ℝ)))⁻¹ :=
    inv_nonneg.mpr hrootpos.le
  have hproduct := mul_le_mul_of_nonneg_right hroot hinv
  rw [mul_inv_cancel₀ hrootpos.ne'] at hproduct
  dsimp only [movingExponent, LanglandsAssembly.AHVRPNTSharpCutoff.width]
  constructor <;> linarith

/-- Every literal real weight is nonnegative, including at the unused zero
index. -/
theorem weight_nonneg (σ : ℝ) (n : ℕ) : 0 ≤ weight σ n :=
  Real.rpow_nonneg (Nat.cast_nonneg n) _

@[simp]
theorem weight_one (σ : ℝ) : weight σ 1 = 1 := by
  simp only [weight, Nat.cast_one, Real.one_rpow]

/-- For a nonnegative exponent parameter, the weights decrease on positive
natural indices. -/
theorem weight_antitone {σ : ℝ} (hσ : 0 ≤ σ) {m n : ℕ}
    (hm : 1 ≤ m) (hmn : m ≤ n) : weight σ n ≤ weight σ m := by
  have hmreal : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  unfold weight
  exact Real.rpow_le_rpow_of_nonpos (by linarith)
    (Nat.cast_le.mpr hmn) (neg_nonpos.mpr hσ)

theorem weight_le_one {σ : ℝ} (hσ : 0 ≤ σ) {n : ℕ}
    (hn : 1 ≤ n) : weight σ n ≤ 1 := by
  calc
    weight σ n ≤ weight σ 1 := weight_antitone hσ (by decide) hn
    _ = 1 := weight_one σ

theorem weightMass_nonneg (σ : ℝ) (X : ℕ) : 0 ≤ weightMass σ X := by
  unfold weightMass
  exact Finset.sum_nonneg (fun n _ ↦ weight_nonneg σ n)

/-- The `X` positive-index weights each dominate `X^(-3/4)`. -/
theorem rpow_quarter_le_weightMass {σ : ℝ} {X : ℕ}
    (hX : 1 ≤ X) (hσ : 0 ≤ σ) (hσupper : σ ≤ 3 / 4) :
    (X : ℝ) ^ (1 / 4 : ℝ) ≤ weightMass σ X := by
  have hXreal : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
  have hXpos : 0 < (X : ℝ) := by linarith
  calc
    (X : ℝ) ^ (1 / 4 : ℝ) =
        (X : ℝ) ^ (1 : ℝ) * (X : ℝ) ^ (-(3 / 4 : ℝ)) := by
      rw [← Real.rpow_add hXpos]
      norm_num
    _ = ∑ n ∈ Finset.Icc 1 X, (X : ℝ) ^ (-(3 / 4 : ℝ)) := by
      simp only [Real.rpow_one, Finset.sum_const, nsmul_eq_mul,
        Nat.card_Icc, Nat.add_sub_cancel]
    _ ≤ weightMass σ X := by
      unfold weightMass
      apply Finset.sum_le_sum
      intro n hn
      have hn' := Finset.mem_Icc.mp hn
      calc
        (X : ℝ) ^ (-(3 / 4 : ℝ)) ≤ (X : ℝ) ^ (-σ) :=
          Real.rpow_le_rpow_of_exponent_le hXreal (neg_le_neg hσupper)
        _ = weight σ X := rfl
        _ ≤ weight σ n := weight_antitone hσ hn'.1 hn'.2

/-- A single quadratic Taylor term gives the required logarithmic lower
bound, with the exact constant `32 = 4^2 * 2!`. -/
theorem log_sq_div_thirtytwo_le_rpow_quarter {x : ℝ}
    (hx : 0 < x) (hlog : 0 ≤ Real.log x) :
    (Real.log x) ^ 2 / 32 ≤ x ^ (1 / 4 : ℝ) := by
  calc
    (Real.log x) ^ 2 / 32 =
        (Real.log x / 4) ^ 2 / (Nat.factorial 2 : ℝ) := by
      norm_num [Nat.factorial] <;> ring
    _ ≤ Real.exp (Real.log x / 4) :=
      Real.pow_div_factorial_le_exp (x := Real.log x / 4)
        (div_nonneg hlog (by norm_num)) 2
    _ = x ^ (1 / 4 : ℝ) := by
      rw [Real.rpow_def_of_pos hx]
      congr 1 <;> ring

/-- The literal moving mass dominates the quadratic logarithmic bound. -/
theorem log_sq_div_thirtytwo_le_movingWeightMass {X : ℕ}
    (hX : 2 ≤ X) (hlog : 16 ≤ Real.log (X : ℝ)) :
    (Real.log (X : ℝ)) ^ 2 / 32 ≤ weightMass (movingExponent X) X := by
  have hXone : 1 ≤ X := (by decide : 1 ≤ 2).trans hX
  have hXreal : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hXone
  have hσ := movingExponent_bounds hlog
  exact (log_sq_div_thirtytwo_le_rpow_quarter (x := (X : ℝ))
    (by linarith) (by linarith)).trans
    (rpow_quarter_le_weightMass hXone (by linarith [hσ.1]) hσ.2)

/-- A finite cutoff with a strict weighted-mass gap. The construction takes
a natural number above `exp (16 + 32 * (K + J) / γ)` and above `N` and `2`. -/
theorem exists_cutoff_gap (N : ℕ) {γ K J : ℝ}
    (hγ : 0 < γ) (hK : 0 ≤ K) (hJ : 0 ≤ J) :
    ∃ X : ℕ, max N 2 ≤ X ∧ 16 ≤ Real.log (X : ℝ) ∧
      K * Real.log (X : ℝ) + J < γ * weightMass (movingExponent X) X := by
  let T : ℝ := 16 + 32 * (K + J) / γ
  obtain ⟨M, hM⟩ := exists_nat_gt (Real.exp T)
  let X : ℕ := max M (max N 2)
  have hMX : M ≤ X := le_max_left _ _
  have hX : max N 2 ≤ X := le_max_right _ _
  have hXtwo : 2 ≤ X := (le_max_right N 2).trans hX
  have hexp : Real.exp T < (X : ℝ) :=
    hM.trans_le (Nat.cast_le.mpr hMX)
  have hXpos : 0 < (X : ℝ) := (Real.exp_pos T).trans hexp
  have hthreshold : T ≤ Real.log (X : ℝ) :=
    (Real.le_log_iff_exp_le hXpos).2 hexp.le
  have hquotnonneg : 0 ≤ 32 * (K + J) / γ :=
    div_nonneg (mul_nonneg (by norm_num) (add_nonneg hK hJ)) hγ.le
  have hlog : 16 ≤ Real.log (X : ℝ) := by
    dsimp only [T] at hthreshold
    linarith
  have hlogone : 1 ≤ Real.log (X : ℝ) := by linarith
  have hlogpos : 0 < Real.log (X : ℝ) := by linarith
  have hdivlt : 32 * (K + J) / γ < Real.log (X : ℝ) := by
    dsimp only [T] at hthreshold
    linarith
  have hlinear : 32 * (K + J) < γ * Real.log (X : ℝ) := by
    have h := (div_lt_iff₀ hγ).1 hdivlt
    simpa only [mul_comm] using h
  have hquadratic :
      (K + J) * Real.log (X : ℝ) < γ * ((Real.log (X : ℝ)) ^ 2 / 32) := by
    have h := mul_lt_mul_of_pos_right hlinear hlogpos
    nlinarith only [h]
  have herror : K * Real.log (X : ℝ) + J ≤ (K + J) * Real.log (X : ℝ) := by
    have h := mul_le_mul_of_nonneg_left hlogone hJ
    nlinarith only [h]
  refine ⟨X, hX, hlog, ?_⟩
  exact herror.trans_lt (hquadratic.trans_le
    (mul_le_mul_of_nonneg_left (log_sq_div_thirtytwo_le_movingWeightMass hXtwo hlog) hγ.le))

end Zeta3Native.MovingWeight
