import LanglandsAssembly.GrandRHEulerTaylorExchange
import LanglandsAssembly.GrandRHNativeAnalyticClosure

set_option autoImplicit false
noncomputable section

open scoped BigOperators

namespace LanglandsAssembly
namespace GrandRHLaguerreGenerating

open GrandRHArithmeticSkeleton GrandRHPrimeTail GrandRHLaguerreEnvelope
  GrandRHEulerTaylorExchange GrandRHPoleRegularization
  GrandRHNativeAnalyticClosure

/-!
# Scalar Laguerre generating formula by triangular double summation

Use the actual finite polynomial, absolute summability from the
verified binomial bound, shifted binomial geometric series, and
Mathlib's complex exponential series. No new custom axiom.
-/

/-- The finite row is encoded by a zero-extended binomial coefficient. -/
def laguerreGrid (x : ℝ) (w : ℂ) (k j : ℕ) : ℂ :=
  ((-1 : ℂ) ^ j * (Nat.choose (k + 1) (j + 1) : ℂ) *
    (x : ℂ) ^ j / (Nat.factorial j : ℂ)) * w ^ k

theorem laguerreGrid_zero_of_lt (x : ℝ) (w : ℂ) (k j : ℕ)
    (hj : k < j) : laguerreGrid x w k j = 0 := by
  have hc : Nat.choose (k + 1) (j + 1) = 0 :=
    Nat.choose_eq_zero_of_lt (by omega)
  simp [laguerreGrid, hc]

theorem laguerreGrid_norm_le (x : ℝ) (hx : 0 ≤ x) (w : ℂ) (k j : ℕ) :
    ‖laguerreGrid x w k j‖ ≤
      ((5 / 4 : ℝ) * (5 * ‖w‖) ^ k) *
        ((x / 4) ^ j / (Nat.factorial j : ℝ)) := by
  by_cases hj : j ≤ k
  · have hn :
        ‖laguerreGrid x w k j‖ =
          ((Nat.choose (k + 1) (j + 1) : ℝ) * x ^ j /
            (Nat.factorial j : ℝ)) * ‖w‖ ^ k := by
      unfold laguerreGrid
      simp only [norm_mul, norm_div, norm_pow, norm_neg, norm_one,
        one_pow, one_mul, Complex.norm_natCast, Complex.norm_real,
        Real.norm_eq_abs, abs_of_nonneg hx]
    rw [hn]
    calc
      _ ≤ (((5 : ℝ) ^ (k + 1) / 4 ^ (j + 1)) * x ^ j /
          (Nat.factorial j : ℝ)) * ‖w‖ ^ k :=
        mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_right (choose_le_five_pow_div k j hj)
              (pow_nonneg hx j)) (Nat.cast_nonneg _))
          (pow_nonneg (norm_nonneg _) k)
      _ = _ := by
        rw [pow_succ (5 : ℝ) k, pow_succ (4 : ℝ) j, mul_pow, div_pow]
        have h4 : (4 : ℝ) ^ j ≠ 0 := by positivity
        have hf : (Nat.factorial j : ℝ) ≠ 0 := by positivity
        field_simp [h4, hf] <;> ring
  · rw [laguerreGrid_zero_of_lt x w k j (lt_of_not_ge hj), norm_zero]
    positivity

theorem laguerreGrid_summable (x : ℝ) (hx : 0 ≤ x) (w : ℂ)
    (hw : ‖w‖ < 1 / 5) : Summable (Function.uncurry (laguerreGrid x w)) := by
  let u : ℕ → ℝ := fun k => (5 / 4 : ℝ) * (5 * ‖w‖) ^ k
  let v : ℕ → ℝ := fun j => (x / 4) ^ j / (Nat.factorial j : ℝ)
  have hu : Summable u :=
    (summable_geometric_of_lt_one (by positivity : 0 ≤ 5 * ‖w‖)
      (by linarith : 5 * ‖w‖ < 1)).mul_left _
  have hv : Summable v := NormedSpace.expSeries_div_summable (x / 4)
  have hu0 : ∀ k, 0 ≤ u k := fun k => by dsimp [u]; positivity
  have hv0 : ∀ j, 0 ≤ v j := fun j => by dsimp [v]; positivity
  have hmajor : Summable (fun p : ℕ × ℕ => u p.1 * v p.2) := by
    apply (summable_prod_of_nonneg
      (f := fun p : ℕ × ℕ => u p.1 * v p.2)
      (fun p => mul_nonneg (hu0 p.1) (hv0 p.2))).2
    refine ⟨fun k => hv.mul_left (u k), ?_⟩
    have he : (fun k => ∑' j : ℕ, u k * v j) =
        fun k => u k * ∑' j : ℕ, v j := by
      funext k
      exact hv.tsum_mul_left (u k)
    rw [he]
    exact hu.mul_right _
  exact hmajor.of_norm_bounded
    (fun p => laguerreGrid_norm_le x hx w p.1 p.2)

/-- The row sums are exactly the registered finite polynomial. -/
theorem laguerreGrid_row (x : ℝ) (w : ℂ) (k : ℕ) :
    (∑' j : ℕ, laguerreGrid x w k j) = (laguerreOne k x : ℂ) * w ^ k := by
  have hfin : (∑' j : ℕ, laguerreGrid x w k j) =
      ∑ j ∈ Finset.range (k + 1), laguerreGrid x w k j :=
    tsum_eq_sum (fun j hj => laguerreGrid_zero_of_lt x w k j (by
      have h : ¬ j < k + 1 := fun hh => hj (Finset.mem_range.mpr hh)
      omega))
  rw [hfin]
  unfold laguerreOne
  push_cast
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j hj
  rfl

/-- Each column is a shifted binomial-geometric series. -/
theorem laguerreGrid_column_hasSum (x : ℝ) (w : ℂ) (j : ℕ)
    (hw : ‖w‖ < 1) :
    HasSum (fun k : ℕ => laguerreGrid x w k j)
      (((-(x : ℂ) * w / (1 - w)) ^ j / (Nat.factorial j : ℂ)) /
        (1 - w) ^ 2) := by
  let a : ℂ := ((-1 : ℂ) ^ j * (x : ℂ) ^ j / (Nat.factorial j : ℂ)) * w ^ j
  have hn : 1 - w ≠ 0 := by
    intro he
    have hw' : w = 1 := (sub_eq_zero.mp he).symm
    rw [hw', norm_one] at hw
    exact (lt_irrefl (1 : ℝ)) hw
  have hbase := (hasSum_choose_mul_geometric_of_norm_lt_one (j + 1) hw).mul_left a
  have he : (fun k : ℕ => laguerreGrid x w (k + j) j) =
      fun k => a * ((Nat.choose (k + (j + 1)) (j + 1) : ℂ) * w ^ k) := by
    funext k
    unfold laguerreGrid
    dsimp [a]
    rw [Nat.add_assoc k j 1, pow_add w k j]
    ring
  have hval : a * (1 / (1 - w) ^ (j + 1 + 1)) =
      (((-(x : ℂ) * w / (1 - w)) ^ j / (Nat.factorial j : ℂ)) /
        (1 - w) ^ 2) := by
    dsimp [a]
    rw [show -(x : ℂ) = (-1 : ℂ) * (x : ℂ) by ring]
    simp only [div_pow, mul_pow]
    rw [show j + 1 + 1 = j + 2 by omega, pow_add (1 - w) j 2]
    have hnj : (1 - w) ^ j ≠ 0 := pow_ne_zero _ hn
    have hn2 : (1 - w) ^ (2 : ℕ) ≠ 0 := pow_ne_zero _ hn
    have hf : (Nat.factorial j : ℂ) ≠ 0 := by
      exact_mod_cast (Nat.factorial_ne_zero j)
    field_simp [hn, hnj, hn2, hf] <;> ring
  have hshift : HasSum (fun k : ℕ => laguerreGrid x w (k + j) j)
      (((-(x : ℂ) * w / (1 - w)) ^ j / (Nat.factorial j : ℂ)) /
        (1 - w) ^ 2) := by
    rw [he, ← hval]
    exact hbase
  have hhead : (∑ k ∈ Finset.range j, laguerreGrid x w k j) = 0 := by
    apply Finset.sum_eq_zero
    intro k hk
    exact laguerreGrid_zero_of_lt x w k j (Finset.mem_range.mp hk)
  have hh := (hasSum_nat_add_iff (f := fun k => laguerreGrid x w k j) j).mp hshift
  rw [hhead, add_zero] at hh
  exact hh

/-- The classical scalar generating formula, with the exact finite
Laguerre polynomial and the exact kernel registered by the Euler receiver. -/
theorem scalarLaguerreExpansion_native : ScalarLaguerreExpansion := by
  intro x hx w hw
  have hw1 : ‖w‖ < 1 := hw.trans (by norm_num)
  have hs : Summable (Function.uncurry (laguerreGrid x w)) :=
    laguerreGrid_summable x hx w hw
  have hrows : Summable (fun k : ℕ => ∑' j : ℕ, laguerreGrid x w k j) :=
    hs.prod
  have hcols :
      (∑' j : ℕ, ∑' k : ℕ, laguerreGrid x w k j) = laguerreKernel x w := by
    let z : ℂ := -(x : ℂ) * w / (1 - w)
    have hexp : HasSum (fun j : ℕ => z ^ j / (Nat.factorial j : ℂ))
        (Complex.exp z) := by
      rw [Complex.exp_eq_exp_ℂ]
      exact NormedSpace.expSeries_div_hasSum_exp z
    calc
      _ = ∑' j : ℕ, (z ^ j / (Nat.factorial j : ℂ)) / (1 - w) ^ 2 :=
        tsum_congr fun j => (laguerreGrid_column_hasSum x w j hw1).tsum_eq
      _ = _ := (hexp.div_const ((1 - w) ^ (2 : ℕ))).tsum_eq
  have htotal :
      (∑' k : ℕ, ∑' j : ℕ, laguerreGrid x w k j) = laguerreKernel x w :=
    hs.tsum_comm.symm.trans hcols
  have hrowEq : (fun k : ℕ => ∑' j : ℕ, laguerreGrid x w k j) =
      fun k => (laguerreOne k x : ℂ) * w ^ k :=
    funext (laguerreGrid_row x w)
  have hsum := hrows.hasSum
  rw [htotal, hrowEq] at hsum
  exact hsum

/-- Exact coefficient identity now needs only ordinary Euler data,
the absolute prime moment, pole-factor analyticity and continuation. -/
theorem primeLaguerreIdentity_of_eulerGerm_native (A : AutomorphicData)
    (P : AbsolutePrimeMomentSummability A)
    (C : CayleyHolomorphicContinuation A)
    (poleAnalytic : ∀ D : A.Datum, AnalyticAt ℂ (poleLogDerivative A D) 0)
    (E : EulerCayleyGerm A) : PrimeLaguerreIdentity A :=
  primeLaguerreIdentity_of_eulerGerm A P C poleAnalytic scalarLaguerreExpansion_native E

/-- Construct the previously compiled analytic input package from the
ordinary Euler germ rather than an externally postulated coefficient identity. -/
def continuationInputs_of_eulerGerm (A : AutomorphicData)
    (P : AbsolutePrimeMomentSummability A)
    (C : CayleyHolomorphicContinuation A)
    (poleAnalytic : ∀ D : A.Datum, AnalyticAt ℂ (poleLogDerivative A D) 0)
    (E : EulerCayleyGerm A) : PrimeCayleyContinuationInputs A where
  primeIdentity := primeLaguerreIdentity_of_eulerGerm_native A P C poleAnalytic E
  absoluteMoment := P
  continuation := C

end GrandRHLaguerreGenerating
end LanglandsAssembly
