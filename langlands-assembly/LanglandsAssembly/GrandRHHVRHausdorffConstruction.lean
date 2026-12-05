import LanglandsAssembly.GrandRHHVRActualMomentReadout
import Mathlib.RingTheory.Polynomial.Bernstein
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Map

set_option autoImplicit false
noncomputable section

open Set Filter MeasureTheory
open scoped BigOperators Topology CompactlySupported

namespace LanglandsAssembly.GrandRHHVRHausdorffConstruction

open GrandRHArithmeticSkeleton GrandRHAxiomTransport
open GrandRHHVRGermContinuation GrandRHHVRActualMomentReadout

/-!
# Intrinsic Bernstein / Hausdorff construction for actual paired completions

Generic source reuse (no actual-RH or H00 conclusion imported):
  Hilber-Vector-Resolvent-Theory@29249c8ff158e97b20475320323206a29626e3b5
  RH_HilbertLimit/Bernstein.lean
  RH_HilbertLimit/TwoRoutes/PositiveMomentBridge.lean (generic prefix)
  RH_HilbertLimit/TwoRoutes/BernsteinMomentLimit.lean
  RH_HilbertLimit/TwoRoutes/HausdorffMeasure.lean (generic prefix)

Source locations are the retained LeanCutout tree. The generic bodies are
retained under this new namespace, with their imports restricted to the
ordinary mathematical dependencies. The H00-specific suffix and actual
positive-prefix import are excluded. This is source preparation, not a
claim that the imported theorem has been natively checked in this package.

The new receiver constructs a probability measure from the actual real
normalized moments instead of requiring a datumwise identification with
the registered principal HVR endpoint. The remaining substantive input
is a cofinal variation-one condition on the actual finite Bernstein rows.
-/


/-! ## Retained generic Bernstein.lean -/

/-- The literal binomial-difference weight.  Its definition needs no sign premise. -/
def bernsteinWeight (u : ℕ → ℝ) (N j : ℕ) : ℝ :=
  (Nat.choose N j : ℝ) *
    ∑ r ∈ Finset.range (N - j + 1),
      (-1 : ℝ) ^ r * (Nat.choose (N - j) r : ℝ) * u (j + r)

/-- The total variation of one finite row. -/
def rowVariation (u : ℕ → ℝ) (N : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (N + 1), |bernsteinWeight u N j|

/-- The polynomial functional prescribed by the real moments. -/
def momentFunctional (u : ℕ → ℝ) : Polynomial ℝ →ₗ[ℝ] ℝ :=
  Polynomial.lsum fun n => u n • (LinearMap.id : ℝ →ₗ[ℝ] ℝ)

@[simp] theorem momentFunctional_monomial (u : ℕ → ℝ) (n : ℕ) (c : ℝ) :
    momentFunctional u (Polynomial.monomial n c) = c * u n := by
  change (Polynomial.monomial n c).sum (fun k a => u k * a) = c * u n
  simp [mul_comm]

@[simp] theorem momentFunctional_one (u : ℕ → ℝ) :
    momentFunctional u (1 : Polynomial ℝ) = u 0 := by
  simpa using momentFunctional_monomial u 0 1

theorem momentFunctional_C_mul (u : ℕ → ℝ) (c : ℝ) (p : Polynomial ℝ) :
    momentFunctional u (Polynomial.C c * p) = c * momentFunctional u p := by
  simpa only [Polynomial.smul_eq_C_mul, smul_eq_mul] using
    (momentFunctional u).map_smul c p

/-- Expanding the polynomial Bernstein basis gives the exact finite formula. -/
theorem bernsteinPolynomial_expansion (N j : ℕ) :
    bernsteinPolynomial ℝ N j =
      ∑ r ∈ Finset.range (N - j + 1),
        Polynomial.monomial (j + r)
          ((Nat.choose N j : ℝ) * (-1 : ℝ) ^ r *
            (Nat.choose (N - j) r : ℝ)) := by
  have hbin : (1 - Polynomial.X : Polynomial ℝ) ^ (N - j) =
      ∑ r ∈ Finset.range (N - j + 1),
        Polynomial.monomial r
          ((-1 : ℝ) ^ r * (Nat.choose (N - j) r : ℝ)) := by
    have hb : (1 - Polynomial.X : Polynomial ℝ) =
        Polynomial.C (-1 : ℝ) * Polynomial.X + 1 := by
      simp only [map_neg, map_one]
      ring
    rw [hb, add_pow]
    apply Finset.sum_congr rfl
    intro r hr
    simp only [one_pow, mul_one, mul_pow,
      ← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, map_natCast]
    ring
  unfold bernsteinPolynomial
  rw [hbin, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro r hr
  simp only [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow,
    map_natCast, pow_add]
  ring

/-- The polynomial model is proved equal to the exported binomial formula. -/
theorem momentFunctional_bernsteinPolynomial (u : ℕ → ℝ) (N j : ℕ) :
    momentFunctional u (bernsteinPolynomial ℝ N j) = bernsteinWeight u N j := by
  rw [bernsteinPolynomial_expansion]
  simp only [map_sum, momentFunctional_monomial, bernsteinWeight, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro r hr
  ring

/-- Power-sum calibration transfers to each polynomial.
There is no constant-term series: the additional factor `q i` makes every
monomial one of the supplied positive-order power sums. -/
theorem polynomial_moment_hasSum {ι : Type*} (u : ℕ → ℝ) (q : ι → ℂ)
    (hpower : ∀ n : ℕ, HasSum (fun i => q i ^ (n + 1)) (u n : ℂ))
    (p : Polynomial ℝ) :
    HasSum (fun i => q i * Polynomial.eval₂ (algebraMap ℝ ℂ) (q i) p)
      (momentFunctional u p : ℂ) := by
  induction p using Polynomial.induction_on' with
  | add p s hp hs =>
      simpa only [Polynomial.eval₂_add, mul_add, map_add,
        Complex.ofReal_add] using hp.add hs
  | monomial n c =>
      have hm := (hpower n).mul_left (c : ℂ)
      have hfun : (fun i => (c : ℂ) * q i ^ (n + 1)) =
          (fun i => q i * Polynomial.eval₂ (algebraMap ℝ ℂ) (q i)
            (Polynomial.monomial n c)) := by
        funext i
        simp only [Polynomial.eval₂_monomial]
        change (c : ℂ) * q i ^ (n + 1) = q i * ((c : ℂ) * q i ^ n)
        rw [pow_succ]
        ring
      rw [hfun] at hm
      simpa only [momentFunctional_monomial, Complex.ofReal_mul] using hm

/-- Exact spectral calibration for the literal finite Bernstein weights.
This follows from finite polynomial linearity and the supplied power sums;
it does not assert that such spectral data exist for actual xi. -/
theorem bernsteinWeight_hasSum {ι : Type*} (u : ℕ → ℝ) (q : ι → ℂ)
    (hpower : ∀ n : ℕ, HasSum (fun i => q i ^ (n + 1)) (u n : ℂ))
    (N j : ℕ) :
    HasSum (fun i => (Nat.choose N j : ℂ) * q i ^ (j + 1) *
      (1 - q i) ^ (N - j)) (bernsteinWeight u N j : ℂ) := by
  have hp := polynomial_moment_hasSum u q hpower (bernsteinPolynomial ℝ N j)
  have hfun :
      (fun i => q i * Polynomial.eval₂ (algebraMap ℝ ℂ) (q i)
        (bernsteinPolynomial ℝ N j)) =
      (fun i => (Nat.choose N j : ℂ) * q i ^ (j + 1) *
        (1 - q i) ^ (N - j)) := by
    funext i
    simp only [bernsteinPolynomial, Polynomial.eval₂_mul, Polynomial.eval₂_pow,
      Polynomial.eval₂_natCast, Polynomial.eval₂_X, Polynomial.eval₂_sub,
      Polynomial.eval₂_one, pow_succ]
    ring
  rw [hfun, momentFunctional_bernsteinPolynomial] at hp
  exact hp

@[simp] theorem bernsteinWeight_zero_zero (u : ℕ → ℝ) :
    bernsteinWeight u 0 0 = u 0 := by
  simp [bernsteinWeight]

@[simp] theorem rowVariation_zero (u : ℕ → ℝ) :
    rowVariation u 0 = |u 0| := by
  simp [rowVariation]

/-- Partition of unity gives the exact row mass, without a positivity hypothesis. -/
theorem sum_bernsteinWeight_eq (u : ℕ → ℝ) (N : ℕ) :
    (∑ j ∈ Finset.range (N + 1), bernsteinWeight u N j) = u 0 := by
  simpa only [map_sum, momentFunctional_bernsteinPolynomial,
    momentFunctional_one] using
    congrArg (momentFunctional u) (bernsteinPolynomial.sum ℝ N)

theorem sum_bernsteinWeight_eq_one (u : ℕ → ℝ) (hzero : u 0 = 1) (N : ℕ) :
    (∑ j ∈ Finset.range (N + 1), bernsteinWeight u N j) = 1 := by
  rw [sum_bernsteinWeight_eq, hzero]

theorem rowVariation_nonneg (u : ℕ → ℝ) (N : ℕ) :
    0 ≤ rowVariation u N := by
  exact Finset.sum_nonneg fun j hj => abs_nonneg _

theorem one_le_rowVariation (u : ℕ → ℝ) (hzero : u 0 = 1) (N : ℕ) :
    1 ≤ rowVariation u N := by
  calc
    1 = ∑ j ∈ Finset.range (N + 1), bernsteinWeight u N j :=
      (sum_bernsteinWeight_eq_one u hzero N).symm
    _ ≤ ∑ j ∈ Finset.range (N + 1), |bernsteinWeight u N j| :=
      Finset.sum_le_sum fun j hj => le_abs_self _
    _ = rowVariation u N := rfl

/-- For a row of mass one, variation one is exactly termwise nonnegativity. -/
theorem rowVariation_eq_one_iff (u : ℕ → ℝ) (hzero : u 0 = 1) (N : ℕ) :
    rowVariation u N = 1 ↔
      ∀ j ∈ Finset.range (N + 1), 0 ≤ bernsteinWeight u N j := by
  constructor
  · intro hvariation
    have hsum :
        (∑ j ∈ Finset.range (N + 1),
          (|bernsteinWeight u N j| - bernsteinWeight u N j)) = 0 := by
      rw [Finset.sum_sub_distrib, sum_bernsteinWeight_eq_one u hzero N]
      change rowVariation u N - 1 = 0
      rw [hvariation]
      ring
    have hterms :=
      (Finset.sum_eq_zero_iff_of_nonneg
        (fun j (_hj : j ∈ Finset.range (N + 1)) =>
          sub_nonneg.mpr (le_abs_self (bernsteinWeight u N j)))).mp hsum
    intro j hj
    exact abs_eq_self.mp (sub_eq_zero.mp (hterms j hj))
  · intro hnonneg
    calc
      rowVariation u N =
          ∑ j ∈ Finset.range (N + 1), bernsteinWeight u N j := by
        apply Finset.sum_congr rfl
        intro j hj
        exact abs_of_nonneg (hnonneg j hj)
      _ = 1 := sum_bernsteinWeight_eq_one u hzero N

private theorem bernsteinPolynomial_coarsening_mul (N j : ℕ) (hj : j ≤ N) :
    Polynomial.C ((N + 1 : ℕ) : ℝ) * bernsteinPolynomial ℝ N j =
      Polynomial.C ((N + 1 - j : ℕ) : ℝ) *
          bernsteinPolynomial ℝ (N + 1) j +
        Polynomial.C ((j + 1 : ℕ) : ℝ) *
          bernsteinPolynomial ℝ (N + 1) (j + 1) := by
  have hleftNat :
      (N + 1 - j) * Nat.choose (N + 1) j = (N + 1) * Nat.choose N j := by
    simpa only [Nat.mul_comm] using (Nat.choose_mul_succ_eq N j).symm
  have hrightNat :
      (j + 1) * Nat.choose (N + 1) (j + 1) = (N + 1) * Nat.choose N j := by
    simpa only [Nat.mul_comm] using (Nat.add_one_mul_choose_eq N j).symm
  have hleft :
      (((N + 1 - j : ℕ) : Polynomial ℝ) *
        (Nat.choose (N + 1) j : Polynomial ℝ)) =
      ((N + 1 : ℕ) : Polynomial ℝ) * (Nat.choose N j : Polynomial ℝ) := by
    simpa only [Nat.cast_mul] using
      congrArg (fun n : ℕ => (n : Polynomial ℝ)) hleftNat
  have hright :
      (((j + 1 : ℕ) : Polynomial ℝ) *
        (Nat.choose (N + 1) (j + 1) : Polynomial ℝ)) =
      ((N + 1 : ℕ) : Polynomial ℝ) * (Nat.choose N j : Polynomial ℝ) := by
    simpa only [Nat.cast_mul] using
      congrArg (fun n : ℕ => (n : Polynomial ℝ)) hrightNat
  have hsub : N + 1 - j = N - j + 1 := by omega
  have hsub' : N + 1 - (j + 1) = N - j := by omega
  rw [hsub] at hleft
  simp only [bernsteinPolynomial, map_natCast, hsub, hsub', pow_succ]
  linear_combination
    -(Polynomial.X ^ j * (1 - Polynomial.X) ^ (N - j) *
      (1 - Polynomial.X)) * hleft -
    (Polynomial.X ^ j * Polynomial.X * (1 - Polynomial.X) ^ (N - j)) * hright

/-- Exact degree coarsening. The coefficients are nonnegative for `j ≤ N`. -/
theorem bernsteinWeight_coarsening (u : ℕ → ℝ) (N j : ℕ) (hj : j ≤ N) :
    bernsteinWeight u N j =
      (((N : ℝ) + 1 - j) / ((N : ℝ) + 1)) * bernsteinWeight u (N + 1) j +
      (((j : ℝ) + 1) / ((N : ℝ) + 1)) *
        bernsteinWeight u (N + 1) (j + 1) := by
  have h := congrArg (momentFunctional u)
    (bernsteinPolynomial_coarsening_mul N j hj)
  simp only [map_add, momentFunctional_C_mul,
    momentFunctional_bernsteinPolynomial] at h
  have hj' : j ≤ N + 1 := by omega
  simp only [Nat.cast_sub hj', Nat.cast_add, Nat.cast_one] at h
  have hden : (N : ℝ) + 1 ≠ 0 := by positivity
  calc
    bernsteinWeight u N j =
        ((((N : ℝ) + 1 - j) * bernsteinWeight u (N + 1) j +
          ((j : ℝ) + 1) * bernsteinWeight u (N + 1) (j + 1)) /
          ((N : ℝ) + 1)) := by
      apply (eq_div_iff hden).2
      simpa only [mul_comm] using h
    _ = _ := by ring

private theorem sum_coarsening_coefficients (f : ℕ → ℝ) (N : ℕ) :
    (∑ j ∈ Finset.range (N + 1),
      ((((N : ℝ) + 1 - j) / ((N : ℝ) + 1)) * f j +
        (((j : ℝ) + 1) / ((N : ℝ) + 1)) * f (j + 1))) =
      ∑ j ∈ Finset.range (N + 2), f j := by
  let A : ℕ → ℝ := fun j => (((N : ℝ) + 1 - j) / ((N : ℝ) + 1)) * f j
  let B : ℕ → ℝ := fun j => ((j : ℝ) / ((N : ℝ) + 1)) * f j
  have hA : (∑ j ∈ Finset.range (N + 1), A j) =
      ∑ j ∈ Finset.range (N + 2), A j := by
    rw [show N + 2 = (N + 1) + 1 by omega, Finset.sum_range_succ A (N + 1)]
    simp [A]
  have hB : (∑ j ∈ Finset.range (N + 1), B (j + 1)) =
      ∑ j ∈ Finset.range (N + 2), B j := by
    rw [show N + 2 = (N + 1) + 1 by omega, Finset.sum_range_succ' B (N + 1)]
    simp [B]
  have hden : (N : ℝ) + 1 ≠ 0 := by positivity
  calc
    _ = (∑ j ∈ Finset.range (N + 1), A j) +
        ∑ j ∈ Finset.range (N + 1), B (j + 1) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j hj
      simp only [A, B, Nat.cast_add, Nat.cast_one]
    _ = (∑ j ∈ Finset.range (N + 2), A j) +
        ∑ j ∈ Finset.range (N + 2), B j := by rw [hA, hB]
    _ = ∑ j ∈ Finset.range (N + 2), (A j + B j) := by
      rw [Finset.sum_add_distrib]
    _ = ∑ j ∈ Finset.range (N + 2), f j := by
      apply Finset.sum_congr rfl
      intro j hj
      dsimp [A, B]
      field_simp [hden] <;> ring

/-- Total variation cannot decrease when the degree increases. -/
theorem rowVariation_le_succ (u : ℕ → ℝ) (N : ℕ) :
    rowVariation u N ≤ rowVariation u (N + 1) := by
  unfold rowVariation
  calc
    _ ≤ ∑ j ∈ Finset.range (N + 1),
        ((((N : ℝ) + 1 - j) / ((N : ℝ) + 1)) *
            |bernsteinWeight u (N + 1) j| +
          (((j : ℝ) + 1) / ((N : ℝ) + 1)) *
            |bernsteinWeight u (N + 1) (j + 1)|) := by
      apply Finset.sum_le_sum
      intro j hj
      have hjN : j ≤ N := by
        have := Finset.mem_range.mp hj
        omega
      have hjR : (j : ℝ) ≤ N := Nat.cast_le.mpr hjN
      have ha : 0 ≤ ((N : ℝ) + 1 - j) / ((N : ℝ) + 1) :=
        div_nonneg (by linarith) (by positivity)
      have hb : 0 ≤ ((j : ℝ) + 1) / ((N : ℝ) + 1) := by positivity
      rw [bernsteinWeight_coarsening u N j hjN]
      calc
        _ ≤ |(((N : ℝ) + 1 - j) / ((N : ℝ) + 1)) *
              bernsteinWeight u (N + 1) j| +
            |(((j : ℝ) + 1) / ((N : ℝ) + 1)) *
              bernsteinWeight u (N + 1) (j + 1)| := abs_add_le _ _
        _ = _ := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
    _ = _ := by
      simpa only [Nat.add_assoc] using
        sum_coarsening_coefficients (fun j => |bernsteinWeight u (N + 1) j|) N

theorem rowVariation_monotone (u : ℕ → ℝ) : Monotone (rowVariation u) := by
  exact monotone_nat_of_le_succ (rowVariation_le_succ u)

/-- The sequence-wide variation-one statement is the full finite-row sign hierarchy. -/
theorem all_rowVariation_eq_one_iff (u : ℕ → ℝ) (hzero : u 0 = 1) :
    (∀ N, rowVariation u N = 1) ↔
      ∀ N j, j ≤ N → 0 ≤ bernsteinWeight u N j := by
  constructor
  · intro h N j hj
    exact (rowVariation_eq_one_iff u hzero N).mp (h N) j
      (Finset.mem_range.mpr (by omega))
  · intro h N
    apply (rowVariation_eq_one_iff u hzero N).mpr
    intro j hj
    exact h N j (by have := Finset.mem_range.mp hj; omega)


/-! ## Retained generic TwoRoutes/PositiveMomentBridge.lean -/

/-- The exact all-row sign condition needed by Hausdorff's moment theorem. -/
def BernsteinPositive (u : ℕ → ℝ) : Prop :=
  ∀ N j : ℕ, j ≤ N → 0 ≤ bernsteinWeight u N j

/-- Evaluation at the finite Bernstein grid, with the literal row weights.
At degree zero the sole grid point is zero, using real division's value at zero. -/
def bernsteinAverage (u : ℕ → ℝ) (N : ℕ) (f : ℝ → ℝ) : ℝ :=
  ∑ j ∈ Finset.range (N + 1), bernsteinWeight u N j * f ((j : ℝ) / N)

theorem bernsteinGrid_mem_Icc (N j : ℕ) (hj : j ≤ N) :
    (j : ℝ) / N ∈ Set.Icc (0 : ℝ) 1 := by
  by_cases hN : N = 0
  · subst N
    have hj0 : j = 0 := Nat.eq_zero_of_le_zero hj
    subst j
    simp
  · have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN)
    refine ⟨div_nonneg (Nat.cast_nonneg j) (Nat.cast_nonneg N), ?_⟩
    apply (div_le_iff₀ hNpos).mpr
    simpa only [one_mul] using (Nat.cast_le.mpr hj : (j : ℝ) ≤ N)

theorem bernsteinAverage_const (u : ℕ → ℝ) (hzero : u 0 = 1)
    (N : ℕ) (c : ℝ) :
    bernsteinAverage u N (fun _ => c) = c := by
  unfold bernsteinAverage
  rw [← Finset.sum_mul, sum_bernsteinWeight_eq_one u hzero N, one_mul]

theorem bernsteinAverage_add (u : ℕ → ℝ) (N : ℕ) (f g : ℝ → ℝ) :
    bernsteinAverage u N (fun q => f q + g q) =
      bernsteinAverage u N f + bernsteinAverage u N g := by
  simp only [bernsteinAverage, mul_add, Finset.sum_add_distrib]

theorem bernsteinAverage_smul (u : ℕ → ℝ) (N : ℕ) (c : ℝ) (f : ℝ → ℝ) :
    bernsteinAverage u N (fun q => c * f q) = c * bernsteinAverage u N f := by
  unfold bernsteinAverage
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  ring

theorem bernsteinAverage_nonneg (u : ℕ → ℝ) (hpos : BernsteinPositive u)
    (N : ℕ) (f : ℝ → ℝ)
    (hf : ∀ q ∈ Set.Icc (0 : ℝ) 1, 0 ≤ f q) :
    0 ≤ bernsteinAverage u N f := by
  apply Finset.sum_nonneg
  intro j hj
  have hjN : j ≤ N := by
    have hj' := Finset.mem_range.mp hj
    omega
  exact mul_nonneg (hpos N j hjN)
    (hf _ (bernsteinGrid_mem_Icc N j hjN))

theorem bernsteinAverage_mono (u : ℕ → ℝ) (hpos : BernsteinPositive u)
    (N : ℕ) (f g : ℝ → ℝ)
    (hfg : ∀ q ∈ Set.Icc (0 : ℝ) 1, f q ≤ g q) :
    bernsteinAverage u N f ≤ bernsteinAverage u N g := by
  apply Finset.sum_le_sum
  intro j hj
  have hjN : j ≤ N := by
    have hj' := Finset.mem_range.mp hj
    omega
  exact mul_le_mul_of_nonneg_left
    (hfg _ (bernsteinGrid_mem_Icc N j hjN)) (hpos N j hjN)

theorem bernsteinAverage_bounds (u : ℕ → ℝ) (hzero : u 0 = 1)
    (hpos : BernsteinPositive u) (N : ℕ) (f : ℝ → ℝ) (L U : ℝ)
    (hf : ∀ q ∈ Set.Icc (0 : ℝ) 1, L ≤ f q ∧ f q ≤ U) :
    L ≤ bernsteinAverage u N f ∧ bernsteinAverage u N f ≤ U := by
  constructor
  · calc
      L = bernsteinAverage u N (fun _ => L) :=
        (bernsteinAverage_const u hzero N L).symm
      _ ≤ bernsteinAverage u N f :=
        bernsteinAverage_mono u hpos N _ _ (fun q hq => (hf q hq).1)
  · calc
      bernsteinAverage u N f ≤ bernsteinAverage u N (fun _ => U) :=
        bernsteinAverage_mono u hpos N _ _ (fun q hq => (hf q hq).2)
      _ = U := bernsteinAverage_const u hzero N U

theorem bernsteinAverage_abs_le (u : ℕ → ℝ) (hzero : u 0 = 1)
    (hpos : BernsteinPositive u) (N : ℕ) (f : ℝ → ℝ) (M : ℝ)
    (hf : ∀ q ∈ Set.Icc (0 : ℝ) 1, |f q| ≤ M) :
    |bernsteinAverage u N f| ≤ M := by
  apply abs_le.mpr
  exact bernsteinAverage_bounds u hzero hpos N f (-M) M
    (fun q hq => abs_le.mp (hf q hq))

/-- Positivity on every nonnegative combination of one Bernstein basis.
This is a finite polynomial statement, before any continuous extension. -/
theorem momentFunctional_nonneg_bernstein_combination
    (u : ℕ → ℝ) (hpos : BernsteinPositive u) (N : ℕ) (c : ℕ → ℝ)
    (hc : ∀ j : ℕ, j ≤ N → 0 ≤ c j) :
    0 ≤ momentFunctional u
      (∑ j ∈ Finset.range (N + 1), Polynomial.C (c j) * bernsteinPolynomial ℝ N j) := by
  simp only [map_sum, momentFunctional_C_mul, momentFunctional_bernsteinPolynomial]
  apply Finset.sum_nonneg
  intro j hj
  have hjN : j ≤ N := by
    have hj' := Finset.mem_range.mp hj
    omega
  exact mul_nonneg (hc j hjN) (hpos N j hjN)


/-! ## Retained generic TwoRoutes/BernsteinMomentLimit.lean -/

def shiftedMoments (u : ℕ → ℝ) (n : ℕ) : ℝ := u (n + 1)

theorem bernsteinWeight_shift (u : ℕ → ℝ) (N j : ℕ) :
    ((j : ℝ) + 1) * bernsteinWeight u (N + 1) (j + 1) =
      ((N : ℝ) + 1) * bernsteinWeight (shiftedMoments u) N j := by
  have hchooseNat :
      (j + 1) * Nat.choose (N + 1) (j + 1) = (N + 1) * Nat.choose N j := by
    simpa only [Nat.mul_comm] using (Nat.add_one_mul_choose_eq N j).symm
  have hchoose :
      ((j : ℝ) + 1) * (Nat.choose (N + 1) (j + 1) : ℝ) =
        ((N : ℝ) + 1) * (Nat.choose N j : ℝ) := by
    simpa only [Nat.cast_mul, Nat.cast_add, Nat.cast_one] using
      congrArg (fun n : ℕ => (n : ℝ)) hchooseNat
  have hsub : N + 1 - (j + 1) = N - j := by omega
  have hsum :
      (∑ r ∈ Finset.range (N - j + 1),
        (-1 : ℝ) ^ r * (Nat.choose (N - j) r : ℝ) * u (j + 1 + r)) =
      ∑ r ∈ Finset.range (N - j + 1),
        (-1 : ℝ) ^ r * (Nat.choose (N - j) r : ℝ) * shiftedMoments u (j + r) := by
    apply Finset.sum_congr rfl
    intro r hr
    rw [shiftedMoments, show j + 1 + r = j + r + 1 by omega]
  simp only [bernsteinWeight, hsub]
  rw [hsum, ← mul_assoc, hchoose, mul_assoc]

theorem bernsteinAverage_monomial_succ (u : ℕ → ℝ) (N k : ℕ) :
    bernsteinAverage u (N + 1) (fun q => q ^ (k + 1)) =
      ∑ j ∈ Finset.range (N + 1), bernsteinWeight (shiftedMoments u) N j *
        (((j : ℝ) + 1) / ((N : ℝ) + 1)) ^ k := by
  have hN : (N : ℝ) + 1 ≠ 0 := by positivity
  unfold bernsteinAverage
  rw [Finset.sum_range_succ']
  simp only [Nat.cast_zero, zero_div, zero_pow (Nat.succ_ne_zero k), mul_zero,
    add_zero, Nat.cast_add, Nat.cast_one]
  apply Finset.sum_congr rfl
  intro j hj
  have hlinear : bernsteinWeight u (N + 1) (j + 1) *
      (((j : ℝ) + 1) / ((N : ℝ) + 1)) =
      bernsteinWeight (shiftedMoments u) N j := by
    rw [← mul_div_assoc]
    apply (div_eq_iff hN).mpr
    simpa only [mul_comm] using bernsteinWeight_shift u N j
  rw [pow_succ]
  calc
    _ = (bernsteinWeight u (N + 1) (j + 1) *
          (((j : ℝ) + 1) / ((N : ℝ) + 1))) *
          (((j : ℝ) + 1) / ((N : ℝ) + 1)) ^ k := by ring
    _ = _ := by rw [hlinear]

def bernsteinMomentTransition (N k i : ℕ) : ℝ :=
  (Nat.choose k i : ℝ) * ((N : ℝ) / ((N : ℝ) + 1)) ^ i *
    (1 / ((N : ℝ) + 1)) ^ (k - i)

theorem bernsteinGrid_affine_pow (N j k : ℕ) (hN : N ≠ 0) :
    (((j : ℝ) + 1) / ((N : ℝ) + 1)) ^ k =
      ∑ i ∈ Finset.range (k + 1),
        bernsteinMomentTransition N k i * ((j : ℝ) / N) ^ i := by
  have hNr : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN
  have hNs : (N : ℝ) + 1 ≠ 0 := by positivity
  have haffine : ((j : ℝ) + 1) / ((N : ℝ) + 1) =
      ((j : ℝ) / N) * ((N : ℝ) / ((N : ℝ) + 1)) +
        1 / ((N : ℝ) + 1) := by
    field_simp [hNr, hNs]
    <;> ring
  rw [haffine, add_pow]
  apply Finset.sum_congr rfl
  intro i hi
  simp only [bernsteinMomentTransition, mul_pow]
  ring

theorem bernsteinAverage_monomial_recursion (u : ℕ → ℝ) (N k : ℕ)
    (hN : N ≠ 0) :
    bernsteinAverage u (N + 1) (fun q => q ^ (k + 1)) =
      ∑ i ∈ Finset.range (k + 1), bernsteinMomentTransition N k i *
        bernsteinAverage (shiftedMoments u) N (fun q => q ^ i) := by
  rw [bernsteinAverage_monomial_succ]
  simp_rw [bernsteinGrid_affine_pow N _ k hN, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  rw [bernsteinAverage, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  ring

theorem bernsteinMomentTransition_tendsto (k i : ℕ) (hi : i ≤ k) :
    Tendsto (fun N => bernsteinMomentTransition N k i) atTop
      (𝓝 (if i = k then (1 : ℝ) else 0)) := by
  have h := ((tendsto_const_nhds (x := (Nat.choose k i : ℝ))).mul
    ((tendsto_natCast_div_add_atTop (1 : ℝ)).pow i)).mul
      ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).pow (k - i))
  by_cases hik : i = k
  · subst i
    simpa [bernsteinMomentTransition] using h
  · have hsub : k - i ≠ 0 := by omega
    simpa [bernsteinMomentTransition, hik, zero_pow hsub] using h

/-- The atom measures on the finite Bernstein grids have the required moment
limits. Positivity is only needed later, to construct a positive limit measure. -/
theorem bernsteinAverage_monomial_tendsto (u : ℕ → ℝ) (k : ℕ) :
    Tendsto (fun N => bernsteinAverage u N (fun q => q ^ k))
      atTop (𝓝 (u k)) := by
  induction k using Nat.strong_induction_on generalizing u with
  | h k ih =>
    cases k with
    | zero =>
      have heq : (fun N => bernsteinAverage u N (fun q => q ^ 0)) =
          fun _ : ℕ => u 0 := by
        funext N
        simp only [bernsteinAverage, pow_zero, mul_one, sum_bernsteinWeight_eq]
      rw [heq]
      exact tendsto_const_nhds
    | succ k =>
      apply (tendsto_add_atTop_iff_nat 1).mp
      have hsum : Tendsto
          (fun N => ∑ i ∈ Finset.range (k + 1), bernsteinMomentTransition N k i *
            bernsteinAverage (shiftedMoments u) N (fun q => q ^ i))
          atTop (𝓝 (∑ i ∈ Finset.range (k + 1),
            (if i = k then (1 : ℝ) else 0) * shiftedMoments u i)) := by
        apply tendsto_finsetSum (Finset.range (k + 1))
        intro i hi
        have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        exact (bernsteinMomentTransition_tendsto k i hik).mul
          (ih i (by omega) (shiftedMoments u))
      have hlimit : (∑ i ∈ Finset.range (k + 1),
          (if i = k then (1 : ℝ) else 0) * shiftedMoments u i) = u (k + 1) := by
        simp [ite_mul, shiftedMoments]
      rw [hlimit] at hsum
      apply hsum.congr'
      filter_upwards [eventually_atTop.2 ⟨1, fun N hN => hN⟩] with N hN
      exact (bernsteinAverage_monomial_recursion u N k (by omega)).symm


/-! ## Retained generic TwoRoutes/HausdorffMeasure.lean -/

abbrev HausdorffInterval := Set.Icc (0 : ℝ) 1

/-- Extension used only at the finite grid. No continuity outside the interval
is needed or asserted. -/
def intervalExtension (f : C(HausdorffInterval, ℝ)) (q : ℝ) : ℝ :=
  if hq : q ∈ Set.Icc (0 : ℝ) 1 then f ⟨q, hq⟩ else 0

@[simp] theorem intervalExtension_apply (f : C(HausdorffInterval, ℝ))
    (q : HausdorffInterval) : intervalExtension f q = f q := by
  simp [intervalExtension, q.property]

theorem bernsteinAverage_congr_on_interval (u : ℕ → ℝ) (N : ℕ)
    (f g : ℝ → ℝ)
    (hfg : ∀ q ∈ Set.Icc (0 : ℝ) 1, f q = g q) :
    bernsteinAverage u N f = bernsteinAverage u N g := by
  unfold bernsteinAverage
  apply Finset.sum_congr rfl
  intro j hj
  have hjN : j ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  rw [hfg _ (bernsteinGrid_mem_Icc N j hjN)]

def continuousBernsteinAverage (u : ℕ → ℝ) (N : ℕ)
    (f : C(HausdorffInterval, ℝ)) : ℝ :=
  bernsteinAverage u N (intervalExtension f)

theorem continuousBernsteinAverage_add (u : ℕ → ℝ) (N : ℕ)
    (f g : C(HausdorffInterval, ℝ)) :
    continuousBernsteinAverage u N (f + g) =
      continuousBernsteinAverage u N f + continuousBernsteinAverage u N g := by
  unfold continuousBernsteinAverage
  rw [← bernsteinAverage_add]
  apply bernsteinAverage_congr_on_interval
  intro q hq
  simp [intervalExtension, hq]

theorem continuousBernsteinAverage_smul (u : ℕ → ℝ) (N : ℕ)
    (c : ℝ) (f : C(HausdorffInterval, ℝ)) :
    continuousBernsteinAverage u N (c • f) =
      c * continuousBernsteinAverage u N f := by
  unfold continuousBernsteinAverage
  rw [← bernsteinAverage_smul]
  apply bernsteinAverage_congr_on_interval
  intro q hq
  simp [intervalExtension, hq]

theorem continuousBernsteinAverage_const (u : ℕ → ℝ) (hzero : u 0 = 1)
    (N : ℕ) (c : ℝ) :
    continuousBernsteinAverage u N (ContinuousMap.const _ c) = c := by
  rw [continuousBernsteinAverage]
  calc
    bernsteinAverage u N (intervalExtension (ContinuousMap.const _ c)) =
        bernsteinAverage u N (fun _ => c) := by
      apply bernsteinAverage_congr_on_interval
      intro q hq
      simp [intervalExtension, hq]
    _ = c := bernsteinAverage_const u hzero N c

theorem continuousBernsteinAverage_mono (u : ℕ → ℝ)
    (hpos : BernsteinPositive u) (N : ℕ)
    {f g : C(HausdorffInterval, ℝ)} (hfg : f ≤ g) :
    continuousBernsteinAverage u N f ≤ continuousBernsteinAverage u N g := by
  apply bernsteinAverage_mono u hpos N
  intro q hq
  simpa [intervalExtension, hq] using hfg ⟨q, hq⟩

theorem continuousBernsteinAverage_abs_le (u : ℕ → ℝ) (hzero : u 0 = 1)
    (hpos : BernsteinPositive u) (N : ℕ) (f : C(HausdorffInterval, ℝ)) :
    |continuousBernsteinAverage u N f| ≤ ‖f‖ := by
  apply bernsteinAverage_abs_le u hzero hpos N
  intro q hq
  simpa [intervalExtension, hq, Real.norm_eq_abs] using
    ContinuousMap.norm_coe_le_norm f ⟨q, hq⟩

/-- All test functions use the same free ultrafilter; this is what preserves
addition and scalar multiplication in the selected limits. -/
theorem continuousBernsteinAverage_exists_ultralimit
    (u : ℕ → ℝ) (hzero : u 0 = 1) (hpos : BernsteinPositive u)
    (f : C(HausdorffInterval, ℝ)) :
    ∃ v : ℝ, Tendsto (fun N => continuousBernsteinAverage u N f)
      (Filter.hyperfilter ℕ : Filter ℕ) (𝓝 v) := by
  let A : ℕ → ℝ := fun N => continuousBernsteinAverage u N f
  let V : Ultrafilter ℝ := Ultrafilter.map A (Filter.hyperfilter ℕ)
  have hmem : Set.Icc (-‖f‖) ‖f‖ ∈ V := by
    change A ⁻¹' Set.Icc (-‖f‖) ‖f‖ ∈ (Filter.hyperfilter ℕ : Filter ℕ)
    apply Filter.Eventually.of_forall
    intro N
    exact abs_le.mp (continuousBernsteinAverage_abs_le u hzero hpos N f)
  obtain ⟨v, _, hv⟩ := isCompact_Icc.ultrafilter_le_nhds' V hmem
  refine ⟨v, ?_⟩
  change Filter.map A (Filter.hyperfilter ℕ : Filter ℕ) ≤ 𝓝 v
  simpa only [V, Ultrafilter.coe_map] using hv

def hausdorffValue (u : ℕ → ℝ) (hzero : u 0 = 1)
    (hpos : BernsteinPositive u) (f : C(HausdorffInterval, ℝ)) : ℝ :=
  Classical.choose (continuousBernsteinAverage_exists_ultralimit u hzero hpos f)

theorem tendsto_hausdorffValue (u : ℕ → ℝ) (hzero : u 0 = 1)
    (hpos : BernsteinPositive u) (f : C(HausdorffInterval, ℝ)) :
    Tendsto (fun N => continuousBernsteinAverage u N f)
      (Filter.hyperfilter ℕ : Filter ℕ) (𝓝 (hausdorffValue u hzero hpos f)) :=
  Classical.choose_spec (continuousBernsteinAverage_exists_ultralimit u hzero hpos f)

theorem hausdorffValue_add (u : ℕ → ℝ) (hzero : u 0 = 1)
    (hpos : BernsteinPositive u) (f g : C(HausdorffInterval, ℝ)) :
    hausdorffValue u hzero hpos (f + g) =
      hausdorffValue u hzero hpos f + hausdorffValue u hzero hpos g := by
  apply tendsto_nhds_unique (tendsto_hausdorffValue u hzero hpos (f + g))
  simpa only [continuousBernsteinAverage_add] using
    (tendsto_hausdorffValue u hzero hpos f).add
      (tendsto_hausdorffValue u hzero hpos g)

theorem hausdorffValue_smul (u : ℕ → ℝ) (hzero : u 0 = 1)
    (hpos : BernsteinPositive u) (c : ℝ) (f : C(HausdorffInterval, ℝ)) :
    hausdorffValue u hzero hpos (c • f) = c * hausdorffValue u hzero hpos f := by
  apply tendsto_nhds_unique (tendsto_hausdorffValue u hzero hpos (c • f))
  simpa only [continuousBernsteinAverage_smul] using
    (tendsto_hausdorffValue u hzero hpos f).const_mul c

theorem hausdorffValue_const (u : ℕ → ℝ) (hzero : u 0 = 1)
    (hpos : BernsteinPositive u) (c : ℝ) :
    hausdorffValue u hzero hpos (ContinuousMap.const _ c) = c := by
  apply tendsto_nhds_unique (tendsto_hausdorffValue u hzero hpos _)
  simpa only [continuousBernsteinAverage_const u hzero] using
    (tendsto_const_nhds : Tendsto (fun _ : ℕ => c)
      (Filter.hyperfilter ℕ : Filter ℕ) (𝓝 c))

theorem hausdorffValue_mono (u : ℕ → ℝ) (hzero : u 0 = 1)
    (hpos : BernsteinPositive u) {f g : C(HausdorffInterval, ℝ)}
    (hfg : f ≤ g) : hausdorffValue u hzero hpos f ≤ hausdorffValue u hzero hpos g := by
  exact le_of_tendsto_of_tendsto'
    (tendsto_hausdorffValue u hzero hpos f)
    (tendsto_hausdorffValue u hzero hpos g)
    (fun N => continuousBernsteinAverage_mono u hpos N hfg)

theorem hausdorffValue_abs_le (u : ℕ → ℝ) (hzero : u 0 = 1)
    (hpos : BernsteinPositive u) (f : C(HausdorffInterval, ℝ)) :
    |hausdorffValue u hzero hpos f| ≤ ‖f‖ := by
  exact le_of_tendsto' (tendsto_hausdorffValue u hzero hpos f).abs
    (fun N => continuousBernsteinAverage_abs_le u hzero hpos N f)

def hausdorffPositiveFunctional (u : ℕ → ℝ) (hzero : u 0 = 1)
    (hpos : BernsteinPositive u) : C_c(HausdorffInterval, ℝ) →ₚ[ℝ] ℝ where
  toFun f := hausdorffValue u hzero hpos f.toContinuousMap
  map_add' f g := hausdorffValue_add u hzero hpos f.toContinuousMap g.toContinuousMap
  map_smul' c f := by
    have hsmul : (c • f).toContinuousMap = c • f.toContinuousMap := by
      ext q
      simp
    change hausdorffValue u hzero hpos (c • f).toContinuousMap =
      c * hausdorffValue u hzero hpos f.toContinuousMap
    rw [hsmul]
    exact hausdorffValue_smul u hzero hpos c f.toContinuousMap
  monotone' := by
    intro f g hfg
    exact hausdorffValue_mono u hzero hpos (fun q => hfg q)

/-- The representing measure is constructed, not supplied as an assumption. -/
def hausdorffMeasure (u : ℕ → ℝ) (hzero : u 0 = 1)
    (hpos : BernsteinPositive u) : Measure HausdorffInterval :=
  RealRMK.rieszMeasure (hausdorffPositiveFunctional u hzero hpos)

theorem hausdorffMeasure_integral (u : ℕ → ℝ) (hzero : u 0 = 1)
    (hpos : BernsteinPositive u) (f : C(HausdorffInterval, ℝ)) :
    (∫ q, f q ∂hausdorffMeasure u hzero hpos) = hausdorffValue u hzero hpos f := by
  let fc : C_c(HausdorffInterval, ℝ) :=
    CompactlySupportedContinuousMap.continuousMapEquiv f
  have hfc : fc.toContinuousMap = f := by
    ext q
    exact CompactlySupportedContinuousMap.continuousMapEquiv_apply_toFun f q
  have h := RealRMK.integral_rieszMeasure
    (hausdorffPositiveFunctional u hzero hpos) fc
  change (∫ q, fc q ∂hausdorffMeasure u hzero hpos) =
    hausdorffValue u hzero hpos fc.toContinuousMap at h
  rw [hfc] at h
  simpa only [fc, CompactlySupportedContinuousMap.continuousMapEquiv_apply_toFun] using h

theorem hausdorffMeasure_univ (u : ℕ → ℝ) (hzero : u 0 = 1)
    (hpos : BernsteinPositive u) : hausdorffMeasure u hzero hpos Set.univ = 1 := by
  let oneC : C_c(HausdorffInterval, ℝ) :=
    CompactlySupportedContinuousMap.continuousMapEquiv (ContinuousMap.const _ (1 : ℝ))
  have hone : ∀ q, oneC q = 1 := by intro q; rfl
  have honeC : oneC.toContinuousMap = ContinuousMap.const _ (1 : ℝ) := by
    ext q
    exact hone q
  have hvalue : hausdorffPositiveFunctional u hzero hpos oneC = 1 := by
    change hausdorffValue u hzero hpos oneC.toContinuousMap = 1
    rw [honeC, hausdorffValue_const]
  apply le_antisymm
  · have h := RealRMK.rieszMeasure_le_of_eq_one
      (hausdorffPositiveFunctional u hzero hpos)
      (f := oneC) (fun q => by rw [hone]; positivity)
      (K := Set.univ) isCompact_univ (fun q _ => hone q)
    simpa only [hausdorffMeasure, hvalue, ENNReal.ofReal_one] using h
  · have h := RealRMK.le_rieszMeasure_tsupport_subset
      (hausdorffPositiveFunctional u hzero hpos)
      (f := oneC) (fun q => by rw [hone]; exact ⟨zero_le_one, le_rfl⟩)
      (V := Set.univ) (Set.subset_univ _)
    simpa only [hausdorffMeasure, hvalue, ENNReal.ofReal_one] using h

instance hausdorffMeasure_isProbabilityMeasure (u : ℕ → ℝ) (hzero : u 0 = 1)
    (hpos : BernsteinPositive u) : IsProbabilityMeasure (hausdorffMeasure u hzero hpos) :=
  ⟨hausdorffMeasure_univ u hzero hpos⟩

def intervalMonomial (k : ℕ) : C(HausdorffInterval, ℝ) where
  toFun q := (q : ℝ) ^ k
  continuous_toFun := continuous_subtype_val.pow k

theorem continuousBernsteinAverage_monomial (u : ℕ → ℝ) (N k : ℕ) :
    continuousBernsteinAverage u N (intervalMonomial k) =
      bernsteinAverage u N (fun q => q ^ k) := by
  apply bernsteinAverage_congr_on_interval
  intro q hq
  simp [intervalExtension, intervalMonomial, hq]

theorem hausdorffValue_monomial (u : ℕ → ℝ) (hzero : u 0 = 1)
    (hpos : BernsteinPositive u) (k : ℕ) :
    hausdorffValue u hzero hpos (intervalMonomial k) = u k := by
  apply tendsto_nhds_unique (tendsto_hausdorffValue u hzero hpos (intervalMonomial k))
  simpa only [continuousBernsteinAverage_monomial] using
    (bernsteinAverage_monomial_tendsto u k).mono_left Nat.hyperfilter_le_atTop

/-- The full Hausdorff conclusion, with no measure-existence premise. -/
theorem hausdorffMeasure_moment (u : ℕ → ℝ) (hzero : u 0 = 1)
    (hpos : BernsteinPositive u) (k : ℕ) :
    (∫ q, (q : ℝ) ^ k ∂hausdorffMeasure u hzero hpos) = u k := by
  have h := hausdorffMeasure_integral u hzero hpos (intervalMonomial k)
  rw [hausdorffValue_monomial] at h
  exact h

theorem exists_probabilityMeasure_of_bernsteinPositive
    (u : ℕ → ℝ) (hzero : u 0 = 1) (hpos : BernsteinPositive u) :
    ∃ σ : Measure HausdorffInterval, IsProbabilityMeasure σ ∧
      ∀ k : ℕ, (∫ q, (q : ℝ) ^ k ∂σ) = u k :=
  ⟨hausdorffMeasure u hzero hpos, inferInstance,
    hausdorffMeasure_moment u hzero hpos⟩


/-! ## New intrinsic variation and measure receiving layer -/

/-- The epsilon/cofinal form of liminf V(N)=1, where V is already known
to be monotone and at least one for normalized moments. -/
def CofinalVariationOne (u : ℕ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ N : ℕ,
    ∃ M : ℕ, N ≤ M ∧ rowVariation u M ≤ 1 + ε

theorem COFINAL_VARIATION_ONE_IFF_ALL_ROWS
    (u : ℕ → ℝ) (hzero : u 0 = 1) :
    CofinalVariationOne u ↔ ∀ N : ℕ, rowVariation u N = 1 := by
  constructor
  · intro h N
    apply le_antisymm _ (one_le_rowVariation u hzero N)
    by_contra hbad
    have hg : 1 < rowVariation u N := lt_of_not_ge hbad
    let ε : ℝ := (rowVariation u N - 1) / 2
    have he : 0 < ε := by dsimp [ε]; linarith
    obtain ⟨M, hNM, hM⟩ := h ε he N
    have hm := rowVariation_monotone u hNM
    dsimp [ε] at hM
    linarith
  · intro h ε he N
    exact ⟨N, le_rfl, by rw [h N]; linarith⟩

theorem COFINAL_VARIATION_ONE_IFF_BERNSTEIN_POSITIVE
    (u : ℕ → ℝ) (hzero : u 0 = 1) :
    CofinalVariationOne u ↔ BernsteinPositive u :=
  (COFINAL_VARIATION_ONE_IFF_ALL_ROWS u hzero).trans
    (all_rowVariation_eq_one_iff u hzero)

/-- Push the constructed compact-interval measure to the exact real-measure
type of the project HVR endpoint. -/
def realHausdorffMeasure (u : ℕ → ℝ) (hzero : u 0 = 1)
    (hpos : BernsteinPositive u) : Measure ℝ :=
  Measure.map (fun q : HausdorffInterval => (q : ℝ))
    (hausdorffMeasure u hzero hpos)

theorem realHausdorffMeasure_probability (u : ℕ → ℝ) (hzero : u 0 = 1)
    (hpos : BernsteinPositive u) :
    IsProbabilityMeasure (realHausdorffMeasure u hzero hpos) := by
  letI : IsProbabilityMeasure (hausdorffMeasure u hzero hpos) :=
    hausdorffMeasure_isProbabilityMeasure u hzero hpos
  have hm : Measurable (fun q : HausdorffInterval => (q : ℝ)) :=
    continuous_subtype_val.measurable
  unfold realHausdorffMeasure
  exact Measure.isProbabilityMeasure_map hm.aemeasurable

theorem realHausdorffMeasure_support (u : ℕ → ℝ) (hzero : u 0 = 1)
    (hpos : BernsteinPositive u) :
    realHausdorffMeasure u hzero hpos (Icc (0 : ℝ) 1) = 1 := by
  have hm : Measurable (fun q : HausdorffInterval => (q : ℝ)) :=
    continuous_subtype_val.measurable
  unfold realHausdorffMeasure
  rw [Measure.map_apply hm measurableSet_Icc]
  have hp : (fun q : HausdorffInterval => (q : ℝ)) ⁻¹' Icc (0 : ℝ) 1 =
      (univ : Set HausdorffInterval) := by
    ext q
    simp only [mem_preimage, mem_univ, iff_true]
    exact q.property
  rw [hp, hausdorffMeasure_univ]

theorem realHausdorffMeasure_moment (u : ℕ → ℝ) (hzero : u 0 = 1)
    (hpos : BernsteinPositive u) (n : ℕ) :
    (∫ q : ℝ, q ^ n ∂realHausdorffMeasure u hzero hpos) = u n := by
  unfold realHausdorffMeasure
  have hm : Measurable (fun q : HausdorffInterval => (q : ℝ)) :=
    continuous_subtype_val.measurable
  have hc : Continuous (fun q : ℝ => q ^ n) := continuous_id.pow n
  rw [MeasureTheory.integral_map hm.aemeasurable hc.aestronglyMeasurable]
  exact hausdorffMeasure_moment u hzero hpos n

/-- Literal integral model. It is not asserted to be the logarithmic
derivative of an actual completion until the normalized-moment identity
has been proved. Its two function fields both contain the same model
integral, so no additional analytic input is used to fill the endpoint. -/
def hausdorffModelResolvent (κ : ℝ) (σ : Measure ℝ) (y : ℂ) : ℂ :=
  (κ : ℂ) * ∫ q : ℝ, stieltjesKernel κ y q ∂σ

def hausdorffModel (u : ℕ → ℝ) (hzero : u 0 = 1)
    (hpos : BernsteinPositive u) (κ : ℝ) (hκ : 0 < κ) :
    HVRPositiveResolvent where
  sigma := realHausdorffMeasure u hzero hpos
  probability := realHausdorffMeasure_probability u hzero hpos
  support_on_unit_interval := realHausdorffMeasure_support u hzero hpos
  actualNormalizedMoment := u
  actualKappa := κ
  actualKappa_pos := hκ
  actualLogDerivative := hausdorffModelResolvent κ (realHausdorffMeasure u hzero hpos)
  resolvent := hausdorffModelResolvent κ (realHausdorffMeasure u hzero hpos)
  moments := realHausdorffMeasure_moment u hzero hpos
  germ := Filter.EventuallyEq.rfl
  upperHalfPlane := fun _ _ => rfl

/-- The real moments are derived from the exact complex derivatives.
Reality is retained as a separate exact condition, not silently imposed
by taking real parts. -/
def actualRealMoment (κ : ℝ) (Θ : ℂ → ℂ) (n : ℕ) : ℝ :=
  (actualNormalizedComplexMoment κ Θ n).re

def ActualMomentReality (κ : ℝ) (Θ : ℂ → ℂ) : Prop :=
  ∀ n : ℕ, ((actualRealMoment κ Θ n : ℝ) : ℂ) =
    actualNormalizedComplexMoment κ Θ n

theorem actualRealMoment_zero (κ : ℝ) (Θ : ℂ → ℂ) (hκ : 0 < κ)
    (hκexact : originTaylor Θ 0 = (κ : ℂ)) :
    actualRealMoment κ Θ 0 = 1 := by
  have hne : (κ : ℂ) ≠ 0 := by exact_mod_cast hκ.ne'
  unfold actualRealMoment actualNormalizedComplexMoment
  rw [hκexact]
  simp [momentScale, hne]

/-- The measure is genuinely constructed from the finite actual rows.
No preexisting datumwise HVR endpoint or moment-matching axiom is needed. -/
theorem ACTUAL_SQUARE_ZERO_LINE_OF_COFINAL_VARIATION
    (F Θ : ℂ → ℂ) (m : ℕ) (κ : ℝ) (hκ : 0 < κ)
    (hΘ : Differentiable ℂ Θ) (h0 : Θ 0 ≠ 0)
    (hSquare : ∀ s, F s = (s - (1 / 2 : ℂ)) ^ (2 * m) *
      Θ ((s - (1 / 2 : ℂ)) ^ 2))
    (hκexact : originTaylor Θ 0 = (κ : ℂ))
    (hreal : ActualMomentReality κ Θ)
    (hv : CofinalVariationOne (actualRealMoment κ Θ)) :
    ∀ s : ℂ, F s = 0 → s.re = (1 : ℝ) / 2 := by
  let u := actualRealMoment κ Θ
  have hu0 : u 0 = 1 := actualRealMoment_zero κ Θ hκ hκexact
  have hp : BernsteinPositive u :=
    (COFINAL_VARIATION_ONE_IFF_BERNSTEIN_POSITIVE u hu0).mp hv
  let H := hausdorffModel u hu0 hp κ hκ
  have hm : ∀ n : ℕ, actualNormalizedComplexMoment H.actualKappa Θ n =
      (H.actualNormalizedMoment n : ℂ) := by
    intro n
    exact (hreal n).symm
  have hg := (HVR_GERM_IFF_ACTUAL_NORMALIZED_MOMENTS H Θ hΘ h0).mpr hm
  exact SQUARED_HVR_GERM_TO_COMPLETED_ZERO_LINE H F Θ m hΘ h0 hSquare hg

/-- The degenerate constant squared completion needs no positive scale.
This branch does not assume zero-freeness of an arbitrary function. -/
def IntrinsicBernsteinCertificate (Θ : ℂ → ℂ) : Prop :=
  (∃ c : ℂ, c ≠ 0 ∧ ∀ y : ℂ, Θ y = c) ∨
    ∃ κ : ℝ, 0 < κ ∧ originTaylor Θ 0 = (κ : ℂ) ∧
      ActualMomentReality κ Θ ∧ CofinalVariationOne (actualRealMoment κ Θ)

theorem ACTUAL_SQUARE_ZERO_LINE_OF_INTRINSIC_BERNSTEIN
    (F Θ : ℂ → ℂ) (m : ℕ)
    (hΘ : Differentiable ℂ Θ) (h0 : Θ 0 ≠ 0)
    (hSquare : ∀ s, F s = (s - (1 / 2 : ℂ)) ^ (2 * m) *
      Θ ((s - (1 / 2 : ℂ)) ^ 2))
    (h : IntrinsicBernsteinCertificate Θ) :
    ∀ s : ℂ, F s = 0 → s.re = (1 : ℝ) / 2 := by
  rcases h with ⟨c, hc, hconst⟩ | ⟨κ, hκ, hκexact, hreal, hv⟩
  · intro s hs
    by_contra hbad
    have hs0 : s - (1 / 2 : ℂ) ≠ 0 := by
      intro he
      have hh := congrArg Complex.re (sub_eq_zero.mp he)
      norm_num at hh
      exact hbad hh
    rw [hSquare s, hconst] at hs
    exact (mul_ne_zero (pow_ne_zero _ hs0) hc) hs
  · exact ACTUAL_SQUARE_ZERO_LINE_OF_COFINAL_VARIATION F Θ m κ hκ
      hΘ h0 hSquare hκexact hreal hv

/-- Only the square geometry of the actual completed functions is carried
here. There are no datumwise preconstructed HVR measures or endpoints. -/
structure AutomorphicIntrinsicSquareGeometry (A : AutomorphicData)
    (C : CompletedData A) where
  theta : A.Datum → ℂ → ℂ
  centralOrder : A.Datum → ℕ
  thetaEntire : ∀ D, Differentiable ℂ (theta D)
  thetaOriginNonzero : ∀ D, theta D 0 ≠ 0
  exactSquare : ∀ D s, C.completion D s =
    (s - (1 / 2 : ℂ)) ^ (2 * centralOrder D) * theta D ((s - (1 / 2 : ℂ)) ^ 2)

theorem GRAND_RH_COMPLETED_FROM_INTRINSIC_BERNSTEIN
    (A : AutomorphicData) (C : CompletedData A)
    (G : AutomorphicIntrinsicSquareGeometry A C)
    (h : ∀ D : A.Datum, IntrinsicBernsteinCertificate (G.theta D)) :
    GRAND_RH_COMPLETED C := by
  intro D s hs
  exact ACTUAL_SQUARE_ZERO_LINE_OF_INTRINSIC_BERNSTEIN
    (C.completion D) (G.theta D) (G.centralOrder D)
    (G.thetaEntire D) (G.thetaOriginNonzero D) (G.exactSquare D) (h D) s hs

theorem GRAND_RH_ON_FROM_INTRINSIC_COFINAL_VARIATION
    (A : AutomorphicData) (C : CompletedData A) (U : CompletedAutomorphicUniverse)
    (coverage : GermPairZeroCoverage C U)
    (G : AutomorphicIntrinsicSquareGeometry A C)
    (h : ∀ D : A.Datum, IntrinsicBernsteinCertificate (G.theta D)) :
    GRAND_RH_COMPLETED_ON U := by
  intro K n hn π ρ hz
  exact GRAND_RH_COMPLETED_FROM_INTRINSIC_BERNSTEIN A C G h
    (coverage.encode K n hn π) ρ (coverage.preserveZero K n hn π ρ hz)

#print axioms COFINAL_VARIATION_ONE_IFF_BERNSTEIN_POSITIVE
#print axioms exists_probabilityMeasure_of_bernsteinPositive
#print axioms realHausdorffMeasure_moment
#print axioms ACTUAL_SQUARE_ZERO_LINE_OF_COFINAL_VARIATION
#print axioms GRAND_RH_ON_FROM_INTRINSIC_COFINAL_VARIATION

end LanglandsAssembly.GrandRHHVRHausdorffConstruction
