import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Instances.Complex
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Topology.Algebra.InfiniteSum.Constructions

/-!
# A6 — Complex atomic Stieltjes transforms

Countable absolutely summable atomic data gives a locally uniformly
convergent transform on the unit disk. Repeated locations are permitted;
pole residues use the aggregate mass at each distinct location.
-/

noncomputable section
open scoped BigOperators

namespace Secondgen.Foundations.A6

def transform {ι : Type*} (s : Finset ι)
    (weight : ι → ℂ) (location : ι → ℝ) (z : ℂ) : ℂ :=
  ∑ i ∈ s, weight i / (1 - z * (location i : ℂ))

def moment {ι : Type*} (s : Finset ι)
    (weight : ι → ℂ) (location : ι → ℝ) (j : ℕ) : ℂ :=
  ∑ i ∈ s, weight i * (location i : ℂ) ^ j

structure AtomicData where
  weight : ℕ → ℂ
  location : ℕ → ℝ
  location_nonneg : ∀ n, 0 ≤ location n
  location_le_one : ∀ n, location n ≤ 1
  weight_summable : Summable (fun n => ‖weight n‖)

def atomicMoment (μ : AtomicData) (j : ℕ) : ℂ :=
  tsum (fun n : ℕ => μ.weight n * (μ.location n : ℂ) ^ j)

def atomicTransform (μ : AtomicData) (z : ℂ) : ℂ :=
  tsum (fun n : ℕ => μ.weight n / (1 - z * (μ.location n : ℂ)))

def DenominatorBound (r : ℝ) (z : ℂ) (x : ℝ) : Prop :=
  0 ≤ r →
  r < 1 →
  ‖z‖ ≤ r →
  0 ≤ x →
  x ≤ 1 →
  1 - r ≤ ‖(1 : ℂ) - z * (x : ℂ)‖

def AtomicTermMajorant (μ : AtomicData) (r : ℝ) (z : ℂ) : Prop :=
  0 ≤ r →
  r < 1 →
  ‖z‖ ≤ r →
  ∀ n,
    ‖μ.weight n / (1 - z * (μ.location n : ℂ))‖
      ≤ ‖μ.weight n‖ / (1 - r)

def MomentSummability (μ : AtomicData) (j : ℕ) : Prop :=
  Summable (fun n =>
    ‖μ.weight n * (μ.location n : ℂ) ^ j‖)

private theorem support_norm {x : ℝ} (hx : 0 ≤ x) (hx1 : x ≤ 1) :
    ‖(x : ℂ)‖ ≤ 1 := by
  rw [Complex.norm_real, Real.norm_of_nonneg hx]
  exact hx1

theorem denominator_bound (r : ℝ) (z : ℂ) (x : ℝ) :
    DenominatorBound r z x := by
  intro _ _ hz hx hx1
  have hb : ‖z * (x : ℂ)‖ ≤ r := by
    rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg z) (support_norm hx hx1)).trans hz
  calc
    1 - r ≤ ‖(1 : ℂ)‖ - ‖z * (x : ℂ)‖ := by
      rw [norm_one]
      exact sub_le_sub_left hb _
    _ ≤ _ := norm_sub_norm_le _ _

theorem atomic_term_majorant (μ : AtomicData) (r : ℝ) (z : ℂ) :
    AtomicTermMajorant μ r z := by
  intro hr hr1 hz n
  rw [norm_div]
  exact div_le_div_of_nonneg_left (norm_nonneg _) (sub_pos.mpr hr1)
    (denominator_bound r z _ hr hr1 hz (μ.location_nonneg n) (μ.location_le_one n))

theorem moment_summability (μ : AtomicData) (j : ℕ) :
    MomentSummability μ j := by
  unfold MomentSummability
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) ?_ μ.weight_summable
  intro n
  rw [norm_mul, norm_pow]
  exact mul_le_of_le_one_right (norm_nonneg _)
    (pow_le_one₀ (norm_nonneg _)
      (support_norm (μ.location_nonneg n) (μ.location_le_one n)))

theorem transform_norm_summable (μ : AtomicData) (z : ℂ) (hz : ‖z‖ < 1) :
    Summable (fun n => ‖μ.weight n / (1 - z * (μ.location n : ℂ))‖) :=
  Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
    (atomic_term_majorant μ ‖z‖ z (norm_nonneg _) hz le_rfl)
    (μ.weight_summable.div_const _)

/-- Uniform convergence of the actual finite truncations on every closed
subdisk, with one majorant for the entire subdisk. -/
theorem transform_uniform (μ : AtomicData) {r : ℝ} (hr : 0 ≤ r) (hr1 : r < 1) :
    TendstoUniformlyOn
      (fun N => transform (Finset.range N) μ.weight μ.location)
      (atomicTransform μ) Filter.atTop {z : ℂ | ‖z‖ ≤ r} := by
  exact tendstoUniformlyOn_tsum_nat
    (f := fun n (z : ℂ) => μ.weight n / (1 - z * (μ.location n : ℂ)))
    (μ.weight_summable.div_const (1 - r))
    (fun n z hz => atomic_term_majorant μ r z hr hr1 hz n)

/-- Absolute convergence on the product of the atom and degree indices
justifies the exchange of the geometric series and the atomic sum. -/
theorem atomicTransform_hasSum (μ : AtomicData) (z : ℂ) (hz : ‖z‖ < 1) :
    HasSum (fun j : ℕ => atomicMoment μ j * z ^ j) (atomicTransform μ z) := by
  let F : ℕ → ℕ → ℂ := fun n j => μ.weight n * (μ.location n : ℂ) ^ j * z ^ j
  have hF : Summable (Function.uncurry F) := by
    have hgeo := summable_geometric_of_lt_one (norm_nonneg z) hz
    refine Summable.of_norm_bounded (μ.weight_summable.mul_of_nonneg hgeo
      (fun n => norm_nonneg (μ.weight n)) (fun j => pow_nonneg (norm_nonneg z) j)) ?_
    rintro ⟨n, j⟩
    change ‖μ.weight n * (μ.location n : ℂ) ^ j * z ^ j‖ ≤ ‖μ.weight n‖ * ‖z‖ ^ j
    rw [norm_mul, norm_mul, norm_pow, norm_pow]
    exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (norm_nonneg _)
      (pow_le_one₀ (norm_nonneg _) (support_norm (μ.location_nonneg n)
        (μ.location_le_one n)))) (pow_nonneg (norm_nonneg _) _)
  have hcol (j : ℕ) : (∑' n, F n j) = atomicMoment μ j * z ^ j := by
    unfold F atomicMoment
    rw [tsum_mul_right]
  have hrow (n : ℕ) : (∑' j, F n j) = μ.weight n / (1 - z * (μ.location n : ℂ)) := by
    have hx : ‖z * (μ.location n : ℂ)‖ < 1 := by
      rw [norm_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_right (norm_nonneg _)
        (support_norm (μ.location_nonneg n) (μ.location_le_one n))) hz
    simpa only [F, div_eq_mul_inv, mul_comm z (μ.location n : ℂ), mul_pow, mul_assoc]
      using ((hasSum_geometric_of_norm_lt_one hx).mul_left (μ.weight n)).tsum_eq
  have hs : HasSum (fun j => ∑' n, F n j) (∑' j, ∑' n, F n j) :=
    hF.prod_symm.prod.hasSum
  rw [hF.tsum_comm] at hs
  simpa only [hcol, hrow, atomicTransform] using hs

theorem atomicTransform_eq_tsum (μ : AtomicData) (z : ℂ) (hz : ‖z‖ < 1) :
    atomicTransform μ z = ∑' j : ℕ, atomicMoment μ j * z ^ j :=
  (atomicTransform_hasSum μ z hz).tsum_eq.symm

end Secondgen.Foundations.A6
