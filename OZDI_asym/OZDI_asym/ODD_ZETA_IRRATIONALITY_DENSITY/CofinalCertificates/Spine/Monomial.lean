import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.PrimeHeatPrincipalBridge.main
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The real polynomial isometry for the principal coefficient transform -/

set_option autoImplicit false
noncomputable section

namespace PrimeRadialHeatIsometry.PrincipalBridge.Cofinal

open MeasureTheory

def mono (n k : ℕ) : ℝ := ((n : ℝ) / (n + 1)) ^ k / (n + 1)

/-- The geometric coefficient sequences have the same Gram entries as monomials. -/
theorem mono_gram (n m : ℕ) :
    HasSum (fun k => mono n k * mono m k) (1 / ((n : ℝ) + m + 1)) := by
  let r : ℝ := ((n : ℝ) / (n + 1)) * ((m : ℝ) / (m + 1))
  have hn : 0 < (n : ℝ) + 1 := by positivity
  have hm : 0 < (m : ℝ) + 1 := by positivity
  have hr : 0 ≤ r := by unfold r; positivity
  have hd : (1 - r) * (((n : ℝ) + 1) * ((m : ℝ) + 1)) = (n : ℝ) + m + 1 := by
    unfold r
    field_simp [hn.ne', hm.ne'] <;> ring
  have hlt : r < 1 := by
    apply sub_pos.mp
    apply (mul_pos_iff_of_pos_right (mul_pos hn hm)).mp
    rw [hd]
    positivity
  have hv : 1 / ((n : ℝ) + m + 1) =
      (1 - r)⁻¹ * (((n : ℝ) + 1) * ((m : ℝ) + 1))⁻¹ := by
    rw [← hd, ← div_div, one_div, div_eq_mul_inv]
  rw [hv]
  refine ((hasSum_geometric_of_lt_one hr hlt).mul_right _).congr_fun fun k => ?_
  unfold mono r
  rw [mul_pow, ← div_eq_mul_inv, div_mul_div_comm]

def polySeq (p : ℕ →₀ ℝ) (k : ℕ) : ℝ :=
  ∑ n ∈ p.support, p n * mono n k

def polyVal (p : ℕ →₀ ℝ) (x : ℝ) : ℝ :=
  ∑ n ∈ p.support, p n * x ^ n

theorem polySeq_sub (p q : ℕ →₀ ℝ) (k : ℕ) :
    polySeq (p - q) k = polySeq p k - polySeq q k :=
  Finsupp.sum_sub_index (f := p) (g := q) (h := fun n a => a * mono n k)
    (fun n a b => sub_mul a b (mono n k))

theorem polyVal_sub (p q : ℕ →₀ ℝ) (x : ℝ) :
    polyVal (p - q) x = polyVal p x - polyVal q x :=
  Finsupp.sum_sub_index (f := p) (g := q) (h := fun n a => a * x ^ n)
    (fun n a b => sub_mul a b (x ^ n))

theorem continuous_polyVal (p : ℕ →₀ ℝ) : Continuous (polyVal p) :=
  continuous_finsetSum (f := fun n (x : ℝ) => p n * x ^ n) p.support
    (fun n _ => continuous_const.mul (continuous_id.pow n))

private theorem pair_continuous (n m : ℕ) (u v : ℝ) :
    Continuous (fun x : ℝ => (u * x ^ n) * (v * x ^ m)) :=
  (continuous_const.mul (continuous_id.pow n)).mul (continuous_const.mul (continuous_id.pow m))

private theorem pair_gram (n m : ℕ) (u v : ℝ) :
    HasSum (fun k => (u * mono n k) * (v * mono m k))
      (∫ x in (0 : ℝ)..1, (u * x ^ n) * (v * x ^ m)) := by
  have he : (fun x : ℝ => (u * x ^ n) * (v * x ^ m)) =
      fun x => (u * v) * x ^ (n + m) := by
    funext x
    rw [pow_add]
    ring
  rw [he, intervalIntegral.integral_const_mul, integral_pow]
  simp only [one_pow, zero_pow (Nat.succ_ne_zero (n + m)), sub_zero, Nat.cast_add]
  refine ((mono_gram n m).mul_left (u * v)).congr_fun fun k => ?_
  ring

private theorem sum_gram (s : Finset ℕ) (f : ℕ → ℝ → ℝ) (g : ℕ → ℕ → ℝ)
    (hc : ∀ i, Continuous (f i))
    (hs : ∀ i, HasSum (g i) (∫ x in (0 : ℝ)..1, f i x)) :
    HasSum (fun k => ∑ i ∈ s, g i k) (∫ x in (0 : ℝ)..1, ∑ i ∈ s, f i x) := by
  rw [intervalIntegral.integral_finsetSum (s := s) (f := f) (μ := volume)
    (fun i _ => (hc i).intervalIntegrable 0 1)]
  exact hasSum_sum (s := s) (f := g) (a := fun i => ∫ x in (0 : ℝ)..1, f i x)
    (fun i _ => hs i)

/-- Mixed inner products are preserved on all finite real polynomials. -/
theorem poly_gram (p q : ℕ →₀ ℝ) :
    HasSum (fun k => polySeq p k * polySeq q k)
      (∫ x in (0 : ℝ)..1, polyVal p x * polyVal q x) := by
  simp only [polySeq, polyVal, Finset.sum_mul_sum]
  refine sum_gram p.support
    (fun n x => ∑ m ∈ q.support, (p n * x ^ n) * (q m * x ^ m))
    (fun n k => ∑ m ∈ q.support, (p n * mono n k) * (q m * mono m k)) ?_ ?_
  · intro n
    exact continuous_finsetSum (f := fun m (x : ℝ) => (p n * x ^ n) * (q m * x ^ m)) q.support
      (fun m _ => pair_continuous n m (p n) (q m))
  · intro n
    exact sum_gram q.support
      (fun m x => (p n * x ^ n) * (q m * x ^ m))
      (fun m k => (p n * mono n k) * (q m * mono m k))
      (fun m => pair_continuous n m (p n) (q m))
      (fun m => pair_gram n m (p n) (q m))

theorem poly_isometry (p : ℕ →₀ ℝ) :
    HasSum (fun k => (polySeq p k) ^ 2) (∫ x in (0 : ℝ)..1, (polyVal p x) ^ 2) := by
  simpa only [sq] using poly_gram p p

end PrimeRadialHeatIsometry.PrincipalBridge.Cofinal

end
