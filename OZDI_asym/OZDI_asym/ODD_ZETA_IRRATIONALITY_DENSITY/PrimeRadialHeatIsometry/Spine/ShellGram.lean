import Mathlib.Topology.Algebra.InfiniteSum.Constructions
import Mathlib.Topology.Algebra.InfiniteSum.Real
import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.PrimeRadialHeatIsometry.Spine.KernelAtom

/-!
# The Gram identity for two radial heat shells

The binomial transform has only nonnegative terms. Summing first over
the Poisson index gives a convergent Bessel series. This justifies the
opposite order needed to integrate the shell against the atom expansion.
-/

set_option autoImplicit false
noncomputable section

namespace PrimeRadialHeatIsometry

open Secondgen.Admission.OddURH.RadialHeat MeasureTheory

private theorem pair_as_pois (x y : ℝ) (k : ℕ) :
    pois x k * (pois y k / ((k : ℝ) + 1)) = pairSeries x y k := by
  unfold pois pairSeries
  rw [div_div, div_mul_div_comm, ← mul_pow, Nat.factorial_succ,
    Nat.cast_mul, Nat.cast_add, Nat.cast_one, mul_comm (k.factorial : ℝ) ((k : ℝ) + 1)]

/-- The triangular sum is evaluated by first summing each column of
the corresponding nonnegative series on ℕ × ℕ. -/
private theorem poisson_triangle {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    HasSum (fun q : ℕ => pois x q * ∑ k ∈ Finset.range (q + 1),
      (q.choose k : ℝ) * pois y k / ((k : ℝ) + 1))
      (Real.exp x * ∑' k, pairSeries x y k) := by
  let f : ℕ × ℕ → ℝ := fun r => pois x r.2 *
    ((r.2.choose r.1 : ℝ) * pois y r.1 / ((r.1 : ℝ) + 1))
  have hcol (k : ℕ) : HasSum (fun q => f (k, q)) (Real.exp x * pairSeries x y k) := by
    have he : Real.exp x * pairSeries x y k =
        (pois x k * Real.exp x) * (pois y k / ((k : ℝ) + 1)) := by
      rw [← pair_as_pois]
      ring
    rw [he]
    refine ((pois_choose x k).mul_right (pois y k / ((k : ℝ) + 1))).congr_fun ?_
    intro q
    dsimp only [f]
    ring
  have hn : 0 ≤ f := by
    rintro ⟨k, q⟩
    change 0 ≤ pois x q * ((q.choose k : ℝ) * pois y k / ((k : ℝ) + 1))
    exact mul_nonneg (pois_nonneg hx q) (div_nonneg
      (mul_nonneg (Nat.cast_nonneg _) (pois_nonneg hy k)) (by positivity))
  have hcols : HasSum (fun k => ∑' q, f (k, q)) (Real.exp x * ∑' k, pairSeries x y k) :=
    ((pairSeries_summable hx hy).hasSum.mul_left (Real.exp x)).congr_fun
      fun k => (hcol k).tsum_eq
  have hsum : Summable f := (summable_prod_of_nonneg hn).mpr
    ⟨fun k => (hcol k).summable, hcols.summable⟩
  have htotal : HasSum f (Real.exp x * ∑' k, pairSeries x y k) := by
    rw [← hcols.tsum_eq, ← hsum.tsum_prod]
    exact hsum.hasSum
  have hswap : HasSum (fun r : ℕ × ℕ => f (r.2, r.1))
      (Real.exp x * ∑' k, pairSeries x y k) :=
    (Equiv.prodComm ℕ ℕ).hasSum_iff.mpr htotal
  refine hswap.prod_fiberwise ?_
  intro q
  change HasSum (fun k => f (k, q))
    (pois x q * ∑ k ∈ Finset.range (q + 1), (q.choose k : ℝ) * pois y k / ((k : ℝ) + 1))
  rw [Finset.mul_sum]
  change HasSum (fun k => f (k, q)) (∑ k ∈ Finset.range (q + 1), f (k, q))
  refine hasSum_sum_of_ne_finset_zero ?_
  intro k hk
  have hqk : q < k := lt_of_not_ge (fun h => hk (Finset.mem_range_succ_iff.mpr h))
  simp [f, Nat.choose_eq_zero_of_lt hqk]

private def gramTerm (x y : ℝ) (q : ℕ) (t : ℝ) : ℝ :=
  (Real.exp (-x) * pois (x/2) q) * (kernel t y * atom q t / t)

private theorem gram_integrals {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    HasSum (fun q => ∫ t : ℝ in Set.Ioi 0, gramTerm x y q t)
      ((Real.exp (-(x/2)) * Real.exp (-(y/2)) * ∑' k, pairSeries (x/2) (y/2) k) / 4) := by
  have he : Real.exp (-x) * Real.exp (x/2) = Real.exp (-(x/2)) := by
    rw [← Real.exp_add, show -x + x/2 = -(x/2) by ring]
  have hc : (Real.exp (-(x/2)) * Real.exp (-(y/2)) * ∑' k, pairSeries (x/2) (y/2) k) / 4 =
      (Real.exp (-x) * Real.exp (-(y/2)) / 4) *
        (Real.exp (x/2) * ∑' k, pairSeries (x/2) (y/2) k) := by
    rw [← he]
    ring
  rw [hc]
  refine ((poisson_triangle (by positivity : 0 ≤ x / 2) (by positivity : 0 ≤ y / 2)).mul_left
    (Real.exp (-x) * Real.exp (-(y/2)) / 4)).congr_fun ?_
  intro q
  unfold gramTerm
  rw [integral_const_mul]
  calc
    _ = (Real.exp (-x) * pois (x/2) q / 4) *
        (4 * ∫ t : ℝ in Set.Ioi 0, kernel t y * atom q t / t) := by ring
    _ = _ := by
      rw [(kernel_atom q q le_rfl hy).2]
      ring

private theorem gram_pointwise {x y t : ℝ} (hx : 0 ≤ x) (ht : 0 < t) :
    HasSum (fun q => gramTerm x y q t) (kernel t x * kernel t y / t) := by
  have he : kernel t x * kernel t y / t =
      (Real.exp (-x) * (kernel t y / t)) * (Real.exp x * kernel t x) := by
    have hh : Real.exp (-x) * Real.exp x = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    calc
      _ = (Real.exp (-x) * Real.exp x) * (kernel t x * kernel t y / t) := by
        rw [hh, one_mul]
      _ = _ := by ring
  rw [he]
  refine ((kernel_expansion hx ht).mul_left (Real.exp (-x) * (kernel t y / t))).congr_fun ?_
  intro q
  unfold gramTerm
  ring

/-- The shell Gram identity, including integrability and the zero-radius cases. -/
theorem shell_gram {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    IntegrableOn (fun t => kernel t x * kernel t y / t) (Set.Ioi 0) ∧
    4 * (∫ t : ℝ in Set.Ioi 0, kernel t x * kernel t y / t) =
      Real.exp (-(x/2)) * Real.exp (-(y/2)) * ∑' n, pairSeries (x/2) (y/2) n := by
  have hi : ∀ q, IntegrableOn (gramTerm x y q) (Set.Ioi 0) := by
    intro q
    exact Integrable.const_mul (kernel_atom q q le_rfl hy).1
      (Real.exp (-x) * pois (x/2) q)
  have hn : ∀ q t, 0 < t → 0 ≤ gramTerm x y q t := by
    intro q t ht
    exact mul_nonneg (mul_nonneg (Real.exp_pos (-x)).le (pois_nonneg (by positivity : 0 ≤ x/2) q))
      (div_nonneg (mul_nonneg (kernel_nonneg ht.le hy) (atom_nonneg q ht.le)) ht.le)
  obtain ⟨hint, hval⟩ := integrate_series (F := gramTerm x y) hi hn (gram_integrals hx hy)
  have he : Set.EqOn (fun t => ∑' q, gramTerm x y q t)
      (fun t => kernel t x * kernel t y / t) (Set.Ioi 0) :=
    fun t ht => (gram_pointwise (y := y) hx (show 0 < t from ht)).tsum_eq
  refine ⟨hint.congr_fun he measurableSet_Ioi, ?_⟩
  rw [← setIntegral_congr_fun measurableSet_Ioi he, hval]
  ring

/-- Equation (6) with a single exponential and the product of the full radii. -/
theorem shell_gram_closed {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    4 * (∫ t : ℝ in Set.Ioi 0, kernel t x * kernel t y / t) =
      Real.exp (-(x + y) / 2) * ∑' n : ℕ,
        (x * y / 4) ^ n / ((n.factorial : ℝ) * ((n + 1).factorial : ℝ)) := by
  rw [(shell_gram hx hy).2, ← Real.exp_add,
    show -(x / 2) + -(y / 2) = -(x + y) / 2 by ring]
  simp only [pairSeries, show x / 2 * (y / 2) = x * y / 4 by ring]

#print axioms shell_gram
#print axioms shell_gram_closed

end PrimeRadialHeatIsometry

end
