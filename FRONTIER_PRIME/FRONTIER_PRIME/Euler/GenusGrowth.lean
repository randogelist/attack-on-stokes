/-
Copyright (c) 2026 Tristen Harr. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tristen Harr

Adapted from RiemannHypothesis/HadamardProduct/CanonicalProductGrowth.lean.
This proof uses a direct squared-norm inequality and passes bounds for finite
products to the limit uniformly over each disk.
-/
import FRONTIER_PRIME.Euler.GenusConvergence
import Mathlib.Topology.Algebra.InfiniteSum.Order

/-! Minimal quadratic type of a genus-one product with summable inverse squares. -/

namespace FrontierPrime.Expanded
open Filter
open scoped Topology
set_option autoImplicit false

private theorem genus_linear_bound (w : ℂ) :
    ‖(1 - w) * Complex.exp w‖ ≤ Real.exp (2 * ‖w‖) := by
  have h : ‖1 - w‖ ≤ Real.exp ‖w‖ := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_one, add_comm]
    exact Real.add_one_le_exp _
  rw [norm_mul, Complex.norm_exp, two_mul, Real.exp_add]
  exact mul_le_mul h (Real.exp_le_exp.mpr (Complex.re_le_norm w))
    (Real.exp_pos _).le (Real.exp_pos _).le

/-- In the square of the norm, the linear term in the real part cancels. -/
private theorem genus_quadratic_bound (w : ℂ) :
    ‖(1 - w) * Complex.exp w‖ ≤ Real.exp (‖w‖ ^ 2 / 2) := by
  have he : ‖1 - w‖ ^ 2 = (‖w‖ ^ 2 - 2 * w.re) + 1 := by
    simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re,
      Complex.sub_im, Complex.one_re, Complex.one_im]
    ring
  rw [norm_mul, Complex.norm_exp]
  apply (sq_le_sq₀ (mul_nonneg (norm_nonneg _) (Real.exp_pos _).le) (Real.exp_pos _).le).mp
  rw [mul_pow, he]
  refine (mul_le_mul_of_nonneg_right (Real.add_one_le_exp _) (sq_nonneg _)).trans_eq ?_
  simp only [pow_two, ← Real.exp_add]
  congr 1
  ring

variable {ι : Type*}

private theorem genus_finite_bound (ρ : ι → ℂ) (z : ℂ) (S : Finset ι) (b : ι → ℝ)
    (h : ∀ i, ‖genusFactor (ρ i) z‖ ≤ Real.exp (b i)) :
    ‖∏ i ∈ S, genusFactor (ρ i) z‖ ≤ Real.exp (∑ i ∈ S, b i) := by
  rw [norm_prod, Real.exp_sum]
  exact Finset.prod_le_prod (fun _ _ => norm_nonneg _) (fun i _ => h i)

private theorem genus_disk_bounds (ρ : ι → ℂ) (S : Finset ι)
    {z : ℂ} {R : ℝ} (hz : ‖z‖ ≤ R) :
    ‖∏ i ∈ S, genusFactor (ρ i) z‖ ≤ Real.exp (R * ∑ i ∈ S, 2 * ‖ρ i‖⁻¹) ∧
    ‖∏ i ∈ S, genusFactor (ρ i) z‖ ≤ Real.exp (R ^ 2 / 2 * ∑ i ∈ S, (‖ρ i‖⁻¹) ^ 2) := by
  have hb (i : ι) : ‖z / ρ i‖ ≤ R * ‖ρ i‖⁻¹ := by
    rw [norm_div, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right hz (inv_nonneg.mpr (norm_nonneg _))
  constructor
  · rw [Finset.mul_sum]
    refine genus_finite_bound ρ z S _ fun i => ?_
    refine (genus_linear_bound (z / ρ i)).trans (Real.exp_le_exp.mpr ?_)
    linarith only [hb i]
  · rw [Finset.mul_sum]
    refine genus_finite_bound ρ z S _ fun i => ?_
    refine (genus_quadratic_bound (z / ρ i)).trans (Real.exp_le_exp.mpr ?_)
    have h := pow_le_pow_left₀ (norm_nonneg _) (hb i) 2
    rw [mul_pow] at h
    linarith only [h]

/-- A fixed finite set of factors costs only a linear exponential. All
remaining factors cost an arbitrarily small multiple of the squared radius. -/
theorem genus_growth (ρ : ι → ℂ) (hs : Summable (fun i => (‖ρ i‖⁻¹) ^ 2)) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ R : ℝ in atTop, ∀ z : ℂ, ‖z‖ ≤ R →
      ‖∏' i, genusFactor (ρ i) z‖ ≤ Real.exp (ε * R ^ 2) := by
  classical
  intro ε hε
  let u := fun i : ι => (‖ρ i‖⁻¹) ^ 2
  have ht : Tendsto (fun S : Finset ι => ∑ i ∈ S, u i) atTop (𝓝 (∑' i, u i)) :=
    hs.hasSum
  have hnear : ∀ᶠ S : Finset ι in atTop, (∑' i, u i) - ε < ∑ i ∈ S, u i :=
    (tendsto_order.1 ht).1 _ (sub_lt_self _ hε)
  obtain ⟨F, hF⟩ := hnear.exists
  let A := ∑ i ∈ F, 2 * ‖ρ i‖⁻¹
  filter_upwards [eventually_ge_atTop (2 * A / ε)] with R hR z hz
  have hR0 : 0 ≤ R := (norm_nonneg z).trans hz
  have hhead : R * A ≤ ε / 2 * R ^ 2 := by
    linarith only [mul_le_mul_of_nonneg_left ((div_le_iff₀ hε).mp hR) hR0]
  have hlim := ((genus_convergence ρ hs).tendsto_at (Set.mem_univ z)).norm
  refine le_of_tendsto hlim ?_
  filter_upwards [eventually_ge_atTop F] with S hS
  have hsub : F ⊆ S := hS
  have hsum : (∑ i ∈ S, u i) ≤ ∑' i, u i :=
    hs.sum_le_tsum S (fun _ _ => sq_nonneg _)
  have htail : (∑ i ∈ S \ F, u i) ≤ ε := by
    linarith only [Finset.sum_sdiff (f := u) hsub, hsum, hF]
  change ‖∏ i ∈ S, genusFactor (ρ i) z‖ ≤ _
  rw [← Finset.prod_sdiff hsub, norm_mul]
  refine (mul_le_mul (genus_disk_bounds ρ (S \ F) hz).2 (genus_disk_bounds ρ F hz).1
    (norm_nonneg _) (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add, Real.exp_le_exp]
  change R ^ 2 / 2 * (∑ i ∈ S \ F, u i) + R * A ≤ ε * R ^ 2
  linarith only [hhead, mul_le_mul_of_nonneg_left htail (by positivity : 0 ≤ R ^ 2 / 2)]

end FrontierPrime.Expanded
