import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.PrimeRadialHeatIsometry.Spine.Binomial

/-!
# Pairing one heat shell with a monomial atom

The gamma moment evaluates a pair of atoms. Expanding just the heat shell
leaves one nonnegative series. Vandermonde reduces its sum to the finitely
many binomial moments indexed by the degree of the other atom.
-/

set_option autoImplicit false
noncomputable section

namespace PrimeRadialHeatIsometry

open Secondgen.Admission.OddURH.RadialHeat MeasureTheory

private theorem gamma_two (m : ℕ) :
    (∫ t : ℝ in Set.Ioi 0, t ^ m * Real.exp (-(2 * t))) =
      (1 / 2) ^ (m + 1) * (m.factorial : ℝ) := by
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi
    (a := (m : ℝ) + 1) (r := 2) (by positivity) (by norm_num)
  simp only [add_sub_cancel_right, Real.rpow_natCast, Real.Gamma_nat_eq_factorial] at h
  rw [← Nat.cast_succ, Real.rpow_natCast] at h
  exact h

theorem atom_pair_integral (q j : ℕ) :
    (∫ t : ℝ in Set.Ioi 0, atom q t * atom j t / t) = overlap q j / 4 := by
  have hp : (2 : ℝ) ^ (q + j) * (1 / 2) ^ (q + j + 1 + 1) = 1 / 4 := by
    rw [pow_succ (1 / 2 : ℝ) (q + j + 1), pow_succ (1 / 2 : ℝ) (q + j),
      ← mul_assoc, ← mul_assoc, ← mul_pow]
    norm_num
  calc
    _ = ∫ t : ℝ in Set.Ioi 0,
        ((2 : ℝ) ^ (q + j) / (((q + 1).factorial : ℝ) * ((j + 1).factorial : ℝ))) *
          (t ^ (q + j + 1) * Real.exp (-(2 * t))) := by
      refine setIntegral_congr_fun measurableSet_Ioi ?_
      intro t ht
      have ht' : 0 < t := ht
      change atom q t * atom j t / t =
        ((2 : ℝ) ^ (q + j) / (((q + 1).factorial : ℝ) * ((j + 1).factorial : ℝ))) *
          (t ^ (q + j + 1) * Real.exp (-(2 * t)))
      apply (div_eq_iff ht'.ne').mpr
      unfold atom
      rw [div_mul_div_comm, show -(2 * t) = -t + -t by ring, Real.exp_add,
        pow_succ t (q + j), pow_add t q j, pow_add (2 : ℝ) q j]
      simp only [mul_pow]
      ring
    _ = ((2 : ℝ) ^ (q + j) * (1 / 2) ^ (q + j + 1 + 1)) * overlap q j := by
      rw [integral_const_mul, gamma_two]
      unfold overlap
      ring
    _ = overlap q j / 4 := by rw [hp]; ring

theorem atom_pair_integrable (q j : ℕ) :
    IntegrableOn (fun t : ℝ => atom q t * atom j t / t) (Set.Ioi 0) := by
  unfold IntegrableOn
  apply Integrable.of_integral_ne_zero
  rw [atom_pair_integral]
  unfold overlap
  have hfac (n : ℕ) : 0 < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
  exact (div_pos (div_pos (hfac (q + j + 1)) (mul_pos (hfac (q + 1)) (hfac (j + 1))))
    (by norm_num : (0 : ℝ) < 4)).ne'

private theorem pois_overlap (x : ℝ) (j N : ℕ) (hj : j ≤ N) :
    HasSum (fun q : ℕ => pois x q * overlap q j)
      (Real.exp x * ∑ k ∈ Finset.range (N + 1),
        (j.choose k : ℝ) * pois x k / ((k : ℝ) + 1)) := by
  have h := hasSum_sum
    (s := Finset.range (N + 1))
    (f := fun k q : ℕ => (pois x q * (q.choose k : ℝ)) *
      ((j.choose k : ℝ) / ((k : ℝ) + 1)))
    (a := fun k : ℕ => (pois x k * Real.exp x) * ((j.choose k : ℝ) / ((k : ℝ) + 1)))
    (fun k _ => (pois_choose x k).mul_right ((j.choose k : ℝ) / ((k : ℝ) + 1)))
  have he : Real.exp x * (∑ k ∈ Finset.range (N + 1),
        (j.choose k : ℝ) * pois x k / ((k : ℝ) + 1)) =
      ∑ k ∈ Finset.range (N + 1),
        (pois x k * Real.exp x) * ((j.choose k : ℝ) / ((k : ℝ) + 1)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  rw [he]
  refine h.congr_fun fun q => ?_
  rw [overlap_eq q j N hj, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

/-- An arbitrary truncation N ≥ j gives the exact answer for the mixed pairing. -/
theorem kernel_atom (j N : ℕ) (hj : j ≤ N) {y : ℝ} (hy : 0 ≤ y) :
    IntegrableOn (fun t => kernel t y * atom j t / t) (Set.Ioi 0) ∧
    4 * (∫ t : ℝ in Set.Ioi 0, kernel t y * atom j t / t) =
      Real.exp (-(y/2)) * ∑ k ∈ Finset.range (N + 1),
        (j.choose k : ℝ) * pois (y/2) k / ((k : ℝ) + 1) := by
  let F : ℕ → ℝ → ℝ := fun q t =>
    (Real.exp (-y) * pois (y/2) q) * (atom q t * atom j t / t)
  have hi : ∀ q, IntegrableOn (F q) (Set.Ioi 0) := by
    intro q
    exact Integrable.const_mul (atom_pair_integrable q j) (Real.exp (-y) * pois (y/2) q)
  have hn : ∀ q t, 0 < t → 0 ≤ F q t := by
    intro q t ht
    exact mul_nonneg (mul_nonneg (Real.exp_pos (-y)).le
      (pois_nonneg (by positivity : 0 ≤ y / 2) q))
      (div_nonneg (mul_nonneg (atom_nonneg q ht.le) (atom_nonneg j ht.le)) ht.le)
  have hs : HasSum (fun q => ∫ t : ℝ in Set.Ioi 0, F q t)
      ((Real.exp (-y) / 4) * (Real.exp (y/2) * ∑ k ∈ Finset.range (N + 1),
        (j.choose k : ℝ) * pois (y/2) k / ((k : ℝ) + 1))) := by
    refine ((pois_overlap (y/2) j N hj).mul_left (Real.exp (-y) / 4)).congr_fun fun q => ?_
    dsimp only [F]
    rw [integral_const_mul, atom_pair_integral]
    ring
  obtain ⟨hi', hs'⟩ := integrate_series (F := F) hi hn hs
  have heq : Set.EqOn (fun t => ∑' q, F q t)
      (fun t => kernel t y * atom j t / t) (Set.Ioi 0) := by
    intro t ht
    have ht' : 0 < t := ht
    have h := ((kernel_expansion hy ht').mul_left (Real.exp (-y))).mul_right (atom j t / t)
    calc
      (∑' q, F q t) =
          ∑' q, Real.exp (-y) * (pois (y/2) q * atom q t) * (atom j t / t) := by
        refine tsum_congr fun q => ?_
        dsimp only [F]
        ring
      _ = Real.exp (-y) * (Real.exp y * kernel t y) * (atom j t / t) := h.tsum_eq
      _ = kernel t y * atom j t / t := by
        rw [← mul_assoc (Real.exp (-y)), ← Real.exp_add, neg_add_cancel, Real.exp_zero,
          one_mul, mul_div_assoc]
  refine ⟨hi'.congr_fun heq measurableSet_Ioi, ?_⟩
  rw [← setIntegral_congr_fun measurableSet_Ioi heq, hs',
    show -(y/2) = -y + y/2 by ring, Real.exp_add]
  ring

#print axioms atom_pair_integral
#print axioms atom_pair_integrable
#print axioms kernel_atom

end PrimeRadialHeatIsometry

end
