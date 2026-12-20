import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.LeftRight
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Four-dimensional Green shells, §100.3

The exterior radial derivative times the area of a three-sphere is one.
The last result tests a finite signed superposition against radial test
functions, in divergence form, with no restriction on the signs or on
repeated radii. All integrals here are one-dimensional.
-/

set_option autoImplicit false
noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace Secondgen.Admission.OddURH.RadialHeat

/-- Potential of a uniform shell of total mass one, zero inside. -/
def shell (R r : ℝ) : ℝ :=
  if R < r then (1 - R ^ 2 / r ^ 2) / (4 * Real.pi ^ 2 * R ^ 2) else 0

def flux (f : ℝ → ℝ) (r : ℝ) : ℝ :=
  2 * Real.pi ^ 2 * r ^ 3 * deriv f r

/-- The radial coordinate formula for the positive-sign Laplacian at r > 0. -/
def laplace4 (f : ℝ → ℝ) (r : ℝ) : ℝ :=
  deriv (deriv f) r + (3 / r) * deriv f r

variable {R r : ℝ}

theorem shell_inside (hr : r ≤ R) : shell R r = 0 := by
  rw [shell, if_neg (not_lt.mpr hr)]

theorem shell_outside (hR : 0 < R) (hr : R ≤ r) :
    shell R r = (1 - R ^ 2 / r ^ 2) / (4 * Real.pi ^ 2 * R ^ 2) := by
  rcases hr.eq_or_lt with rfl | h
  · rw [shell_inside le_rfl, div_self (pow_ne_zero 2 hR.ne'), sub_self, zero_div]
  · rw [shell, if_pos h]

private theorem exterior_deriv (hR : 0 < R) (hr : 0 < r) :
    HasDerivAt (fun x : ℝ => (1 - R ^ 2 / x ^ 2) / (4 * Real.pi ^ 2 * R ^ 2))
      (1 / (2 * Real.pi ^ 2 * r ^ 3)) r := by
  have hd := (hasDerivAt_const r (R ^ 2)).fun_div (hasDerivAt_pow 2 r)
    (pow_ne_zero 2 hr.ne')
  apply ((hd.const_sub 1).div_const (4 * Real.pi ^ 2 * R ^ 2)).congr_deriv
  norm_num
  field_simp [Real.pi_ne_zero, hR.ne', hr.ne'] <;> ring

theorem shell_deriv_left (R : ℝ) : HasDerivWithinAt (shell R) 0 (Iic R) R := by
  apply (hasDerivAt_const R (0 : ℝ)).hasDerivWithinAt.congr_of_mem
  · exact fun _ hx => shell_inside hx
  · exact mem_Iic.mpr (le_refl R)

theorem shell_deriv_right (hR : 0 < R) :
    HasDerivWithinAt (shell R) (1 / (2 * Real.pi ^ 2 * R ^ 3)) (Ici R) R := by
  apply (exterior_deriv hR hR).hasDerivWithinAt.congr_of_mem
  · exact fun _ hx => shell_outside hR hx
  · exact mem_Ici.mpr (le_refl R)

theorem shell_deriv_interior (hr : r < R) : HasDerivAt (shell R) 0 r := by
  apply (hasDerivAt_const r (0 : ℝ)).congr_of_eventuallyEq
  filter_upwards [gt_mem_nhds hr] with x hx
  exact shell_inside (le_of_lt (show x < R from hx))

theorem shell_deriv_exterior (hR : 0 < R) (hr : R < r) :
    HasDerivAt (shell R) (1 / (2 * Real.pi ^ 2 * r ^ 3)) r := by
  apply (exterior_deriv hR (hR.trans hr)).congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds hr] with x hx
  exact shell_outside hR (le_of_lt (show R < x from hx))

theorem shell_continuous (hR : 0 < R) : Continuous (shell R) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  rcases lt_trichotomy x R with h | rfl | h
  · exact (shell_deriv_interior h).continuousAt
  · exact continuousAt_iff_continuous_left_right.mpr
      ⟨(shell_deriv_left _).continuousWithinAt, (shell_deriv_right hR).continuousWithinAt⟩
  · exact (shell_deriv_exterior hR h).continuousAt

theorem shell_flux_interior (hr : r < R) : flux (shell R) r = 0 := by
  rw [flux, (shell_deriv_interior hr).deriv, mul_zero]

theorem shell_flux_exterior (hR : 0 < R) (hr : R < r) : flux (shell R) r = 1 := by
  rw [flux, (shell_deriv_exterior hR hr).deriv, one_div]
  exact mul_inv_cancel₀ (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 Real.pi_ne_zero))
    (pow_ne_zero 3 (hR.trans hr).ne'))

private theorem exterior_second (hR : 0 < R) (hr : R < r) :
    HasDerivAt (deriv (shell R)) (-3 / (2 * Real.pi ^ 2 * r ^ 4)) r := by
  have h := hR.trans hr
  have hd := (hasDerivAt_pow 3 r).const_mul (2 * Real.pi ^ 2)
  have hn : 2 * Real.pi ^ 2 * r ^ 3 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 Real.pi_ne_zero)) (pow_ne_zero 3 h.ne')
  have hf : HasDerivAt (fun x : ℝ => 1 / (2 * Real.pi ^ 2 * x ^ 3))
      (-3 / (2 * Real.pi ^ 2 * r ^ 4)) r := by
    apply ((hasDerivAt_const r (1 : ℝ)).fun_div hd hn).congr_deriv
    norm_num
    field_simp [Real.pi_ne_zero, h.ne'] <;> ring
  apply hf.congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds hr] with x hx
  exact (shell_deriv_exterior hR hx).deriv

theorem shell_harmonic (hR : 0 < R) (hr : 0 < r) (hne : r ≠ R) :
    laplace4 (shell R) r = 0 := by
  rcases lt_or_gt_of_ne hne with h | h
  · have hd : HasDerivAt (deriv (shell R)) 0 r := by
      apply (hasDerivAt_const r (0 : ℝ)).congr_of_eventuallyEq
      filter_upwards [gt_mem_nhds h] with x hx
      exact (shell_deriv_interior (show x < R from hx)).deriv
    rw [laplace4, hd.deriv, (shell_deriv_interior h).deriv, mul_zero, add_zero]
  · rw [laplace4, (exterior_second hR h).deriv, (shell_deriv_exterior hR h).deriv]
    field_simp [Real.pi_ne_zero, hr.ne'] <;> ring

/-- Test the jump in the radial flux. The endpoint term is retained explicitly. -/
theorem shell_integral {B : ℝ} (hR : 0 < R) (hRB : R ≤ B)
    (φ : ℝ → ℝ) (hd : Differentiable ℝ φ) (hc : Continuous (deriv φ)) :
    IntervalIntegrable (fun r => flux (shell R) r * deriv φ r) volume 0 B ∧
    (∫ r in (0 : ℝ)..B, flux (shell R) r * deriv φ r) = φ B - φ R := by
  let f := fun r => flux (shell R) r * deriv φ r
  have hl : EqOn f (fun _ => 0) (uIoo 0 R) := by
    rw [uIoo_of_le hR.le]
    intro x hx
    exact (congrArg (fun y => y * deriv φ x) (shell_flux_interior hx.2)).trans (zero_mul _)
  have hu : EqOn f (deriv φ) (uIoo R B) := by
    rw [uIoo_of_le hRB]
    intro x hx
    exact (congrArg (fun y => y * deriv φ x) (shell_flux_exterior hR hx.1)).trans (one_mul _)
  have hi : IntervalIntegrable f volume 0 R :=
    (intervalIntegrable_congr_uIoo hl).mpr intervalIntegrable_const
  have ht : IntervalIntegrable (deriv φ) volume R B := hc.intervalIntegrable R B
  have hj : IntervalIntegrable f volume R B :=
    (intervalIntegrable_congr_uIoo hu).mpr ht
  refine ⟨hi.trans hj, ?_⟩
  change (∫ r in (0 : ℝ)..B, f r) = _
  rw [← intervalIntegral.integral_add_adjacent_intervals hi hj,
    intervalIntegral.integral_congr_uIoo hl, intervalIntegral.integral_zero,
    zero_add, intervalIntegral.integral_congr_uIoo hu]
  exact intervalIntegral.integral_deriv_eq_sub (fun x _ => hd x) ht

private theorem off_radii {ι : Type*} (s : Finset ι) (ρ : ι → ℝ) :
    ∀ᵐ r : ℝ, ∀ i ∈ s, r ≠ ρ i := by
  classical
  induction s using Finset.induction_on with
  | empty => exact Eventually.of_forall (by simp)
  | insert i s _ ih =>
    filter_upwards [(volume : Measure ℝ).ae_ne (ρ i), ih] with x hx hs
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl | hj'
    · exact hx
    · exact hs j hj'

/-- The weak radial Green identity for a finite sum of signed shells.
Only the values at the prescribed radii survive. -/
theorem shellSum_weak {ι : Type*} (s : Finset ι) (c R : ι → ℝ) {B : ℝ}
    (hR : ∀ i ∈ s, 0 < R i ∧ R i ≤ B)
    (φ : ℝ → ℝ) (hd : Differentiable ℝ φ) (hc : Continuous (deriv φ)) (hB : φ B = 0) :
    -(∫ r in (0 : ℝ)..B, flux (fun x => ∑ i ∈ s, c i * shell (R i) x) r * deriv φ r) =
      ∑ i ∈ s, c i * φ (R i) := by
  let F : ι → ℝ → ℝ := fun i r => c i * (flux (shell (R i)) r * deriv φ r)
  have hF : ∀ i ∈ s, IntervalIntegrable (F i) volume 0 B := by
    intro i hi
    exact (shell_integral (hR i hi).1 (hR i hi).2 φ hd hc).1.const_mul (c i)
  have heq : (∫ r in (0 : ℝ)..B,
      flux (fun x => ∑ i ∈ s, c i * shell (R i) x) r * deriv φ r) =
      ∫ r in (0 : ℝ)..B, ∑ i ∈ s, F i r := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [off_radii s R] with x hx _
    have hs : ∀ i ∈ s, HasDerivAt (shell (R i)) (deriv (shell (R i)) x) x := by
      intro i hi
      apply DifferentiableAt.hasDerivAt
      rcases lt_or_gt_of_ne (hx i hi) with h | h
      · exact (shell_deriv_interior h).differentiableAt
      · exact (shell_deriv_exterior (hR i hi).1 h).differentiableAt
    have dsum := HasDerivAt.fun_sum
      (A := fun i y => c i * shell (R i) y)
      (A' := fun i => c i * deriv (shell (R i)) x)
      (u := s) (x := x) (fun i hi => (hs i hi).const_mul (c i))
    rw [flux, dsum.deriv, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    dsimp [F, flux]
    ring
  rw [heq, intervalIntegral.integral_finsetSum hF, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i hi => ?_
  unfold F
  rw [intervalIntegral.integral_const_mul,
    (shell_integral (hR i hi).1 (hR i hi).2 φ hd hc).2, hB]
  ring

#print axioms shell_continuous
#print axioms shell_harmonic
#print axioms shell_flux_exterior
#print axioms shellSum_weak

end Secondgen.Admission.OddURH.RadialHeat

end
