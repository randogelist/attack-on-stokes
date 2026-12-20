import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
For positive masses we only need one positive weighted reading.
Sum the first two moments over ordered pairs of sample indices.
No distinctness, separation or rational independence of phases is required.
-/

set_option autoImplicit false
noncomputable section

namespace Secondgen.Admission.OddURH.RadialHeat

variable {b : ℕ}

def wave (a θ : Fin b → ℝ) (n : ℕ) : ℝ :=
  ∑ i, a i * Real.cos ((n : ℝ) * θ i)

namespace Moment

def grid (s : Finset ℕ) (f : ℕ → ℕ → ℝ) : ℝ := ∑ q ∈ s, ∑ r ∈ s, f q r

theorem grid_add (s : Finset ℕ) (f g : ℕ → ℕ → ℝ) :
    grid s (fun q r => f q r + g q r) = grid s f + grid s g := by
  simp only [grid, Finset.sum_add_distrib]

theorem grid_scale (s : Finset ℕ) (c : ℝ) (f : ℕ → ℕ → ℝ) :
    grid s (fun q r => c * f q r) = c * grid s f := by
  simp only [grid, Finset.mul_sum]

theorem grid_sum (s : Finset ℕ) (f : Fin b → ℕ → ℕ → ℝ) :
    grid s (fun q r => ∑ i, f i q r) = ∑ i, grid s (f i) := by
  unfold grid
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [Finset.sum_comm]

def phase (x : ℕ → ℝ) (q r : ℕ) : ℝ := Real.cos (x q - x r)

theorem phase_nonneg (s : Finset ℕ) (x : ℕ → ℝ) : 0 ≤ grid s (phase x) := by
  have he : grid s (phase x) = (∑ q ∈ s, Real.cos (x q)) ^ 2 +
      (∑ q ∈ s, Real.sin (x q)) ^ 2 := by
    simp only [grid, phase, Real.cos_sub, Finset.sum_add_distrib, sq, Finset.sum_mul_sum]
  rw [he]
  exact add_nonneg (sq_nonneg _) (sq_nonneg _)

def cross (x y : ℕ → ℝ) (q r : ℕ) : ℝ := phase x q r * phase y q r

theorem cross_formula (s : Finset ℕ) (x y : ℕ → ℝ) :
    2 * grid s (cross x y) = grid s (phase (x - y)) + grid s (phase (x + y)) := by
  rw [← grid_scale, ← grid_add]
  apply congrArg (grid s)
  funext q r
  simp only [cross, phase, Pi.sub_apply, Pi.add_apply]
  rw [← mul_assoc, Real.two_mul_cos_mul_cos]
  ring_nf

theorem cross_nonneg (s : Finset ℕ) (x y : ℕ → ℝ) : 0 ≤ grid s (cross x y) := by
  linarith only [cross_formula s x y, phase_nonneg s (x-y), phase_nonneg s (x+y)]

theorem cross_self (s : Finset ℕ) (x : ℕ → ℝ) :
    (s.card : ℝ) ^ 2 / 2 ≤ grid s (cross x x) := by
  have h := cross_formula s x x
  have h0 : grid s (phase 0) = (s.card : ℝ) ^ 2 := by
    simp [grid, phase, sq]
  rw [sub_self, h0] at h
  linarith only [h, phase_nonneg s (x+x)]

def corr (a : Fin b → ℝ) (x : Fin b → ℕ → ℝ) (q r : ℕ) : ℝ :=
  ∑ i, a i * phase (x i) q r

theorem first (s : Finset ℕ) (a : Fin b → ℝ) (ha : ∀ i, 0 ≤ a i)
    (x : Fin b → ℕ → ℝ) : 0 ≤ grid s (corr a x) := by
  unfold corr
  rw [grid_sum s (fun i q r => a i * phase (x i) q r)]
  refine Finset.sum_nonneg fun i _ => ?_
  rw [grid_scale]
  exact mul_nonneg (ha i) (phase_nonneg s _)

theorem second (s : Finset ℕ) (a : Fin b → ℝ) (ha : ∀ i, 0 ≤ a i)
    (x : Fin b → ℕ → ℝ) :
    (s.card : ℝ)^2 / 2 * (∑ i, a i ^ 2) ≤ grid s (fun q r => corr a x q r ^ 2) := by
  have hex : (fun q r => corr a x q r ^ 2) =
      fun q r => ∑ i, ∑ j, (a i * a j) * cross (x i) (x j) q r := by
    funext q r
    rw [sq, corr, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    unfold cross
    ring
  rw [hex, grid_sum s (fun i q r => ∑ j, (a i * a j) * cross (x i) (x j) q r),
    Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [grid_sum s (fun j q r => (a i * a j) * cross (x i) (x j) q r)]
  have hnn : ∀ j ∈ (Finset.univ : Finset (Fin b)),
      0 ≤ grid s (fun q r => (a i * a j) * cross (x i) (x j) q r) := by
    intro j _
    rw [grid_scale]
    exact mul_nonneg (mul_nonneg (ha i) (ha j)) (cross_nonneg s _ _)
  refine le_trans ?_ (Finset.single_le_sum hnn (Finset.mem_univ i))
  rw [grid_scale, ← sq, mul_comm (a i ^ 2)]
  exact mul_le_mul_of_nonneg_right (cross_self s _) (sq_nonneg _)

theorem lower (s : Finset ℕ) (a : Fin b → ℝ) (ha : ∀ i, 0 ≤ a i)
    (x : Fin b → ℕ → ℝ) :
    (s.card : ℝ)^2 / 2 * (∑ i, a i ^ 2) ≤
      grid s (fun q r => corr a x q r ^ 2 + (∑ i, a i) * corr a x q r) := by
  rw [grid_add, grid_scale]
  exact (second s a ha x).trans (le_add_of_nonneg_right
    (mul_nonneg (Finset.sum_nonneg fun i _ => ha i) (first s a ha x)))

theorem upper (s : Finset ℕ) (a : Fin b → ℝ) (ha : ∀ i, 0 ≤ a i)
    (x : Fin b → ℕ → ℝ) (δ : ℝ) (hδ : 0 ≤ δ)
    (hoff : ∀ q ∈ s, ∀ r ∈ s, q ≠ r → corr a x q r ≤ δ) :
    grid s (fun q r => corr a x q r ^ 2 + (∑ i, a i) * corr a x q r) ≤
      (s.card : ℝ) * (2 * (∑ i, a i)^2) + (s.card : ℝ)^2 * (2 * (∑ i, a i) * δ) := by
  let A := ∑ i, a i
  have hA : 0 ≤ A := Finset.sum_nonneg fun i _ => ha i
  calc
    _ ≤ ∑ q ∈ s, ∑ r ∈ s, ((if q = r then 2 * A^2 else 0) + 2 * A * δ) := by
      refine Finset.sum_le_sum fun q hq => Finset.sum_le_sum fun r hr => ?_
      change corr a x q r ^ 2 + A * corr a x q r ≤ _
      by_cases he : q = r
      · subst r
        have hd : corr a x q q = A := by simp [corr, phase, A]
        rw [hd, if_pos rfl]
        nlinarith only [mul_nonneg hA hδ]
      rw [if_neg he, zero_add]
      have hmin : -A ≤ corr a x q r := by
        unfold A corr
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_le_sum fun i _ => ?_
        simpa only [mul_neg_one, phase] using mul_le_mul_of_nonneg_left
          (Real.neg_one_le_cos (x i q - x i r)) (ha i)
      have hmax : corr a x q r ≤ A := by
        refine Finset.sum_le_sum fun i _ => ?_
        exact mul_le_of_le_one_right (ha i) (Real.cos_le_one _)
      have hd := hoff q hq r hr he
      nlinarith only [mul_nonneg (sub_nonneg.mpr hd) (show 0 ≤ corr a x q r + A by
        linarith only [hmin]), mul_le_mul_of_nonneg_left hmax hδ]
    _ = ∑ _q ∈ s, (2 * A^2 + (s.card : ℝ) * (2 * A * δ)) := by
      refine Finset.sum_congr rfl fun q hq => ?_
      rw [Finset.sum_add_distrib, Finset.sum_ite_eq, if_pos hq, Finset.sum_const, nsmul_eq_mul]
    _ = _ := by
      rw [Finset.sum_const, nsmul_eq_mul]
      unfold A
      ring

end Moment
end Secondgen.Admission.OddURH.RadialHeat

end
