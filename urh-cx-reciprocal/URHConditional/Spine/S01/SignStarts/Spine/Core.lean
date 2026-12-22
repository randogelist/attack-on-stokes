import URHConditional.Spine.S01.main
import Mathlib

/-!
Sign runs for the original arithmetic grid.
Uses the full S01 registry reduction.
The arithmetic row is truncated at the actual grid precision N.
-/
set_option autoImplicit false
noncomputable section

namespace URHConditional.S01Core.SignStarts

/-- The unrounded sample, summed at exactly the precision of the word. -/
def ideal (e : EulerData) (N i : ℕ) : ℝ :=
  (e.bias : ℝ) * (harmonic (6+i) : ℝ) + (e.pole : ℝ)/(5+(i : ℝ)) -
    ∑ r ∈ Finset.Icc 2 N, e.coeff r / (r : ℝ)^(6+i)

/-- The unregularized real form. The diagonal is restored in Diagonal.lean. -/
def formR {m : ℕ} (s : ℕ → ℝ) (w : Fin m → ℤ) : ℝ :=
  ∑ i : Fin m, ∑ j : Fin m, (w i : ℝ) *
    ((s i.val + s j.val) / (11 + (i.val : ℝ) + (j.val : ℝ))) * (w j : ℝ)

def H (i : ℕ) : ℝ := harmonic (6+i)
def poleRow (i : ℕ) : ℝ := 1 / (5+(i : ℝ))
def powerRow (r i : ℕ) : ℝ := 1 / (r : ℝ)^(6+i)

/-- Twice the moment integral in the paper. All form estimates use
the same normalization, so the factor two cancels. -/
def mass {m : ℕ} (w : Fin m → ℤ) : ℝ := formR (fun _ => 1) w

variable {m : ℕ}

theorem form_add (w : Fin m → ℤ) (f g : ℕ → ℝ) :
    formR (fun i => f i + g i) w = formR f w + formR g w := by
  unfold formR
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

theorem form_scale (w : Fin m → ℤ) (a : ℝ) (f : ℕ → ℝ) :
    formR (fun i => a * f i) w = a * formR f w := by
  unfold formR
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

theorem form_sum (w : Fin m → ℤ) (s : Finset ℕ) (f : ℕ → ℕ → ℝ) :
    formR (fun i => ∑ r ∈ s, f r i) w = ∑ r ∈ s, formR (f r) w := by
  induction s using Finset.induction_on with
  | empty => simp [formR]
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    rw [form_add w (f a) (fun i => ∑ r ∈ s, f r i), ih]

theorem form_ideal (e : EulerData) (N : ℕ) (w : Fin m → ℤ) :
    formR (ideal e N) w =
      (e.bias : ℝ) * formR H w + (e.pole : ℝ) * formR poleRow w -
        ∑ r ∈ Finset.Icc 2 N, e.coeff r * formR (powerRow r) w := by
  let f (r i : ℕ) := e.coeff r * powerRow r i
  have he : ideal e N = fun i =>
      ((e.bias : ℝ) * H i + (e.pole : ℝ) * poleRow i) +
        (-1 : ℝ) * (∑ r ∈ Finset.Icc 2 N, f r i) := by
    funext i
    simp only [ideal, H, poleRow, f, powerRow, div_eq_mul_inv, one_mul,
      neg_one_mul, sub_eq_add_neg]
  rw [he, form_add, form_add, form_scale, form_scale, form_scale, form_sum w _ f]
  have hs (r : ℕ) : formR (f r) w = e.coeff r * formR (powerRow r) w :=
    form_scale w (e.coeff r) (powerRow r)
  simp only [hs, neg_one_mul, sub_eq_add_neg]

end URHConditional.S01Core.SignStarts
end
