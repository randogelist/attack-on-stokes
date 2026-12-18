import PreLean.Spine.Admission.PFunctional
import PreLean.Spine.Arithmetic.GPFiniteGram
import Mathlib.Algebra.Order.Field.Basic

/-!
The atoms are numbered from zero in GPFiniteGram. Atom n corresponds to the
positive integer n + 1 in the Dirichlet series, including its initial term.
-/
noncomputable section

namespace Secondgen.Admission

def point (n : ℕ) : ℝ := 1 / (((n : ℝ) + 1) ^ 2)

def beta (I : Finset Index) (p : Poly) (n : ℕ) : ℂ :=
  ∑ i ∈ I, gradient p i * ((Secondgen.GP.weight n * Secondgen.GP.feature i.1 i.2 n : ℝ) : ℂ)

def shiftedJet (r : ℕ) (i : Index) : ℂ := zetaJet (i.1 + r, i.2)

theorem point_mem (n : ℕ) : point n ∈ Set.Icc (0 : ℝ) 1 := by
  have h : (1 : ℝ) ≤ (n : ℝ) + 1 := le_add_of_nonneg_left (Nat.cast_nonneg n)
  constructor
  · unfold point
    positivity
  · unfold point
    simpa only [one_div_one] using one_div_le_one_div_of_le zero_lt_one (one_le_pow₀ (n := 2) h)

theorem point_strictAnti : StrictAnti point := by
  intro i j hij
  unfold point
  exact one_div_lt_one_div_of_lt (by positivity)
    (pow_lt_pow_left₀ (add_lt_add_of_lt_of_le (Nat.cast_lt.mpr hij) le_rfl) (by positivity) (by decide))

end Secondgen.Admission
