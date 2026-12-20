import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHInfrastructure.main
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Completely split rational primes and finite first Riesz means

All indices are rational integers. The weight records the full field
degree on split primes, including exactly one logarithm per lift.
-/

set_option autoImplicit false
noncomputable section

namespace Secondgen.Admission.OddURH.SplitPNT

open scoped Classical

/-- A split rational prime contributes its degree-one lifts once. -/
def weight (d : ℕ) («split» : ℕ → Prop) (n : ℕ) : ℝ :=
  if n.Prime ∧ «split» n then (d : ℝ) * Real.log (n : ℝ) else 0

def theta (d : ℕ) («split» : ℕ → Prop) (x : ℝ) : ℝ :=
  ∑ n ∈ Finset.range (⌊x⌋₊ + 1), weight d «split» n

def riesz (v : ℕ → ℝ) (N : ℕ) : ℝ :=
  ∑ n ∈ Finset.range N, (1 - (n : ℝ) / (N : ℝ)) * v n

/-- An entry at n occurs exactly N-n times in the first N prefixes. -/
theorem prefix_total (v : ℕ → ℝ) (N : ℕ) :
    (∑ k ∈ Finset.range N, ∑ n ∈ Finset.range (k + 1), v n) =
      ∑ n ∈ Finset.range N, ((N : ℝ) - (n : ℝ)) * v n := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih]
    simp only [Finset.sum_range_succ]
    rw [← add_assoc, ← Finset.sum_add_distrib]
    refine congrArg₂ (fun a b : ℝ => a + b) ?_ ?_
    · refine Finset.sum_congr rfl ?_
      intro n _
      push_cast <;> ring
    · push_cast <;> ring

/-- The first Riesz mean is the real arithmetic mean of the prefixes.
The empty sum also gives the correct equality at N = 0. -/
theorem prefix_eq_riesz (v : ℕ → ℝ) (N : ℕ) :
    (∑ k ∈ Finset.range N, ∑ n ∈ Finset.range (k + 1), v n) / (N : ℝ) =
      ∑ n ∈ Finset.range N, (1 - (n : ℝ) / (N : ℝ)) * v n := by
  rw [prefix_total, Finset.sum_div]
  refine Finset.sum_congr rfl ?_
  intro n hn
  have hN : 0 < N := lt_of_le_of_lt (Nat.zero_le n) (Finset.mem_range.mp hn)
  have h : (N : ℝ) ≠ 0 := by positivity
  field_simp [h] <;> ring

end Secondgen.Admission.OddURH.SplitPNT

end
