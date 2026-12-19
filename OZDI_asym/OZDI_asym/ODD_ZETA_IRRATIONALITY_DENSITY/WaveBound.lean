import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.SineRows
import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.DyadicSites
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Tactic.Positivity

/-!
# Uniform relative bounds for cosine perturbations

The first Dirichlet site bounds each centered value from below. One
coefficient of the exponential series controls the perturbation above.
-/

noncomputable section

namespace Secondgen.Admission.Anchored

open OZDIAsym.OddDensity

theorem first_site_le_centered (j : ℕ) :
    1 / (2 : ℝ) ^ (2 * j + 3) ≤ centered j := by
  simpa only [Nat.cast_zero, zero_add] using
    le_hasSum (centered_sites j) 0 (fun _ _ => by positivity)

theorem wave_bound_exp (u : ℝ) (j : ℕ) :
    |wave u j| ≤ 2 * Real.exp (2 * |u|) * centered j := by
  have h := Real.pow_div_factorial_le_exp (2 * |u|)
    (by positivity : 0 ≤ 2 * |u|) (2 * j + 2)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (first_site_le_centered j)
    (by positivity : 0 ≤ 2 * Real.exp (2 * |u|)))
  rw [← mul_div_assoc, mul_one]
  apply (le_div_iff₀ (by positivity : 0 < (2 : ℝ) ^ (2 * j + 3))).mpr
  calc
    _ = 2 * ((2 * |u|) ^ (2 * j + 2) / ((2 * j + 2).factorial : ℝ)) := by
      simp only [wave, abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
        abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (2 * j + 2).factorial)]
      rw [show 2 * j + 3 = 2 * j + 2 + 1 by omega,
        pow_succ (2 : ℝ) (2 * j + 2), mul_pow (2 : ℝ) |u|]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h (by norm_num)

theorem wave_bound (u : ℝ) :
    ∃ B : ℝ, 0 < B ∧ ∀ j : ℕ, |wave u j| ≤ B * centered j :=
  ⟨2 * Real.exp (2 * |u|), by positivity, wave_bound_exp u⟩

/-- A single neighborhood of the origin works at every index. -/
theorem relative_bound {w v : ℕ → ℝ}
    (hw : ∃ B : ℝ, 0 < B ∧ ∀ j, |w j| ≤ B * centered j)
    (hv : ∃ B : ℝ, 0 < B ∧ ∀ j, |v j| ≤ B * centered j)
    {ε : ℝ} (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ c t : ℝ, |c| < δ → |t| < δ →
      ∀ j, |c * w j + t * v j| < ε * centered j := by
  obtain ⟨A, hA, ha⟩ := hw
  obtain ⟨B, hB, hb⟩ := hv
  have hab := add_pos hA hB
  refine ⟨ε / (A + B), div_pos he hab, ?_⟩
  intro c t hc ht j
  have hj : 0 < centered j :=
    lt_of_lt_of_le (by positivity : 0 < 1 / (2 : ℝ) ^ (2 * j + 3)) (first_site_le_centered j)
  calc
    _ ≤ |c * w j| + |t * v j| := abs_add_le _ _
    _ ≤ |c| * (A * centered j) + |t| * (B * centered j) := by
      rw [abs_mul, abs_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left (ha j) (abs_nonneg c))
        (mul_le_mul_of_nonneg_left (hb j) (abs_nonneg t))
    _ < ε / (A + B) * (A * centered j) + ε / (A + B) * (B * centered j) :=
      add_lt_add (mul_lt_mul_of_pos_right hc (mul_pos hA hj))
        (mul_lt_mul_of_pos_right ht (mul_pos hB hj))
    _ = ε * centered j := by
      rw [← mul_add, ← add_mul, ← mul_assoc, div_mul_cancel₀ _ hab.ne']

#print axioms wave_bound
#print axioms relative_bound

end Secondgen.Admission.Anchored

end
