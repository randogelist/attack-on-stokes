import OZDI_asym.DensityOne.WeightedRolle
import OZDI_asym.DensityOne.PartialBound

/-!
# Real projections of the jet samples

The GP feature includes the derivative sign. At a positive prime the
common factor p⁻³ is independent of both grid coordinates.
-/

noncomputable section

namespace Secondgen.Admission.OZDIAsym.DensityOne

def projected (t : ℕ) (u : ℂ → ℝ) (a : Index → ℂ) (j : Index) : ℝ :=
  if j.2 ≤ t then (-1 : ℝ) ^ j.2 * u (a j) else 0

private theorem jet_prime_exp (p : Nat.Primes) (k m : ℕ) :
    jetAF (k, m) p.val =
      ((((p.val : ℝ) ^ 3)⁻¹ * ((-1 : ℝ) ^ m * Real.log p.val ^ m *
        Real.exp (-(2 * (k : ℝ)) * Real.log p.val)) : ℝ) : ℂ) := by
  have hp : 0 < (p.val : ℝ) := Nat.cast_pos.mpr p.property.pos
  have hcast : ((2 * k : ℕ) : ℝ) = 2 * (k : ℝ) := by simp
  rw [neg_mul, Real.exp_neg, ← hcast, Real.exp_nat_mul, Real.exp_log hp]
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero p.property.ne_zero
  rw [hn, jetAF_succ]
  simp only [GP.weight, GP.feature, Nat.cast_succ, div_eq_mul_inv, one_mul]
  rw [neg_eq_neg_one_mul (Real.log ((n : ℝ) + 1)), mul_pow]

/-- The real and imaginary parts are handled by the same real grid. -/
theorem jet_projection (t : ℕ) (a : Index → ℂ) (p : Nat.Primes) (u : ℂ → ℝ)
    (hu : u = Complex.re ∨ u = Complex.im) :
    expGrid t (projected t u a) (Real.log p.val) =
      (p.val : ℝ) ^ 3 * u (∑ j ∈ grid t, a j * jetAF j p.val) := by
  have hsum (f : Index → ℂ) : u (∑ j ∈ grid t, f j) = ∑ j ∈ grid t, u (f j) := by
    rcases hu with rfl | rfl
    · rw [Complex.re_sum]
    · rw [Complex.im_sum]
  have hmul (z : ℂ) (r : ℝ) : u (z * (r : ℂ)) = u z * r := by
    rcases hu with rfl | rfl
    · rw [Complex.re_mul_ofReal]
    · rw [Complex.im_mul_ofReal]
  have hp : 0 < (p.val : ℝ) := Nat.cast_pos.mpr p.property.pos
  have hc : (p.val : ℝ) ^ 3 * ((p.val : ℝ) ^ 3)⁻¹ = 1 :=
    mul_inv_cancel₀ (pow_ne_zero _ hp.ne')
  rw [hsum (fun j => a j * jetAF j p.val), Finset.mul_sum, grid,
    Finset.sum_product, expGrid]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun m hm => ?_
  have hmt : m ≤ t := Nat.le_of_lt_succ (Finset.mem_range.mp hm)
  simp only [projected, if_pos hmt, jet_prime_exp, hmul]
  calc
    _ = ((p.val : ℝ) ^ 3 * ((p.val : ℝ) ^ 3)⁻¹) *
        ((-1 : ℝ) ^ m * u (a (k, m)) * Real.log p.val ^ m *
          Real.exp (-(2 * (k : ℝ)) * Real.log p.val)) := by rw [hc, one_mul]
    _ = _ := by ring

end Secondgen.Admission.OZDIAsym.DensityOne

end
