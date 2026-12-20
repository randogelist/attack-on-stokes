import New.Endgame.PrimeError

/-!
# Four-dimensional radial Green weights at the compact arithmetic boundary

With a = r², the negative radial Laplacian is -4(aF)''. The unit flux
solution outside the shell y is (1/y - 1/a)⁺. Below the shell it vanishes.
The compact proof stores this difference with a common scale A.
Use the two branches directly, so no regularity statement or limit is needed.
-/

namespace RHRed.Radial
open ArithmeticFunction DirichletCharacter Complex Finset Filter MeasureTheory Nat Real vonMangoldt

/-- Inside the cutoff the scale cancels from the difference of reciprocal radii squared. -/
private theorem inside {A z y : ℝ} (hA : 0 < A) (hy : 0 < y) (hyz : y ≤ z) (c : ℝ) :
    c / y - c / y * y / z = c * (A / y - A / z)⁺ / A := by
  have scale (t : ℝ) : A / t / A = 1 / t := by
    rw [div_right_comm, div_self hA.ne']
  have hs : A / z ≤ A / y := div_le_div_of_nonneg_left hA.le hy hyz
  rw [div_mul_cancel₀ _ hy.ne', posPart_def, sup_eq_left.mpr (sub_nonneg.mpr hs),
    mul_div_assoc, sub_div, scale, scale, mul_sub, ← mul_div_assoc, ← mul_div_assoc, mul_one]

variable (d : ℕ) [Fact d.Prime] (M : ℕ)
variable [NeZero M] {d M}

/-- The exact statement used in Data.remainder_eq, for every permitted scale. -/
theorem primeError_eq_sum (A : ℕ) {z : ℝ} (u : 0 < z) (h : z ≤ A) :
    primeError d M z = ∑ ν ∈ Icc 1 A, lambdaClass d M ν * (A / ν - A / z)⁺ / A -
      z.log / φ M - re (logDerivMean d M 1) := by
  have hA := u.trans_le h
  have hcut : Icc 1 ⌊z⌋₊ ⊆ Icc 1 A := by
    intro ν hv
    obtain ⟨hl, hu⟩ := Finset.mem_Icc.mp hv
    exact Finset.mem_Icc.mpr ⟨hl, Nat.cast_le.mp (((Nat.le_floor_iff u.le).mp hu).trans h)⟩
  rw [primeError]
  refine congrArg (fun t : ℝ => t - z.log / φ M - re (logDerivMean d M 1)) ?_
  simp only [lambdaSum, pow_zero, pow_one, mul_one, div_one, sum_div, ← sum_sub_distrib]
  refine Eq.trans ?_ (Finset.sum_subset hcut ?_)
  · refine Finset.sum_congr rfl fun ν hv => ?_
    obtain ⟨hl, hu⟩ := Finset.mem_Icc.mp hv
    exact inside hA (Nat.cast_pos.mpr hl) ((Nat.le_floor_iff u.le).mp hu) _
  · intro ν hv hn
    have hν : ¬ ν ≤ ⌊z⌋₊ := fun he => hn (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hv).1, he⟩)
    have hlt : z < ν := lt_of_not_ge (fun he => hν (Nat.le_floor he))
    have hs : (A:ℝ) / ν ≤ A / z := div_le_div_of_nonneg_left hA.le u hlt.le
    rw [posPart_def, sup_eq_right.mpr (sub_nonpos.mpr hs), mul_zero, zero_div]

end RHRed.Radial
