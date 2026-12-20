import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHRadialHeat.Spine.Oscillator
import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.PrimeRadialHeatIsometry.Spine.KernelAtom

/-!
# BX-01. The Laguerre moment of one heat shell

The kernel-atom integrals have a finite binomial transform. Its alternating
inverse isolates the coefficient of index n. This proof uses neither a basis
theorem nor an interchange of two infinite sums.
-/

set_option autoImplicit false
noncomputable section

namespace PrimeRadialHeatIsometry

open Secondgen.Admission.OddURH.RadialHeat MeasureTheory

private def lagWeight (n j : ℕ) : ℝ :=
  ((n : ℝ) + 1) * ((-1 : ℝ) ^ j * (n.choose j : ℝ))

private theorem lagWeight_eq (n j : ℕ) :
    lagWeight n j =
      (-1 : ℝ) ^ j * ((n + 1).choose (j + 1) : ℝ) * ((j : ℝ) + 1) := by
  have h := congrArg (fun m : ℕ => (m : ℝ)) (Nat.add_one_mul_choose_eq n j)
  simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_one] at h
  unfold lagWeight
  rw [mul_left_comm, h, mul_assoc]

/-- After splitting the range at k, the remaining alternating sum is
the binomial expansion of zero to the power n-k. -/
private theorem signed_column (n k : ℕ) (hk : k ≤ n) :
    (∑ j ∈ Finset.range (n + 1),
      (-1 : ℝ) ^ j * (n.choose j : ℝ) * (j.choose k : ℝ)) =
      ((-1 : ℝ) ^ k * (n.choose k : ℝ)) * (0 : ℝ) ^ (n - k) := by
  let f := fun j : ℕ => (-1 : ℝ) ^ j * (n.choose j : ℝ) * (j.choose k : ℝ)
  have hlo : (∑ j ∈ Finset.range k, f j) = 0 := by
    refine Finset.sum_eq_zero fun j hj => ?_
    simp only [f, Nat.choose_eq_zero_of_lt (Finset.mem_range.mp hj), Nat.cast_zero, mul_zero]
  have hbin : (∑ i ∈ Finset.range (n - k + 1),
      (-1 : ℝ) ^ i * ((n - k).choose i : ℝ)) = (0 : ℝ) ^ (n - k) := by
    simpa only [one_pow, mul_one, neg_add_cancel] using (add_pow (-1 : ℝ) 1 (n - k)).symm
  change (∑ j ∈ Finset.range (n + 1), f j) = _
  rw [show n + 1 = k + (n - k + 1) by omega, Finset.sum_range_add, hlo, zero_add,
    ← hbin, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h := congrArg (fun m : ℕ => (m : ℝ))
    (Nat.choose_mul (n := n) (show k ≤ k + i by omega))
  simp only [Nat.cast_mul, show k + i - k = i by omega] at h
  unfold f
  rw [pow_add, mul_assoc ((-1 : ℝ) ^ k * (-1 : ℝ) ^ i), h]
  ring

/-- Finite inversion with the two factors j+1 and k+1 retained in the
normalizations of the atom and its integral respectively. -/
private theorem recover_column (n : ℕ) (g : ℕ → ℝ) :
    (∑ j ∈ Finset.range (n + 1), lagWeight n j *
      ∑ k ∈ Finset.range (n + 1), (j.choose k : ℝ) * g k / ((k : ℝ) + 1)) =
      (-1 : ℝ) ^ n * g n := by
  calc
    _ = ∑ k ∈ Finset.range (n + 1), (((n : ℝ) + 1) * g k / ((k : ℝ) + 1)) *
        ∑ j ∈ Finset.range (n + 1),
          (-1 : ℝ) ^ j * (n.choose j : ℝ) * (j.choose k : ℝ) := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => ?_
      unfold lagWeight
      ring
    _ = _ := by
      rw [Finset.sum_eq_single n]
      · rw [signed_column n n le_rfl, Nat.sub_self, pow_zero, Nat.choose_self, Nat.cast_one]
        have hn : (n : ℝ) + 1 ≠ 0 := by positivity
        field_simp [hn] <;> ring
      · intro k hk hkn
        have hle : k ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
        have hpos : 0 < n - k := Nat.sub_pos_of_lt (lt_of_le_of_ne hle hkn)
        rw [signed_column n k hle, zero_pow hpos.ne', mul_zero, mul_zero]
      · exact fun hn => False.elim (hn (Finset.mem_range.mpr (Nat.lt_succ_self n)))

private theorem shell_expansion (n : ℕ) (y : ℝ) :
    Set.EqOn (fun t => ∑ j ∈ Finset.range (n + 1),
      lagWeight n j * (kernel t y * atom j t / t))
      (fun t => kernel t y * Real.exp (-t) * laguerreOne n (2 * t)) (Set.Ioi 0) := by
  intro t ht
  have ht0 : t ≠ 0 := (show 0 < t from ht).ne'
  change (∑ j ∈ Finset.range (n + 1), lagWeight n j * (kernel t y * atom j t / t)) =
    kernel t y * Real.exp (-t) * laguerreOne n (2 * t)
  unfold laguerreOne
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hj : (j : ℝ) + 1 ≠ 0 := by positivity
  have hf : (j.factorial : ℝ) ≠ 0 :=
    (Nat.cast_pos.mpr (Nat.factorial_pos j) : (0 : ℝ) < _).ne'
  rw [lagWeight_eq, atom, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  field_simp [ht0, hj, hf] <;> ring

/-- The order-one Laguerre moment at the scale 2t, including the shell y = 0. -/
theorem shell_moment (n : ℕ) {y : ℝ} (hy : 0 ≤ y) :
    IntegrableOn (fun t => kernel t y * Real.exp (-t) * laguerreOne n (2 * t)) (Set.Ioi 0) ∧
    (∫ t : ℝ in Set.Ioi 0, kernel t y * Real.exp (-t) * laguerreOne n (2 * t)) =
      Real.exp (-(y / 2)) * (-(y / 2)) ^ n / (4 * (n.factorial : ℝ)) := by
  let F : ℕ → ℝ → ℝ := fun j t => lagWeight n j * (kernel t y * atom j t / t)
  have hF : ∀ j ∈ Finset.range (n + 1),
      Integrable (F j) (volume.restrict (Set.Ioi (0 : ℝ))) := by
    intro j hj
    have hle := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
    exact Integrable.const_mul (kernel_atom j n hle hy).1 (lagWeight n j)
  have hs : IntegrableOn (fun t => ∑ j ∈ Finset.range (n + 1), F j t) (Set.Ioi 0) :=
    integrable_finsetSum (Finset.range (n + 1)) hF
  refine ⟨hs.congr_fun (shell_expansion n y) measurableSet_Ioi, ?_⟩
  have h4 : 4 * (∫ t : ℝ in Set.Ioi 0,
      kernel t y * Real.exp (-t) * laguerreOne n (2 * t)) =
      Real.exp (-(y / 2)) * ((-1 : ℝ) ^ n * pois (y / 2) n) := by
    rw [← setIntegral_congr_fun measurableSet_Ioi (shell_expansion n y)]
    change 4 * (∫ t : ℝ in Set.Ioi 0, ∑ j ∈ Finset.range (n + 1), F j t) = _
    rw [integral_finsetSum (Finset.range (n + 1)) hF, ← recover_column n (pois (y / 2)),
      Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hle := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
    unfold F
    rw [integral_const_mul, mul_left_comm (4 : ℝ) (lagWeight n j),
      (kernel_atom j n hle hy).2, mul_left_comm]
  calc
    _ = Real.exp (-(y / 2)) * ((-1 : ℝ) ^ n * pois (y / 2) n) / 4 := by
      rw [← h4]
      ring
    _ = _ := by
      have hn : (-(y / 2)) ^ n = (-1 : ℝ) ^ n * (y / 2) ^ n := by
        rw [← mul_pow, neg_one_mul]
      rw [hn, pois]
      ring

#print axioms shell_moment

end PrimeRadialHeatIsometry

end
