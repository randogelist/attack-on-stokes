import AttackOnTPC.RHTPC.Spine.LogWeight
import AttackOnTPC.RHTPC.Spine.RankTransform

/-!
The arithmetic predictor differs from the discrete logarithmic integral by
a bounded amount. One step of the logarithm dominates the whole block error.
-/

set_option autoImplicit false
noncomputable section

namespace AttackOnTPC.RHTPC

def logCount (m : ℕ) : ℝ := ∑ j ∈ Finset.Icc 2 m, (Real.log j)⁻¹

def logSignal (n : ℕ) : ℝ :=
  ∑ m ∈ Finset.Icc 2 n, (logCount m - (primeCount m : ℝ))

def sampleConstant : ℝ := 1 + (h 2)⁻¹

theorem sampleConstant_nonneg : 0 ≤ sampleConstant :=
  add_nonneg zero_le_one (inv_nonneg.mpr (h_nonneg 2))

theorem h_le_log {m : ℕ} (hm : 2 ≤ m) : h m ≤ Real.log m := by
  have ht := (logWeight_bounds (show 1 ≤ m by omega)
    (show m ≤ m^2 by nlinarith)).1
  rw [Nat.cast_pow, Real.log_pow, Nat.cast_two] at ht
  unfold h
  linarith only [ht]

theorem log_le_h_succ {m : ℕ} (hm : 2 ≤ m) :
    Real.log m ≤ h (m+1) := by
  have hs := (logWeight_step (show 1 ≤ m by omega)).1
  have he := (le_abs_self _).trans (h_log_error (m := m+1) (by omega))
  linarith only [hs, he]

private theorem count_succ (f : ℕ → ℝ) {m : ℕ} (hm : 2 ≤ m) :
    (∑ j ∈ Finset.Icc 2 (m+1), f j) = f (m+1) + ∑ j ∈ Finset.Icc 2 m, f j := by
  have hI : Finset.Icc 2 (m+1) = insert (m+1) (Finset.Icc 2 m) := by
    ext j
    simp only [Finset.mem_insert, Finset.mem_Icc]
    omega
  rw [hI, Finset.sum_insert (by simp)]

theorem logCount_le_C (m : ℕ) : logCount m ≤ C m := by
  unfold logCount C
  refine Finset.sum_le_sum fun j hj => ?_
  have h2 := (Finset.mem_Icc.mp hj).1
  exact inv_anti₀ (pred_h_bounds h2).1 (h_le_log h2)

theorem C_le_shifted_logCount {m : ℕ} (hm : 2 ≤ m) :
    C m + (Real.log m)⁻¹ ≤ (h 2)⁻¹ + logCount m := by
  induction m, hm using Nat.le_induction with
  | base => simp [C, logCount]
  | succ m hm ih =>
    have hp : 0 < Real.log m :=
      Real.log_pos (by exact_mod_cast (show 1 < m by omega))
    have hi := inv_anti₀ hp (log_le_h_succ hm)
    have hc : C (m+1) = (h (m+1))⁻¹ + C m :=
      count_succ (fun i => (h i)⁻¹) hm
    have hl : logCount (m+1) = (Real.log (m+1 : ℕ))⁻¹ + logCount m :=
      count_succ (fun i => (Real.log i)⁻¹) hm
    rw [hc, hl]
    linarith only [ih, hi]

theorem logCount_floor_error {m : ℕ} (hm : 2 ≤ m) :
    |logCount m - (⌊C m⌋₊ : ℝ)| ≤ sampleConstant := by
  have hC : 0 ≤ C m := by
    unfold C
    exact Finset.sum_nonneg fun j _ => inv_nonneg.mpr (h_nonneg j)
  have hl : 0 ≤ (Real.log m)⁻¹ :=
    inv_nonneg.mpr (Real.log_nonneg (by exact_mod_cast (show 1 ≤ m by omega)))
  unfold sampleConstant
  apply abs_le.mpr
  constructor
  · linarith only [Nat.floor_le hC, C_le_shifted_logCount hm, hl]
  · linarith only [logCount_le_C m, Nat.lt_floor_add_one (C m), inv_nonneg.mpr (h_nonneg 2)]

theorem sample_approx (n : ℕ) (_hn : 2 ≤ n) :
    |logSignal n - U n| ≤ sampleConstant * (n : ℝ) := by
  unfold logSignal U
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _m ∈ Finset.Icc 2 n, sampleConstant := by
      refine Finset.sum_le_sum fun m hm => ?_
      rw [show (logCount m - (primeCount m : ℝ)) - ((⌊C m⌋₊ : ℝ) - (primeCount m : ℝ)) =
        logCount m - (⌊C m⌋₊ : ℝ) by ring]
      exact logCount_floor_error (Finset.mem_Icc.mp hm).1
    _ ≤ sampleConstant * (n : ℝ) := by
      rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Icc, mul_comm sampleConstant]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by omega)) sampleConstant_nonneg

end AttackOnTPC.RHTPC
