import NaturalDensity

noncomputable section
namespace CollatzAV

theorem deficit_stable_after_one {n r : ℕ} (hr : orbit r n = 1) (k : ℕ) :
    deficit (r + k) n = deficit r n := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← Nat.add_assoc, deficit_succ, orbit_after_one hr k, valuation_one, ih]
    norm_num

theorem deficit_stable_of_ge {n r T : ℕ} (hr : orbit r n = 1) (hT : r ≤ T) :
    deficit T n = deficit r n := by
  have h := deficit_stable_after_one hr (T - r)
  simpa [Nat.add_sub_of_le hT] using h

theorem finite_uniform_termination (hC : CollatzConjecture) (X : ℕ) :
    ∃ R : ℕ, ∀ n : ℕ, 0 < n → n ≤ X → orbit R n = 1 := by
  induction X with
  | zero => exact ⟨0, by omega⟩
  | succ X ih =>
    obtain ⟨R, hR⟩ := ih
    obtain ⟨r, hr⟩ := (terminates_iff_ordinary (by omega : 0 < X + 1)).mpr (hC (X + 1) (by omega))
    refine ⟨R + r, fun n hn hnX => ?_⟩
    by_cases hle : n ≤ X
    · exact orbit_after_one (hR n hn hle) r
    · have heq : n = X + 1 := by omega
      subst n
      simpa [Nat.add_comm] using orbit_after_one hr R

theorem meanDeficit_stable {X R T : ℕ}
    (hR : ∀ n : ℕ, 0 < n → n ≤ X → orbit R n = 1) (hT : R ≤ T) :
    meanDeficit X T = meanDeficit X R := by
  unfold meanDeficit logMean
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  have hiX : i + 1 ≤ X := by simpa using Finset.mem_range.mp hi
  rw [deficit_stable_of_ge (hR (i + 1) (by omega) hiX) hT]

theorem COLLATZ_IMPLIES_VALUATION_CONTROL
    (hC : CollatzConjecture) : AveragedValuationControl := by
  intro ε hε N
  let X := N + 2
  obtain ⟨R, hR⟩ := finite_uniform_termination hC X
  let M : ℝ := |Real.log (X : ℝ)| + |meanDeficit X R|
  have hM : 0 ≤ M := add_nonneg (abs_nonneg _) (abs_nonneg _)
  have hq : 0 ≤ M / ε := div_nonneg hM hε.le
  obtain ⟨T, hT⟩ := exists_nat_gt (M / ε + (R : ℝ) + (N : ℝ) + 1)
  have hNR : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hRR : (0 : ℝ) ≤ R := Nat.cast_nonneg R
  have hRT' : (R : ℝ) < T := by linarith
  have hNT' : (N : ℝ) < T := by linarith
  have hRT : R ≤ T := (by exact_mod_cast hRT' : R < T).le
  have hNT : N ≤ T := (by exact_mod_cast hNT' : N < T).le
  have hTpos : 0 < T := (Nat.zero_le N).trans_lt (by exact_mod_cast hNT')
  have hMT : M ≤ ε * (T : ℝ) := by
    have hdiv : M / ε ≤ (T : ℝ) := by linarith
    have h := (div_le_iff₀ hε).mp hdiv
    nlinarith
  refine ⟨X, T, by omega, by omega, hNT, hTpos, ?_, ?_⟩
  · exact (le_abs_self _).trans ((le_add_of_nonneg_right (abs_nonneg _)).trans hMT)
  · rw [meanDeficit_stable hR hRT]
    exact (le_add_of_nonneg_left (abs_nonneg _)).trans hMT

theorem VALUATION_CONTROL_IFF_COLLATZ
    (hMazur : MazurNaturalDensityInput) :
    AveragedValuationControl ↔ CollatzConjecture :=
  ⟨FULL_CONDITIONAL_COLLATZ hMazur, COLLATZ_IMPLIES_VALUATION_CONTROL⟩

end CollatzAV
