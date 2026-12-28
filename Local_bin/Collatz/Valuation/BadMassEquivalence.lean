import OneSidedValuation

noncomputable section
namespace CollatzAV

/- Cofinal smallness is the epsilon formulation of lower logarithmic
   density zero. It does not assert a limit along every cutoff. -/
def BadLogMassCofinalZero : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ N : ℕ, ∃ X : ℕ,
    N ≤ X ∧ 2 ≤ X ∧ badLogMass X ≤ ε

/- Only starts which actually terminate are synchronized below the cutoff.
   There is no assumption that every positive integer terminates. -/
theorem FINITE_GOOD_PREFIX_TERMINATION (X : ℕ) :
    ∃ R : ℕ, ∀ n : ℕ, 0 < n → n ≤ X → Terminates n → orbit R n = 1 := by
  classical
  induction X with
  | zero => exact ⟨0, by omega⟩
  | succ X ih =>
    obtain ⟨R, hR⟩ := ih
    by_cases hterm : Terminates (X + 1)
    · obtain ⟨r, hr⟩ := hterm
      refine ⟨R + r, fun n hn hnX ht => ?_⟩
      by_cases hle : n ≤ X
      · exact orbit_after_one (hR n hn hle ht) r
      · have heq : n = X + 1 := by omega
        subst n
        simpa [Nat.add_comm] using orbit_after_one hr R
    · refine ⟨R, fun n hn hnX ht => ?_⟩
      by_cases hle : n ≤ X
      · exact hR n hn hle ht
      · have heq : n = X + 1 := by omega
        subst n
        exact (hterm ht).elim

theorem deficit_le_two_mul (T n : ℕ) : deficit T n ≤ 2 * (T : ℝ) := by
  unfold deficit
  have h : 0 ≤ (cumulativeValuation T n : ℝ) := Nat.cast_nonneg _
  linarith

theorem deficit_upper_from_bad_indicator {X R T n : ℕ}
    (hR : ∀ n : ℕ, 0 < n → n ≤ X → Terminates n → orbit R n = 1)
    (hRT : R ≤ T) (hn : 0 < n) (hnX : n ≤ X) :
    deficit T n ≤ |deficit R n| + (2 * (T : ℝ)) * badIndicator n := by
  classical
  by_cases hb : Bad n
  · have hi : badIndicator n = 1 := by simp [badIndicator, hb]
    rw [hi, mul_one]
    have h := deficit_le_two_mul T n
    linarith [abs_nonneg (deficit R n)]
  · have ht : Terminates n := by
      by_contra hnot
      exact hb ⟨hn, hnot⟩
    have hi : badIndicator n = 0 := by simp [badIndicator, hb]
    rw [hi, mul_zero, add_zero, deficit_stable_of_ge (hR n hn hnX ht) hRT]
    exact le_abs_self _

theorem MEAN_DEFICIT_UPPER_FROM_BAD_MASS {X : ℕ} (hX : 0 < X) :
    ∃ R : ℕ, ∃ K : ℝ, 0 ≤ K ∧ ∀ T : ℕ, R ≤ T →
      meanDeficit X T ≤ K + (2 * (T : ℝ)) * badLogMass X := by
  obtain ⟨R, hR⟩ := FINITE_GOOD_PREFIX_TERMINATION X
  let K : ℝ := logMean X (fun n => |deficit R n|)
  have hK : 0 ≤ K := by
    have h := logMean_mono (X := X) (f := fun _ => 0)
      (g := fun n => |deficit R n|) (fun n _ _ => abs_nonneg (deficit R n))
    simpa only [logMean_const hX] using h
  refine ⟨R, K, hK, fun T hRT => ?_⟩
  have h := logMean_mono (X := X) (f := deficit T)
    (g := fun n => |deficit R n| + (2 * (T : ℝ)) * badIndicator n)
    (fun n hn hnX => deficit_upper_from_bad_indicator hR hRT hn hnX)
  simpa only [logMean_add, logMean_mul_left, meanDeficit, badLogMass, K] using h

theorem BAD_LOG_MASS_ZERO_IMPLIES_ONE_SIDED
    (hB : BadLogMassCofinalZero) : OneSidedValuationControl := by
  intro ε hε N
  obtain ⟨X, hNX, hX2, hmass⟩ := hB (ε / 4) (by positivity) N
  have hX : 0 < X := by omega
  obtain ⟨R, K, _hK, hbound⟩ := MEAN_DEFICIT_UPPER_FROM_BAD_MASS hX
  let η : ℝ := ε / 2
  have hη : 0 < η := by dsimp [η]; positivity
  let A : ℝ := |Real.log (X : ℝ)| + |K|
  have hA : 0 ≤ A := add_nonneg (abs_nonneg _) (abs_nonneg _)
  have hq : 0 ≤ A / η := div_nonneg hA hη.le
  obtain ⟨T, hT⟩ := exists_nat_gt (A / η + (R : ℝ) + (N : ℝ) + 1)
  have hRN : (0 : ℝ) ≤ R := Nat.cast_nonneg R
  have hNN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hRT' : (R : ℝ) < T := by linarith
  have hNT' : (N : ℝ) < T := by linarith
  have hRT : R ≤ T := (by exact_mod_cast hRT' : R < T).le
  have hNT : N ≤ T := (by exact_mod_cast hNT' : N < T).le
  have hTpos : 0 < T := (Nat.zero_le N).trans_lt (by exact_mod_cast hNT')
  have hTR : (0 : ℝ) ≤ T := Nat.cast_nonneg T
  have hεT : 0 ≤ ε * (T : ℝ) := mul_nonneg hε.le hTR
  have hAT : A ≤ η * (T : ℝ) := by
    have hdiv : A / η ≤ (T : ℝ) := by linarith
    have h := (div_le_iff₀ hη).mp hdiv
    nlinarith
  have hlogA : Real.log (X : ℝ) ≤ A :=
    (le_abs_self _).trans (le_add_of_nonneg_right (abs_nonneg K))
  have hKA : K ≤ A :=
    (le_abs_self K).trans (le_add_of_nonneg_left (abs_nonneg (Real.log (X : ℝ))))
  have hKT : K ≤ (ε / 2) * (T : ℝ) := hKA.trans hAT
  have hlogT : Real.log (X : ℝ) ≤ ε * (T : ℝ) := by
    have h := hlogA.trans hAT
    dsimp [η] at h
    nlinarith
  have hmassT := mul_le_mul_of_nonneg_left hmass
    (show (0 : ℝ) ≤ 2 * (T : ℝ) by positivity)
  have hmean : meanDeficit X T ≤ ε * (T : ℝ) := by
    have h := hbound T hRT
    nlinarith
  exact ⟨X, T, hNX, hX2, hNT, hTpos, hlogT, hmean⟩

theorem ONE_SIDED_IMPLIES_BAD_LOG_MASS_ZERO
    (hW : OneSidedValuationControl) : BadLogMassCofinalZero := by
  intro ε hε N
  let η : ℝ := kappa * ε / (1 + Real.log 2)
  have hden : 0 < 1 + Real.log (2 : ℝ) := by linarith [log_two_pos]
  have hη : 0 < η := div_pos (mul_pos kappa_pos hε) hden
  obtain ⟨X, T, hNX, hX2, _hNT, hT, hlog, hmean⟩ := hW η hη N
  have hX : 0 < X := by omega
  have hTR : (0 : ℝ) < T := by exact_mod_cast hT
  have heq : η * (1 + Real.log 2) = kappa * ε := by
    dsimp [η]
    exact div_mul_cancel₀ _ (ne_of_gt hden)
  have hbound : kappa * (T : ℝ) * badLogMass X ≤ kappa * (T : ℝ) * ε := by
    calc
      kappa * (T : ℝ) * badLogMass X ≤
          Real.log (X : ℝ) + meanDeficit X T * Real.log 2 :=
        VALUATION_COUNTING_BOUND hX T
      _ ≤ η * (T : ℝ) + (η * (T : ℝ)) * Real.log 2 :=
        add_le_add hlog (mul_le_mul_of_nonneg_right hmean log_two_pos.le)
      _ = (η * (1 + Real.log 2)) * (T : ℝ) := by ring
      _ = kappa * (T : ℝ) * ε := by rw [heq]; ring
  exact ⟨X, hNX, hX2, le_of_mul_le_mul_left hbound (mul_pos kappa_pos hTR)⟩

theorem VALUATION_CONTROL_IFF_BAD_LOG_MASS_ZERO :
    AveragedValuationControl ↔ BadLogMassCofinalZero := by
  constructor
  · intro hV
    exact ONE_SIDED_IMPLIES_BAD_LOG_MASS_ZERO (valuation_control_implies_one_sided hV)
  · intro hB
    exact ONE_SIDED_IMPLIES_VALUATION_CONTROL (BAD_LOG_MASS_ZERO_IMPLIES_ONE_SIDED hB)

theorem BAD_LOG_MASS_ZERO_IFF_COLLATZ
    (hMazur : MazurNaturalDensityInput) :
    BadLogMassCofinalZero ↔ CollatzConjecture :=
  (VALUATION_CONTROL_IFF_BAD_LOG_MASS_ZERO).symm.trans (VALUATION_CONTROL_IFF_COLLATZ hMazur)

end CollatzAV
