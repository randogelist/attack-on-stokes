import ValuationConverse

noncomputable section
namespace CollatzAV

def meanValuation (X T : ℕ) : ℝ :=
  logMean X (fun n => (cumulativeValuation T n : ℝ))

theorem meanDeficit_add_meanValuation {X : ℕ} (hX : 0 < X) (T : ℕ) :
    meanDeficit X T + meanValuation X T = 2 * (T : ℝ) := by
  calc
    meanDeficit X T + meanValuation X T =
        logMean X (fun n => deficit T n + (cumulativeValuation T n : ℝ)) :=
      (logMean_add X (deficit T) (fun n => (cumulativeValuation T n : ℝ))).symm
    _ = logMean X (fun _ => 2 * (T : ℝ)) := by
      congr 1
      funext n
      unfold deficit
      ring
    _ = 2 * (T : ℝ) := logMean_const hX _

theorem MEAN_DEFICIT_VALUATION_IDENTITY {X : ℕ} (hX : 0 < X) (T : ℕ) :
    meanDeficit X T = 2 * (T : ℝ) - meanValuation X T := by
  linarith [meanDeficit_add_meanValuation hX T]

theorem meanDeficit_lower_budget {X : ℕ} (hX : 0 < X) (T : ℕ) :
    0 ≤ Real.log (X : ℝ) + meanDeficit X T * Real.log 2 := by
  have hnonneg : 0 ≤ kappa * (T : ℝ) * badLogMass X :=
    mul_nonneg (mul_nonneg kappa_pos.le (Nat.cast_nonneg T)) (badLogMass_nonneg X)
  exact hnonneg.trans (VALUATION_COUNTING_BOUND hX T)

theorem MEAN_DEFICIT_LOWER_BOUND {X : ℕ} (hX : 0 < X) (T : ℕ) :
    -Real.log (X : ℝ) / Real.log 2 ≤ meanDeficit X T := by
  apply (div_le_iff₀ log_two_pos).mpr
  linarith [meanDeficit_lower_budget hX T]

theorem MEAN_VALUATION_UPPER_BOUND {X : ℕ} (hX : 0 < X) (T : ℕ) :
    meanValuation X T ≤ 2 * (T : ℝ) + Real.log (X : ℝ) / Real.log 2 := by
  have hlower := MEAN_DEFICIT_LOWER_BOUND hX T
  rw [neg_div] at hlower
  linarith [MEAN_DEFICIT_VALUATION_IDENTITY hX T]

/- The same cofinal scales, with only an upper bound on the signed deficit. -/
def OneSidedValuationControl : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ N : ℕ, ∃ X T : ℕ,
    N ≤ X ∧ 2 ≤ X ∧ N ≤ T ∧ 0 < T ∧
    Real.log (X : ℝ) ≤ ε * (T : ℝ) ∧
    meanDeficit X T ≤ ε * (T : ℝ)

theorem valuation_control_implies_one_sided
    (hV : AveragedValuationControl) : OneSidedValuationControl := by
  intro ε hε N
  obtain ⟨X, T, hNX, hX2, hNT, hT, hlog, hmean⟩ := hV ε hε N
  exact ⟨X, T, hNX, hX2, hNT, hT, hlog, (le_abs_self _).trans hmean⟩

theorem ONE_SIDED_IMPLIES_VALUATION_CONTROL
    (hW : OneSidedValuationControl) : AveragedValuationControl := by
  intro ε hε N
  let η : ℝ := min ε (ε * Real.log 2)
  have hη : 0 < η := lt_min hε (mul_pos hε log_two_pos)
  have hηε : η ≤ ε := min_le_left _ _
  have hηlog : η ≤ ε * Real.log 2 := min_le_right _ _
  obtain ⟨X, T, hNX, hX2, hNT, hT, hlog, hmean⟩ := hW η hη N
  have hX : 0 < X := by omega
  have hTR : (0 : ℝ) ≤ T := Nat.cast_nonneg T
  have hupper : meanDeficit X T ≤ ε * (T : ℝ) :=
    hmean.trans (mul_le_mul_of_nonneg_right hηε hTR)
  have hlogε : Real.log (X : ℝ) ≤ ε * (T : ℝ) :=
    hlog.trans (mul_le_mul_of_nonneg_right hηε hTR)
  have hlogscaled : Real.log (X : ℝ) ≤ (ε * (T : ℝ)) * Real.log 2 := by
    calc
      Real.log (X : ℝ) ≤ η * (T : ℝ) := hlog
      _ ≤ (ε * Real.log 2) * (T : ℝ) :=
        mul_le_mul_of_nonneg_right hηlog hTR
      _ = (ε * (T : ℝ)) * Real.log 2 := by ring
  have hlowerMul : (-(ε * (T : ℝ))) * Real.log 2 ≤
      meanDeficit X T * Real.log 2 := by
    linarith [meanDeficit_lower_budget hX T]
  have hlower : -(ε * (T : ℝ)) ≤ meanDeficit X T :=
    le_of_mul_le_mul_right hlowerMul log_two_pos
  exact ⟨X, T, hNX, hX2, hNT, hT, hlogε, abs_le.mpr ⟨hlower, hupper⟩⟩

theorem ONE_SIDED_VALUATION_IFF :
    OneSidedValuationControl ↔ AveragedValuationControl :=
  ⟨ONE_SIDED_IMPLIES_VALUATION_CONTROL, valuation_control_implies_one_sided⟩

theorem FULL_ONE_SIDED_CONDITIONAL_COLLATZ
    (hMazur : MazurNaturalDensityInput)
    (hW : OneSidedValuationControl) : CollatzConjecture :=
  FULL_CONDITIONAL_COLLATZ hMazur (ONE_SIDED_IMPLIES_VALUATION_CONTROL hW)

end CollatzAV
