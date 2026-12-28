import LogCounting

noncomputable section
namespace CollatzAV

/- External density premise: the logarithmic consequence of Mazur's
   positive lower natural density statement. It is NOT asserted here. -/
def MazurLogDensityInput : Prop :=
  (∃ n, Bad n) → ∃ δ : ℝ, 0 < δ ∧ ∃ X₀ : ℕ,
    ∀ X : ℕ, X₀ ≤ X → 0 < X → δ ≤ badLogMass X

/- Open arithmetic input, in a cofinal epsilon formulation. The deficit is
   signed; both signs of its harmonic average are controlled. -/
def AveragedValuationControl : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ N : ℕ, ∃ X T : ℕ,
    N ≤ X ∧ 2 ≤ X ∧ N ≤ T ∧ 0 < T ∧
    Real.log (X : ℝ) ≤ ε * (T : ℝ) ∧
    |meanDeficit X T| ≤ ε * (T : ℝ)

theorem CONDITIONAL_COLLATZ
    (hMazur : MazurLogDensityInput)
    (hV : AveragedValuationControl) : CollatzConjecture := by
  apply no_bad_iff_collatz.mp
  intro n hb
  obtain ⟨δ, hδ, X₀, hlower⟩ := hMazur ⟨n, hb⟩
  let ε : ℝ := kappa * δ / (2 * (1 + Real.log 2))
  have hden : 0 < 2 * (1 + Real.log (2 : ℝ)) := by linarith [log_two_pos]
  have hε : 0 < ε := div_pos (mul_pos kappa_pos hδ) hden
  obtain ⟨X, T, hX₀, hX2, _, hT, hlog, hmean⟩ := hV ε hε X₀
  have hX : 0 < X := by omega
  have hTR : (0 : ℝ) < T := by exact_mod_cast hT
  have hmass := hlower X hX₀ hX
  have hcount := VALUATION_COUNTING_BOUND hX T
  have hm : meanDeficit X T ≤ ε * (T : ℝ) := (le_abs_self _).trans hmean
  have hbound : kappa * (T : ℝ) * δ ≤ ε * (T : ℝ) * (1 + Real.log 2) := by
    calc
      kappa * (T : ℝ) * δ ≤ kappa * (T : ℝ) * badLogMass X :=
        mul_le_mul_of_nonneg_left hmass (le_of_lt (mul_pos kappa_pos hTR))
      _ ≤ Real.log (X : ℝ) + meanDeficit X T * Real.log 2 := hcount
      _ ≤ ε * (T : ℝ) + (ε * (T : ℝ)) * Real.log 2 :=
        add_le_add hlog (mul_le_mul_of_nonneg_right hm (le_of_lt log_two_pos))
      _ = ε * (T : ℝ) * (1 + Real.log 2) := by ring
  have heq : ε * (1 + Real.log 2) = kappa * δ / 2 := by
    dsimp [ε]
    field_simp
  have hbound' : kappa * (T : ℝ) * δ ≤ (kappa * δ / 2) * (T : ℝ) := by
    calc
      _ ≤ ε * (T : ℝ) * (1 + Real.log 2) := hbound
      _ = (ε * (1 + Real.log 2)) * (T : ℝ) := by ring
      _ = _ := by rw [heq]
  have hp : 0 < kappa * (T : ℝ) * δ := mul_pos (mul_pos kappa_pos hTR) hδ
  nlinarith

end CollatzAV
