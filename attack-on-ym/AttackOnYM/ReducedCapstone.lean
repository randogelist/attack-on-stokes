import AttackOnYM.Axioms
import AttackOnYM.NSEFourierman
import AttackOnYM.EscapeReadout

/-! Reduced conditional capstone. Only the chosen NSE obstruction is a
new custom axiom; the actual YM/GP admission and physical persistence
remain unproved explicit arguments. Prepared, uncompiled source. -/
set_option autoImplicit false

namespace AttackOnYM
universe u v
variable {H : Type u} [NormedAddCommGroup H]
  [InnerProductSpace ℝ H] [CompleteSpace H]
  {Y : YMTransfer H} {X : Type v} [MeasurableSpace X]

noncomputable def selectedObstructedDatum : ObstructedDatum :=
  Classical.choice obstructed_datum_from_axiom

noncomputable def selectedFouriermanWitness : FouriermanWitness selectedObstructedDatum :=
  Classical.choice (NSE_FOURIERMAN_DIVERGENCE_NATIVE selectedObstructedDatum)

theorem NSE_YM_GAP_COLLAPSE_OF_SELECTED_WITNESS
    (M : YMMarkovInterface Y X)
    (d : ObstructedDatum) (W : FouriermanWitness d)
    (A : GPEventAdmission W M) (hP : A.NormalizedPersistence) :
    Y.MassGapObstruction :=
  A.gap_collapse_of_normalized A.escapeReadout_of_jointLaw hP

theorem NSE_YM_REDUCED_GAP_COLLAPSE_of_obstruction
    (M : YMMarkovInterface Y X)
    (hNSE : ¬ NSE_B_T3)
    (gpAdmission : ∀ (d : ObstructedDatum) (W : FouriermanWitness d),
      GPEventAdmission W M)
    (hPersistence : ∀ (d : ObstructedDatum) (W : FouriermanWitness d),
      (gpAdmission d W).NormalizedPersistence) :
    Y.MassGapObstruction := by
  obtain ⟨d⟩ := obstructed_datum_of_not_NSE_B_T3 hNSE
  obtain ⟨W⟩ := NSE_FOURIERMAN_DIVERGENCE_NATIVE d
  exact NSE_YM_GAP_COLLAPSE_OF_SELECTED_WITNESS M d W
    (gpAdmission d W) (hPersistence d W)

/-- Only the single datum and horizon selected by the authorized axiom
need actual GP admission and persistence; no universal admission
over all obstructed data is imposed. -/
theorem NSE_YM_REDUCED_GAP_COLLAPSE
    (M : YMMarkovInterface Y X)
    (A : GPEventAdmission selectedFouriermanWitness M)
    (hPersistence : A.NormalizedPersistence) :
    Y.MassGapObstruction :=
  NSE_YM_GAP_COLLAPSE_OF_SELECTED_WITNESS M
    selectedObstructedDatum selectedFouriermanWitness A hPersistence

end AttackOnYM
