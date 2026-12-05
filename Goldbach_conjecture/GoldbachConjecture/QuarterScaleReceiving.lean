import GoldbachConjecture.QuarterScaleArithmetic

set_option autoImplicit false
noncomputable section

open Filter

namespace GoldbachConjecture.QuarterScaleReceiving

open FiniteCore QuarterScaleArithmetic LanglandsAssembly

/-- Epsilon dominance using the actual real-power growth theorem in Mathlib.
This receiving result introduces no new project axiom. -/
theorem quarterScaleMargin_of_error
    {F H : ℕ → ℝ} (hE : QuarterScaleError F H)
    (hM : QuarterScaleMargin H) : QuarterScaleMargin F := by
  obtain ⟨η, hη, c, hc, X, hX⟩ := hM
  have hε : 0 < η / 2 := by linarith
  obtain ⟨C, hC, Y, hY⟩ := hE (η / 2) hε
  have hh : 0 < c / 2 := by linarith
  have hgrowth : Tendsto (fun n : ℕ => (n : ℝ) ^ (η / 2)) atTop atTop :=
    (tendsto_rpow_atTop hε).comp tendsto_natCast_atTop_atTop
  have hlarge : ∀ᶠ n : ℕ in atTop, C / (c / 2) ≤ (n : ℝ) ^ (η / 2) :=
    (tendsto_atTop.1 hgrowth) (C / (c / 2))
  obtain ⟨Z, hZ⟩ := eventually_atTop.1 hlarge
  refine ⟨η, hη, c / 2, hh, max X (max Y Z), ?_⟩
  intro N h4 he hN
  have hNX : X ≤ N := (le_max_left X (max Y Z)).trans hN
  have hNY : Y ≤ N := (le_max_left Y Z).trans
    ((le_max_right X (max Y Z)).trans hN)
  have hNZ : Z ≤ N := (le_max_right Y Z).trans
    ((le_max_right X (max Y Z)).trans hN)
  have hNpos : 0 < (N : ℝ) := by
    exact_mod_cast (show 0 < N by omega)
  have hdom : C ≤ (c / 2) * (N : ℝ) ^ (η / 2) := by
    have h := (div_le_iff₀ hh).mp (hZ N hNZ)
    simpa only [mul_comm] using h
  have hsplit : (N : ℝ) ^ ((3 : ℝ) / 4 + η) =
      (N : ℝ) ^ ((3 : ℝ) / 4 + η / 2) * (N : ℝ) ^ (η / 2) := by
    rw [← Real.rpow_add hNpos]
    congr 1 <;> ring
  have hsmall : C * (N : ℝ) ^ ((3 : ℝ) / 4 + η / 2) ≤
      (c / 2) * (N : ℝ) ^ ((3 : ℝ) / 4 + η) := by
    calc
      _ ≤ ((c / 2) * (N : ℝ) ^ (η / 2)) *
          (N : ℝ) ^ ((3 : ℝ) / 4 + η / 2) :=
        mul_le_mul_of_nonneg_right hdom (Real.rpow_pos_of_pos hNpos _).le
      _ = _ := by rw [hsplit]; ring
  have herr := (abs_le.mp (hY N h4 he hNY)).1
  have hmargin := hX N h4 he hNX
  linarith

/-- Carry the major-arc error to the actual total count using exact splitting. -/
theorem totalError_of_majorArc
    (hSplit : BinaryFourierSplit) (hMajor : QuarterScaleMajorArcEstimate) :
    QuarterScaleError weightedCount predictedTotal := by
  intro ε hε
  obtain ⟨C, hC, X, hX⟩ := hMajor ε hε
  refine ⟨C, hC, X, ?_⟩
  intro N h4 he hN
  have hEq : weightedCount N - predictedTotal N =
      majorContribution N - mainTerm N := by
    unfold predictedTotal
    rw [hSplit N h4 he]
    ring
  rw [hEq]
  exact hX N h4 he hN

/-- Quantitative closure, preserving the positive exponent margin. -/
theorem weightedMargin_of_majorArc_and_minorMargin
    (hSplit : BinaryFourierSplit) (hMajor : QuarterScaleMajorArcEstimate)
    (hMinor : GOLDBACH_QUARTER_SCALE_MINOR_ARC_MARGIN) :
    QuarterScaleMargin weightedCount :=
  quarterScaleMargin_of_error (totalError_of_majorArc hSplit hMajor) hMinor

theorem eventualGoldbach_of_weightedMargin
    (h : QuarterScaleMargin weightedCount) : EventualStrongGoldbach := by
  obtain ⟨η, _, c, hc, X, hX⟩ := h
  refine ⟨X, ?_⟩
  intro N h4 he hN
  have hNpos : 0 < (N : ℝ) := by
    exact_mod_cast (show 0 < N by omega)
  have hpos : 0 < c * (N : ℝ) ^ ((3 : ℝ) / 4 + η) :=
    mul_pos hc (Real.rpow_pos_of_pos hNpos _)
  exact pair_of_weightedCount_pos (hpos.trans_le (hX N h4 he hN))

/-- All imported mathematical inputs are explicit arguments here. -/
theorem EVENTUAL_STRONG_GOLDBACH_OF_MAJOR_ARC_AND_MARGIN
    (hSplit : BinaryFourierSplit) (hMajor : QuarterScaleMajorArcEstimate)
    (hMinor : GOLDBACH_QUARTER_SCALE_MINOR_ARC_MARGIN) :
    EventualStrongGoldbach :=
  eventualGoldbach_of_weightedMargin
    (weightedMargin_of_majorArc_and_minorMargin hSplit hMajor hMinor)

/-- Fully parameterized Universal RH route; no project axiom admitted here. -/
theorem EVENTUAL_STRONG_GOLDBACH_OF_UNIVERSAL_RH_AND_INPUTS
    {U : UniversalCompletedLFamily} (hcover : DirichletCoverage U)
    (hRH : UNIVERSAL_RH_PLUS U)
    (hSplit : BinaryFourierSplit)
    (hAnalytic : PoissonLelong.PrimitiveDirichletGRH → QuarterScaleMajorArcEstimate)
    (hMinor : GOLDBACH_QUARTER_SCALE_MINOR_ARC_MARGIN) :
    EventualStrongGoldbach :=
  EVENTUAL_STRONG_GOLDBACH_OF_MAJOR_ARC_AND_MARGIN
    hSplit (hAnalytic (primitiveGRH_of_universal hcover hRH)) hMinor

end GoldbachConjecture.QuarterScaleReceiving
