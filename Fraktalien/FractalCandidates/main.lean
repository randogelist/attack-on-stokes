import FractalCandidates.Spine.Endpoints

/-! Fraktalien · FRACTAL_CANDIDATES_B-TIER.txt · BX01 through BX09 -/
namespace FractalCandidates

/-- All nine results concern the same Dirichlet series, digit maps and sets. -/
theorem FRACTAL_CANDIDATES :
    ScaleResult ∧ AlphabetResult ∧ SumResult ∧ FatSpec ∧ IntervalResult ∧
    PlaneResult ∧ ProjectionResult ∧ ShadowResult ∧ LawSpec :=
  ⟨BX01, BX02, BX03, BX04, BX05, BX06, BX07, BX08, BX09⟩

end FractalCandidates
