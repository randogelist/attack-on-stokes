import Frontdoor

/-!
# Stable native import link for FRONTDOOR

This module is the Lean equivalent of a symbolic link. Downstream modules may
import `NativeImports.Frontdoor` without depending on the internal
`Frontdoor.*` proof-spine layout.

The aliases below delegate directly to the already assembled native endpoint.
They do not restate or duplicate its proof.
-/

noncomputable section

namespace NumberTheory.NativeImports

abbrev FrontdoorStatement (b : ℕ) : Prop :=
  NumberTheory.Frontdoor.Statement b

abbrev FrontdoorFamily (b : ℕ) (s : ℝ) : Set ℝ :=
  NumberTheory.Frontdoor.H b s

abbrev FrontdoorBinaryFamily (b : ℕ) : Set ℝ :=
  NumberTheory.Frontdoor.T b

abbrev FrontdoorFullFamily (b : ℕ) : Set ℝ :=
  NumberTheory.Frontdoor.Hfull b

abbrev FrontdoorAnchor (b : ℕ) : ℝ :=
  NumberTheory.Frontdoor.alpha b

/-- Stable project import endpoint for the full FRONTDOOR theorem. -/
theorem FRONTDOOR (b : ℕ) (hb : 2 ≤ b) : FrontdoorStatement b :=
  NumberTheory.Frontdoor.frontdoor_native b hb

/-- Stable project import endpoint for positive finite critical measure. -/
theorem FRONTDOOR_CRITICAL_MEASURE
    (b : ℕ) (hb : 2 ≤ b) (s : ℝ) (hs : 0 < s) (ht : s < 1) :
    0 < MeasureTheory.Measure.hausdorffMeasure s (FrontdoorFamily b s) ∧
      MeasureTheory.Measure.hausdorffMeasure s (FrontdoorFamily b s) < ⊤ :=
  NumberTheory.Frontdoor.native_hausdorffMeasure_critical b hb s hs ht

end NumberTheory.NativeImports
