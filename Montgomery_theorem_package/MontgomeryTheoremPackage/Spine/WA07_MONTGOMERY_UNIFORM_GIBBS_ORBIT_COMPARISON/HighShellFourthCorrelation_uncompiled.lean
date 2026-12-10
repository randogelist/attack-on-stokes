import MontgomeryTheoremPackage.Spine.WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON.HighShellFourthMoment_uncompiled
import MontgomeryTheoremPackage.Spine.WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON.HighShellTupleFrontier_uncompiled

set_option autoImplicit false
noncomputable section

namespace MontgomeryTheoremPackage
namespace Spine
namespace WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON

/--
Independent-phase fourth moment of a real sine packet with coefficient-square
mass V.  The exact model is at most 3/4 V^2; this upper model is sufficient for
the WA07 receiver and avoids carrying an unnecessary negative diagonal
correction.
-/
def upperFourthWickModel (Y shell : ℕ) : ℝ :=
  (3 / 4 : ℝ) * (upperFourthCoefficientSquareMass Y shell) ^ 2

/-- Connected fourth discrepancy between the actual block and Wick model. -/
def upperFourthConnectedError (Y shell : ℕ) : ℝ :=
  upperShellFourthMoment Y shell - upperFourthWickModel Y shell

/--
Optimized research normal form for WA07-H.

Only an upper bound is required: negative connected fourth correlation is
favorable.  The order is fixed at four; the moving burden is entirely in the
window/shell uniformity and the logarithmic saving.
-/
def CriticalHighShellFourthConnectedLaw : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧
    ∃ N : ℕ, ∀ Y shell : ℕ,
      N ≤ Y →
      upperFourthActive Y shell →
      upperFourthConnectedError Y shell ≤
        C /
          ((1 + upperShellHeight Y shell) *
            (upperFourthLogWeight Y shell) ^ 5)

/--
Classical/theorem-port square-mass estimate needed to absorb the Wick model.
It follows from multiplicity-aware unit zero counting for the actual zeta
zeros and the reciprocal shell coefficients.
-/
def CriticalHighShellSquareMassLaw : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧
    ∃ N : ℕ, ∀ Y shell : ℕ,
      N ≤ Y →
      upperFourthActive Y shell →
      upperFourthCoefficientSquareMass Y shell ≤
        C * (upperFourthLogWeight Y shell) ^ 2 /
          (1 + upperShellHeight Y shell)

/--
Elementary growth fact needed after the square-mass estimate: the Wick model
is eventually dominated by the fixed-fourth logarithmic-saving budget.
-/
def CriticalHighShellWickAbsorption : Prop :=
  ∀ C : ℝ, 0 ≤ C →
    ∃ D : ℝ, 0 ≤ D ∧
      ∃ N : ℕ, ∀ Y shell : ℕ,
        N ≤ Y →
        upperFourthActive Y shell →
        (3 / 4 : ℝ) *
            (C * (upperFourthLogWeight Y shell) ^ 2 /
              (1 + upperShellHeight Y shell)) ^ 2
          ≤
        D /
          ((1 + upperShellHeight Y shell) *
            (upperFourthLogWeight Y shell) ^ 5)

/--
The connected-fourth law plus the classical square-mass/Wick absorption layer
is sufficient for the fixed fourth-moment leaf.
-/
theorem fourthConnected_to_fourthMoment
    (hConn : CriticalHighShellFourthConnectedLaw)
    (hSq : CriticalHighShellSquareMassLaw)
    (hAbs : CriticalHighShellWickAbsorption) :
    CriticalHighShellFourthMomentLaw := by
  obtain ⟨C₁, hC₁, N₁, hConn⟩ := hConn
  obtain ⟨C₂, hC₂, N₂, hSq⟩ := hSq
  obtain ⟨D, hD, N₃, hAbs⟩ := hAbs C₂ hC₂
  refine ⟨C₁ + D, add_nonneg hC₁ hD, max N₁ (max N₂ N₃), ?_⟩
  intro Y shell hY hActive
  have h1 := hConn Y shell ((le_max_left _ _).trans hY) hActive
  have h2 := hSq Y shell
    ((le_max_left N₂ N₃).trans ((le_max_right N₁ _).trans hY)) hActive
  have h3 := hAbs Y shell
    ((le_max_right N₂ N₃).trans ((le_max_right N₁ _).trans hY)) hActive
  unfold upperFourthConnectedError upperFourthWickModel at h1
  have hWick :
      upperFourthWickModel Y shell ≤
        D /
          ((1 + upperShellHeight Y shell) *
            (upperFourthLogWeight Y shell) ^ 5) := by
    unfold upperFourthWickModel
    have hsquare :
        (upperFourthCoefficientSquareMass Y shell) ^ 2 ≤
          (C₂ * (upperFourthLogWeight Y shell) ^ 2 /
            (1 + upperShellHeight Y shell)) ^ 2 := by
      exact pow_le_pow_left₀ (by positivity) h2 2
    exact (mul_le_mul_of_nonneg_left hsquare (by norm_num)).trans h3
  calc
    upperShellFourthMoment Y shell
      = upperFourthConnectedError Y shell +
          upperFourthWickModel Y shell := by
            unfold upperFourthConnectedError
            ring
    _ ≤
        C₁ /
            ((1 + upperShellHeight Y shell) *
              (upperFourthLogWeight Y shell) ^ 5) +
        D /
            ((1 + upperShellHeight Y shell) *
              (upperFourthLogWeight Y shell) ^ 5) :=
      add_le_add h1 hWick
    _ =
        (C₁ + D) /
          ((1 + upperShellHeight Y shell) *
            (upperFourthLogWeight Y shell) ^ 5) := by
      ring

end WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON
end Spine
end MontgomeryTheoremPackage
