import MontgomeryTheoremPackage.Spine.WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON.FaceFiniteScaleLI_uncompiled

set_option autoImplicit false
noncomputable section

open Filter
open scoped Topology BigOperators

namespace MontgomeryTheoremPackage
namespace Spine
namespace WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON

/--
A coefficient-cutoff schedule whose Fourier entropy fits inside one fixed
critical-time slack.

The entropy term is N(H) log(2Q(H)+1), the logarithm of the crude number of
Fourier modes in an N(H)-dimensional product trigonometric localizer.
-/
structure FaceKroneckerSchedule (slack : ℕ) where
  cutoff : ℕ → ℕ
  cutoff_cofinal : Tendsto cutoff atTop atTop
  /--
  Effective localized Kronecker theorems require the relation cutoff to
  dominate the phase-accuracy parameter times a logarithmic dimension factor.
  Requiring Q/log(2+N) -> infinity leaves room to choose accuracy -> infinity.
  -/
  cutoff_over_log_dimension_atTop :
    Tendsto
      (fun H : ℕ =>
        (cutoff H : ℝ) /
          Real.log
            (2 + (criticalZeroCoordinateCount (faceHeight H) : ℝ)))
      atTop atTop
  entropy_ratio_zero :
    Tendsto
      (fun H : ℕ =>
        ((criticalZeroCoordinateCount (faceHeight H) : ℝ) *
            Real.log (2 * (cutoff H : ℝ) + 1)) /
          Real.rpow (faceHeight H) (faceTimeExponent slack))
      atTop (𝓝 0)

/--
Minimal finite-scale small-divisor law suggested by the direct Kronecker route.

For each fixed slack, choose a coefficient cutoff Q(H) satisfying three
conditions:

  Q(H) -> infinity,
  Q(H)/log(2+N(H)) -> infinity,
  N(H) log(2Q(H)+1) = o(T^(faceTimeExponent slack)).

The second condition is the effective-Kronecker accuracy requirement:
localized quantitative Kronecker theorems need small-divisor control through
coefficients of size roughly omega*log(N*omega) to reach phase accuracy
1/omega.  Merely assuming an arbitrary unbounded Q(H) is not sufficient.
-/
def CanonicalFaceEntropyLimitedLI : Prop :=
  ∀ slack : ℕ,
    ∃ S : FaceKroneckerSchedule slack,
      ∃ C : ℝ, 0 < C ∧
        ∃ N₀ : ℕ, ∀ H : ℕ, N₀ ≤ H →
          ∀ k : ZetaCriticalZeroUpToHeight (faceHeight H) → ℤ,
            (∀ s, Int.natAbs (k s) ≤ S.cutoff H) →
            (∃ s, k s ≠ 0) →
            C * Real.exp
                (-(Real.rpow (faceHeight H)
                    (1 + faceELIEpsilon slack))) ≤
              |∑ s : ZetaCriticalZeroUpToHeight (faceHeight H),
                  (k s : ℝ) * s.1.im|

/--
Concrete square-root cutoff schedule used by the stronger prepared donor.
-/
def squareRootFaceCutoff (H : ℕ) : ℕ :=
  faceFiniteScaleCoefficientBudget (faceHeight H)

/--
Classical/theorem-port schedule facts for the square-root cutoff.

The cofinality follows from the classical zero count lower growth; the entropy
bound follows from N(T)=O(T log T).  These are not new Montgomery assumptions.
-/
def SquareRootFaceScheduleFacts : Prop :=
  ∀ slack : ℕ,
    Tendsto squareRootFaceCutoff atTop atTop ∧
    Tendsto
      (fun H : ℕ =>
        (squareRootFaceCutoff H : ℝ) /
          Real.log
            (2 + (criticalZeroCoordinateCount (faceHeight H) : ℝ)))
      atTop atTop ∧
    Tendsto
      (fun H : ℕ =>
        ((criticalZeroCoordinateCount (faceHeight H) : ℝ) *
            Real.log (2 * (squareRootFaceCutoff H : ℝ) + 1)) /
          Real.rpow (faceHeight H) (faceTimeExponent slack))
      atTop (𝓝 0)

/--
The stronger slack finite-scale LI plus the classical square-root schedule
facts supplies the entropy-limited donor.
-/
theorem slackFiniteScaleLI_to_entropyLimited
    (hLI : CanonicalFaceSlackFiniteScaleLI)
    (hSched : SquareRootFaceScheduleFacts) :
    CanonicalFaceEntropyLimitedLI := by
  intro slack
  obtain ⟨hcofinal, haccuracy, hentropy⟩ := hSched slack
  let S : FaceKroneckerSchedule slack :=
    { cutoff := squareRootFaceCutoff
      cutoff_cofinal := hcofinal
      cutoff_over_log_dimension_atTop := haccuracy
      entropy_ratio_zero := hentropy }
  obtain ⟨C, hC, hgap⟩ := hLI slack
  refine ⟨S, C, hC, 0, ?_⟩
  intro H _hH k hk hknz
  apply hgap (faceHeight H)
  · unfold faceHeight
    positivity
  · intro s
    simpa [S, squareRootFaceCutoff, faceFiniteScaleCoefficientBudget]
      using hk s
  · exact hknz

/--
Direct effective-Kronecker transport target from the minimal entropy-limited
small-divisor law to the actual WA07 face witness.
-/
def EntropyLimitedLIToPositiveFaceRecurrence : Prop :=
  CanonicalFaceEntropyLimitedLI →
    ∀ slack : ℕ,
      ∀ ε : ℝ, 0 < ε →
        ∃ N : ℕ, ∀ H : ℕ,
          N ≤ H →
          positiveFaceActive H →
          ∃ t ∈ uIoo
              (positiveFaceRequest slack H).left
              (positiveFaceRequest slack H).right,
            (positiveFaceWeightedPacket H).positiveDefect t ≤
              ε * (faceLogScale H) ^ 2

end WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON
end Spine
end MontgomeryTheoremPackage
