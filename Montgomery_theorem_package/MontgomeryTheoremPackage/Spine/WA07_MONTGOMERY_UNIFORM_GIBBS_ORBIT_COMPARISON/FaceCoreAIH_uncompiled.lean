import MontgomeryTheoremPackage.Spine.WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON.FaceCoreProfiles_uncompiled
import MontgomeryTheoremPackage.Spine.WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON.OrbitFunctionalCore_uncompiled
import MontgomeryTheoremPackage.Spine.WA05_MONTGOMERY_WEIGHTED_POSITIVE_PHASE_RECURRENCE.SUB_PACKAGE_MAIN_uncompiled

set_option autoImplicit false
noncomputable section

open scoped BigOperators

namespace MontgomeryTheoremPackage
namespace Spine
namespace WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON

/-- Sign encoded as an integer coefficient. -/
def tupleSign : Bool → ℤ
  | false => 1
  | true => -1

/-- Coefficient of one distinct zero after grouping a signed tuple. -/
def signedTupleCoefficient
    {U : ℝ} {k : ℕ}
    (zero : Fin k → ZetaCriticalZeroUpToHeight U)
    (sign : Fin k → Bool)
    (s : ZetaCriticalZeroUpToHeight U) : ℤ :=
  ∑ j : Fin k, if zero j = s then tupleSign (sign j) else 0

/-- All signed occurrences cancel coordinatewise. -/
def SignedTupleBalanced
    {U : ℝ} {k : ℕ}
    (zero : Fin k → ZetaCriticalZeroUpToHeight U)
    (sign : Fin k → Bool) : Prop :=
  ∀ s, signedTupleCoefficient zero sign s = 0

/-- Signed frequency carried by a tuple. -/
def signedTupleFrequency
    {U : ℝ} {k : ℕ}
    (zero : Fin k → ZetaCriticalZeroUpToHeight U)
    (sign : Fin k → Bool) : ℝ :=
  ∑ j : Fin k,
    (tupleSign (sign j) : ℝ) * (zero j).1.im

/--
Core approximate-independence character law at one selected height.

Every non-coordinatewise-balanced signed tuple of order at most N(U) has
negligible normalized character average on the full face horizon.
This is the exact off-diagonal input used in Lamzouri's moment comparison.
-/
def FaceCoreCharacterAIHAt
    (P : FaceCoreProfile) (slack H : ℕ) : Prop :=
  let U := P.height H
  let Y := faceBlockY slack H
  ∀ k : ℕ, k ≤ criticalZeroCoordinateCount U →
    ∀ zero : Fin k → ZetaCriticalZeroUpToHeight U,
      ∀ sign : Fin k → Bool,
        ¬ SignedTupleBalanced zero sign →
          ‖⨍ t in (1 : ℝ)..Y,
              Complex.exp
                (Complex.I *
                  (((signedTupleFrequency zero sign) * t : ℝ) : ℂ))‖
            ≤ Real.rpow Y (-2 / 3 : ℝ)

/--
Cofinal profile approximate independence: the direct face donor actually
consumed by the large-deviation argument.
-/
def CanonicalFaceProfileCofinalAIH (P : FaceCoreProfile) : Prop :=
  ∀ slack : ℕ,
    ∀ H₀ : ℕ,
      ∃ H : ℕ, H₀ ≤ H ∧ 2 ≤ P.height H ∧
        FaceCoreCharacterAIHAt P slack H

/-- Minimal face AIH root over an admissible negligible/log-full core profile. -/
def CanonicalFaceCofinalAIHRoot : Prop :=
  ∃ P : FaceCoreProfile, CanonicalFaceProfileCofinalAIH P

/--
ELI-to-AIH scale bridge.

This is generic/theoremic arithmetic: group repeated tuple coordinates, use
the ELI gap on the resulting integer coefficients (bounded by k<=N(U)), and
bound the normalized exponential integral by 2/(Y*|omega|).
-/
def ProfileCofinalELIToAIH : Prop :=
  ∀ P : FaceCoreProfile,
    CanonicalFaceProfileCofinalEffectiveLI P →
      CanonicalFaceProfileCofinalAIH P

/--
AIH-to-sharp-large-deviation bridge.

This is the literal Granville--Lamzouri/Lamzouri probabilistic theorem-port:
moment matching through order N(U) for the reciprocal-zero sequence gives the
sharp upper/lower tail near the independent-model endpoint.
-/
def ProfileCofinalAIHToSharpFaceHit : Prop :=
  ∀ P : FaceCoreProfile,
    CanonicalFaceProfileCofinalAIH P →
      ∀ slack : ℕ,
        ∀ ε : ℝ, 0 < ε →
          ∀ H₀ : ℕ,
            ∃ H : ℕ, H₀ ≤ H ∧ positiveFaceActive H ∧
              ∃ t : ℝ,
                Real.sqrt (faceBlockY slack H) < t ∧
                t < 2 * faceBlockY slack H + 1 ∧
                (positiveFaceWeightedPacket H).positiveDefect t ≤
                  ε * (faceLogScale H) ^ 2

/--
The sharp-hit literature port has exactly the quantifier structure of the
minimal cofinal WA05 interface.
-/
theorem cofinalAIHSharpHit_to_WA05
    (hTransport : ProfileCofinalAIHToSharpFaceHit)
    {P : FaceCoreProfile}
    (hAIH : CanonicalFaceProfileCofinalAIH P) :
    WA05_MONTGOMERY_WEIGHTED_POSITIVE_PHASE_RECURRENCE.CofinalHolds := by
  intro slack ε hε H₀
  obtain ⟨H, hH₀, hActive, t, htlo, hthi, hdef⟩ :=
    hTransport P hAIH slack ε hε H₀
  exact ⟨H, hH₀, hActive, t, htlo, hthi, hdef⟩

/--
Existential-root form: one admissible core profile with cofinal approximate
independence is sufficient for the retained phase recurrence.
-/
theorem cofinalAIHRoot_to_WA05
    (hTransport : ProfileCofinalAIHToSharpFaceHit)
    (hRoot : CanonicalFaceCofinalAIHRoot) :
    WA05_MONTGOMERY_WEIGHTED_POSITIVE_PHASE_RECURRENCE.CofinalHolds := by
  rcases hRoot with ⟨P, hP⟩
  exact cofinalAIHSharpHit_to_WA05 hTransport hP

/--
Safe stronger-provider chain: profile ELI -> AIH -> cofinal WA05.
The two transport statements are kept explicit and are not hidden in the
arithmetic donor.
-/
theorem profileELI_to_WA05
    (hELItoAIH : ProfileCofinalELIToAIH)
    (hAIHtoHit : ProfileCofinalAIHToSharpFaceHit)
    {P : FaceCoreProfile}
    (hELI : CanonicalFaceProfileCofinalEffectiveLI P) :
    WA05_MONTGOMERY_WEIGHTED_POSITIVE_PHASE_RECURRENCE.CofinalHolds :=
  cofinalAIHSharpHit_to_WA05 hAIHtoHit (hELItoAIH P hELI)


end WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON
end Spine
end MontgomeryTheoremPackage
