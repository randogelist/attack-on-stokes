import MontgomeryTheoremPackage.Spine.WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON.FaceCoreKronecker_uncompiled
import Mathlib.Order.Filter.AtTopBot.Tendsto

set_option autoImplicit false
noncomputable section

open Filter
open scoped Topology

namespace MontgomeryTheoremPackage
namespace Spine
namespace WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON

/--
An asymptotically log-full but height-negligible positive-face core.

The two asymptotic requirements express the useful phenomenon:
  * U/T -> 0, so only a vanishing height/count fraction is retained;
  * log U / log T -> 1, so reciprocal-zero mass keeps the full leading
    log^2(T) asymptotic.
-/
structure FaceCoreProfile where
  height : ℕ → ℝ
  height_pos : ∀ H, 0 < height H
  height_le_full : ∀ H, height H ≤ faceHeight H
  relative_height_zero :
    Tendsto
      (fun H : ℕ => height H / faceHeight H)
      atTop (𝓝 0)
  log_ratio_one :
    Tendsto
      (fun H : ℕ =>
        Real.log (height H) / Real.log (faceHeight H))
      atTop (𝓝 1)

/-- The currently prepared stretched-log profile. -/
def stretchedLogFaceCoreHeight (H : ℕ) : ℝ :=
  faceHeight H /
    Real.exp (Real.sqrt (Real.log (faceHeight H)))

/--
The concrete stretched-log profile facts are elementary real asymptotics.
They are separated as theoremic source work rather than arithmetic input.
-/
def StretchedLogFaceCoreProfileFacts : Prop :=
  (∀ H, 0 < stretchedLogFaceCoreHeight H) ∧
  (∀ H, stretchedLogFaceCoreHeight H ≤ faceHeight H) ∧
  Tendsto
    (fun H : ℕ =>
      stretchedLogFaceCoreHeight H / faceHeight H)
    atTop (𝓝 0) ∧
  Tendsto
    (fun H : ℕ =>
      Real.log (stretchedLogFaceCoreHeight H) /
        Real.log (faceHeight H))
    atTop (𝓝 1)

/-- Build the concrete profile once its elementary asymptotics are supplied. -/
noncomputable def stretchedLogFaceCoreProfile
    (h : StretchedLogFaceCoreProfileFacts) : FaceCoreProfile where
  height := stretchedLogFaceCoreHeight
  height_pos := h.1
  height_le_full := h.2.1
  relative_height_zero := h.2.2.1
  log_ratio_one := h.2.2.2

/--
Effective-LI restricted to one admissible core profile.

Only one slack-specific exponent is required, and the coefficient budget is
the zero count at the reduced core height.
-/
def CanonicalFaceProfileEffectiveLI (P : FaceCoreProfile) : Prop :=
  ∀ slack : ℕ,
    ∃ C : ℝ, 0 < C ∧
      ∃ N : ℕ, ∀ H : ℕ, N ≤ H →
        2 ≤ P.height H →
        ∀ k : ZetaCriticalZeroUpToHeight (P.height H) → ℤ,
          (∀ s, Int.natAbs (k s) ≤
            criticalZeroCoordinateCount (P.height H)) →
          (∃ s, k s ≠ 0) →
          C * Real.exp
              (-(Real.rpow (P.height H)
                  (1 + faceELIEpsilon slack))) ≤
            |∑ s : ZetaCriticalZeroUpToHeight (P.height H),
                (k s : ℝ) * s.1.im|

/--
Cofinal profile Effective-LI.

For each fixed slack there is one uniform positive gap constant, but the
estimate is required only on arbitrarily large selected profile heights.
This is the natural arithmetic donor for the cofinal WA05 interface.
-/
def CanonicalFaceProfileCofinalEffectiveLI (P : FaceCoreProfile) : Prop :=
  ∀ slack : ℕ,
    ∃ C : ℝ, 0 < C ∧
      ∀ H₀ : ℕ,
        ∃ H : ℕ, H₀ ≤ H ∧ 2 ≤ P.height H ∧
          ∀ k : ZetaCriticalZeroUpToHeight (P.height H) → ℤ,
            (∀ s, Int.natAbs (k s) ≤
              criticalZeroCoordinateCount (P.height H)) →
            (∃ s, k s ≠ 0) →
            C * Real.exp
                (-(Real.rpow (P.height H)
                    (1 + faceELIEpsilon slack))) ≤
              |∑ s : ZetaCriticalZeroUpToHeight (P.height H),
                  (k s : ℝ) * s.1.im|

/-- Eventual profile ELI immediately implies its cofinal version. -/
theorem profileEffectiveLI_to_cofinal
    (P : FaceCoreProfile)
    (h : CanonicalFaceProfileEffectiveLI P)
    (hHeight : FaceCoreProfileEventuallyTwo P) :
    CanonicalFaceProfileCofinalEffectiveLI P := by
  intro slack
  obtain ⟨C, hC, N, hN⟩ := h slack
  obtain ⟨Nh, hNh⟩ := hHeight
  refine ⟨C, hC, ?_⟩
  intro H₀
  let H := max H₀ (max N Nh)
  have hN' : N ≤ H := by
    exact (le_max_left N Nh).trans (le_max_right H₀ (max N Nh))
  have hNh' : Nh ≤ H := by
    exact (le_max_right N Nh).trans (le_max_right H₀ (max N Nh))
  refine ⟨H, le_max_left _ _, hNh H hNh', ?_⟩
  exact hN H hN'

/-- Full ELI therefore supplies the cofinal donor on every admissible profile. -/
theorem effectiveLI_to_profileCofinal
    (hELI : CanonicalEffectiveLI)
    (P : FaceCoreProfile)
    (hHeight : FaceCoreProfileEventuallyTwo P) :
    CanonicalFaceProfileCofinalEffectiveLI P :=
  profileEffectiveLI_to_cofinal P
    (effectiveLI_to_profileEffectiveLI hELI P hHeight)
    hHeight

/--
Minimal cofinal profile-form face arithmetic root.

Only one admissible core profile and cofinally many heights are required.
-/
def CanonicalFaceCofinalProfileEffectiveLIRoot : Prop :=
  ∃ P : FaceCoreProfile, CanonicalFaceProfileCofinalEffectiveLI P

/-- Full ELI supplies the cofinal profile root through any admissible profile. -/
theorem effectiveLI_to_cofinalProfileRoot
    (hELI : CanonicalEffectiveLI)
    (P : FaceCoreProfile)
    (hHeight : FaceCoreProfileEventuallyTwo P) :
    CanonicalFaceCofinalProfileEffectiveLIRoot :=
  ⟨P, effectiveLI_to_profileCofinal hELI P hHeight⟩

/--
Minimal profile-form face arithmetic donor: there exists an admissible
log-full/height-negligible core on which the required slack-specific ELI holds.
-/
def CanonicalFaceProfileEffectiveLIRoot : Prop :=
  ∃ P : FaceCoreProfile, CanonicalFaceProfileEffectiveLI P

/--
Full ELI restricts to every admissible profile once its height is eventually
at least two.
-/
def FaceCoreProfileEventuallyTwo (P : FaceCoreProfile) : Prop :=
  ∃ N : ℕ, ∀ H : ℕ, N ≤ H → 2 ≤ P.height H

theorem effectiveLI_to_profileEffectiveLI
    (hELI : CanonicalEffectiveLI)
    (P : FaceCoreProfile)
    (hHeight : FaceCoreProfileEventuallyTwo P) :
    CanonicalFaceProfileEffectiveLI P := by
  intro slack
  obtain ⟨C, hC, hGap⟩ :=
    hELI (faceELIEpsilon slack) (faceELIEpsilon_pos slack)
  obtain ⟨N, hN⟩ := hHeight
  refine ⟨C, hC, N, ?_⟩
  intro H hH hU k hk hknz
  exact hGap (P.height H) hU k hk hknz

/--
Any admissible profile with eventual height >=2 therefore witnesses the
profile-root under full ELI.
-/
theorem effectiveLI_to_profileRoot
    (hELI : CanonicalEffectiveLI)
    (P : FaceCoreProfile)
    (hHeight : FaceCoreProfileEventuallyTwo P) :
    CanonicalFaceProfileEffectiveLIRoot :=
  ⟨P, effectiveLI_to_profileEffectiveLI hELI P hHeight⟩

end WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON
end Spine
end MontgomeryTheoremPackage
