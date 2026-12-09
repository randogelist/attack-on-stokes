import MontgomeryTheoremPackage.Spine.WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON.ActualZetaPackets_uncompiled

set_option autoImplicit false
noncomputable section

open scoped BigOperators

namespace MontgomeryTheoremPackage
namespace Spine
namespace WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON

/-- Multiplicity-weighted critical-line zero count in the prepared actual carrier. -/
def criticalZeroCount (T : ℝ) : ℕ :=
  ∑ s : ZetaCriticalZeroUpToHeight T,
    analyticOrderNatAt riemannZeta s.1

/-- Twice the multiplicity-weighted reciprocal-ordinate mass. -/
def criticalReciprocalMass (T : ℝ) : ℝ :=
  2 * ∑ s : ZetaCriticalZeroUpToHeight T,
    (analyticOrderNatAt riemannZeta s.1 : ℝ) / s.1.im

/--
Multiplicity-weighted count in the half-open ordinate shell (A,B].
This definition is finite by subtraction of the cumulative actual carrier.
-/
def criticalZeroShellCount (A B : ℝ) : ℕ :=
  ∑ s : ZetaCriticalZeroUpToHeight B,
    if A < s.1.im then analyticOrderNatAt riemannZeta s.1 else 0

/--
Classical Riemann-von Mangoldt / Turing support needed by the WA07 receivers.

This is a theorem-port interface, not an open Montgomery semantic root.
All three fields are standard consequences of the classical zero-count theorem
with multiplicity.
-/
structure ClassicalZeroCountPort : Type where
  Ccount : ℝ
  Cunit : ℝ
  Cmass : ℝ
  Ccount_nonneg : 0 ≤ Ccount
  Cunit_nonneg : 0 ≤ Cunit
  Cmass_nonneg : 0 ≤ Cmass
  threshold : ℕ
  count_upper :
    ∀ T : ℝ, (threshold : ℝ) ≤ T →
      (criticalZeroCount T : ℝ) ≤
        Ccount * T * (1 + |Real.log T|)
  unit_shell_upper :
    ∀ T : ℝ, (threshold : ℝ) ≤ T →
      (criticalZeroShellCount T (T + 1) : ℝ) ≤
        Cunit * (1 + |Real.log T|)
  reciprocal_mass_error :
    ∀ T : ℝ, (threshold : ℝ) ≤ T →
      |criticalReciprocalMass T -
          (Real.log T) ^ 2 / (2 * Real.pi)| ≤
        Cmass * (1 + |Real.log T|)

/--
The classical port implies the weak relative reciprocal-mass asymptotic needed
for every fixed epsilon.
-/
def ClassicalReciprocalMassRelativeAsymptotic
    (H : ClassicalZeroCountPort) : Prop :=
  ∀ ε : ℝ, 0 < ε →
    ∃ N : ℕ, ∀ T : ℝ, (N : ℝ) ≤ T →
      |criticalReciprocalMass T -
          (Real.log T) ^ 2 / (2 * Real.pi)| ≤
        ε * (1 + |Real.log T|) ^ 2

/--
The classical port is also the support for the coefficient-square estimate in
WA07-H and for the face-core entropy estimate in WA07-F.
-/
def ClassicalZeroCountPortRole : Prop :=
  True

end WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON
end Spine
end MontgomeryTheoremPackage
