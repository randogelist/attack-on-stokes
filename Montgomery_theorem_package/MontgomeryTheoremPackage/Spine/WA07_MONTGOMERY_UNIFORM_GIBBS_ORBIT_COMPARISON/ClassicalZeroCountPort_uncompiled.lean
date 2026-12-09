import MontgomeryTheoremPackage.Spine.WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON.ActualRHBridge_uncompiled

set_option autoImplicit false
noncomputable section

open scoped BigOperators

namespace MontgomeryTheoremPackage
namespace Spine
namespace WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON

/--
Multiplicity-weighted count in the half-open ordinate shell (A,B] for ALL
positive zeta zeros. This is the unconditional carrier for classical
Riemann-von Mangoldt.
-/
def positiveZeroShellCount (A B : ℝ) : ℕ :=
  ∑ s : ZetaPositiveZeroUpToHeight B,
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
      (positiveZeroCount T : ℝ) ≤
        Ccount * T * (1 + |Real.log T|)
  unit_shell_upper :
    ∀ T : ℝ, (threshold : ℝ) ≤ T →
      (positiveZeroShellCount T (T + 1) : ℝ) ≤
        Cunit * (1 + |Real.log T|)
  reciprocal_mass_error :
    ∀ T : ℝ, (threshold : ℝ) ≤ T →
      |positiveReciprocalMass T -
          (Real.log T) ^ 2 / (2 * Real.pi)| ≤
        Cmass * (1 + |Real.log T|)

/--
The classical port implies the weak relative reciprocal-mass asymptotic needed
for every fixed epsilon.
-/
def ClassicalPositiveReciprocalMassRelativeAsymptotic
    (H : ClassicalZeroCountPort) : Prop :=
  ∀ ε : ℝ, 0 < ε →
    ∃ N : ℕ, ∀ T : ℝ, (N : ℝ) ≤ T →
      |positiveReciprocalMass T -
          (Real.log T) ^ 2 / (2 * Real.pi)| ≤
        ε * (1 + |Real.log T|) ^ 2


/-- The O(log T) classical remainder implies the relative epsilon-form mass
asymptotic used by the WA07 receivers. -/
theorem classicalPositiveReciprocalMassRelativeAsymptotic
    (H : ClassicalZeroCountPort) :
    ClassicalPositiveReciprocalMassRelativeAsymptotic H := by
  intro ε hε
  have hlog :
      ∀ᶠ T : ℝ in Filter.atTop,
        H.Cmass / ε ≤ Real.log T :=
    (Filter.tendsto_atTop.1 Real.tendsto_log_atTop) (H.Cmass / ε)
  obtain ⟨R, hR⟩ := Filter.eventually_atTop.1 hlog
  obtain ⟨N0, hN0⟩ := exists_nat_ge (max R (H.threshold : ℝ))
  let N := max N0 1
  refine ⟨N, ?_⟩
  intro T hNT
  have hN0T : (N0 : ℝ) ≤ T := by
    exact (by exact_mod_cast (le_max_left N0 1) : (N0 : ℝ) ≤ (N : ℕ)).trans hNT
  have hRT : R ≤ T := (le_max_left R (H.threshold : ℝ)).trans hN0 |>.trans hN0T
  have hthresholdT : (H.threshold : ℝ) ≤ T :=
    (le_max_right R (H.threshold : ℝ)).trans hN0 |>.trans hN0T
  have hlogT := hR T hRT
  have hT1 : (1 : ℝ) ≤ T := by
    have h1N : (1 : ℝ) ≤ (N : ℕ) := by exact_mod_cast le_max_right N0 1
    exact h1N.trans hNT
  have habslog : 0 ≤ |Real.log T| := abs_nonneg _
  have hscale : 0 ≤ 1 + |Real.log T| := by linarith
  have hCeps : H.Cmass ≤ ε * (1 + |Real.log T|) := by
    have := (div_le_iff₀ hε).mp hlogT
    have hlog_nonneg : 0 ≤ Real.log T := Real.log_nonneg hT1
    rw [abs_of_nonneg hlog_nonneg]
    linarith
  have hmul :
      H.Cmass * (1 + |Real.log T|) ≤
        ε * (1 + |Real.log T|) ^ 2 := by
    calc
      _ ≤ (ε * (1 + |Real.log T|)) * (1 + |Real.log T|) :=
        mul_le_mul_of_nonneg_right hCeps hscale
      _ = _ := by ring
  exact (H.reciprocal_mass_error T hthresholdT).trans hmul

/--
The classical port is also the support for the coefficient-square estimate in
WA07-H and for the face-core entropy estimate in WA07-F.
-/
def ClassicalZeroCountPortRole : Prop :=
  True

end WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON
end Spine
end MontgomeryTheoremPackage
