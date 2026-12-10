import MontgomeryTheoremPackage.Spine.WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON.FaceCoreSparseWeightedBudget_uncompiled

set_option autoImplicit false
noncomputable section

open scoped BigOperators

namespace MontgomeryTheoremPackage
namespace Spine
namespace WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON

/--
Generic finite weighted quarter-phase datum for Chen/Kronecker localization.

This carrier has no zeta-specific definitions.
-/
structure FiniteChenQuarterDatum where
  ι : Type
  fintype : Fintype ι
  frequency : ι → ℝ
  weight : ι → ℝ
  weight_nonneg : ∀ i, 0 ≤ weight i
  budget : ι → ℕ
  budget_pos : ∀ i, 1 ≤ budget i

attribute [instance] FiniteChenQuarterDatum.fintype

/-- Bounded integer Fourier mode in one generic finite Chen datum. -/
def FiniteChenQuarterDatum.ModeWithinBudget
    (D : FiniteChenQuarterDatum) (k : D.ι → ℤ) : Prop :=
  ∀ i, Int.natAbs (k i) ≤ D.budget i

/-- Real orbit-frequency linear form. -/
def FiniteChenQuarterDatum.linearForm
    (D : FiniteChenQuarterDatum) (k : D.ι → ℤ) : ℝ :=
  ∑ i : D.ι, (k i : ℝ) * D.frequency i

/--
Quarter-phase compatibility of one exact bounded relation.

The common target is -pi/2, i.e. -1/4 modulo one, so the coordinate sum must
be divisible by four.
-/
def FiniteChenQuarterDatum.QuarterCompatible
    (D : FiniteChenQuarterDatum) (k : D.ι → ℤ) : Prop :=
  D.linearForm k = 0 →
    ∃ q : ℤ, (∑ i : D.ι, k i) = 4 * q

/-- Product Fourier-mode complexity of the generic finite datum. -/
def FiniteChenQuarterDatum.entropyFactor
    (D : FiniteChenQuarterDatum) : ℝ :=
  ∏ i : D.ι, (D.budget i : ℝ)

/-- Weighted finite-Fourier approximation cost at the quarter face. -/
def FiniteChenQuarterDatum.approximationCost
    (D : FiniteChenQuarterDatum)
    (err : ℕ → ℝ) : ℝ :=
  ∑ i : D.ι, err (D.budget i) * D.weight i

/--
Generic radian residual witness around -pi/2.
-/
structure FiniteChenResidualWitness
    (D : FiniteChenQuarterDatum) (t : ℝ) where
  turn : D.ι → ℤ
  error : D.ι → ℝ
  phase_eq :
    ∀ i : D.ι,
      D.frequency i * t =
        (error i - Real.pi / 2) +
          (turn i : ℝ) * (2 * Real.pi)

/-- Generic weighted squared residual energy. -/
def FiniteChenResidualWitness.energy
    {D : FiniteChenQuarterDatum} {t : ℝ}
    (W : FiniteChenResidualWitness D t) : ℝ :=
  ∑ i : D.ι, D.weight i * (W.error i) ^ 2

/--
External theorem-port in its clean generic form.

This is the only analytical Chen/Kronecker theorem reconstruction needed by
the sparse WA07 face route.  All zeta-specific rescaling and trigonometric
defect conversion should occur in separate internal adapters.
-/
def GenericFiniteWeightedCompatibleChenPort : Prop :=
  ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧
    ∀ D : FiniteChenQuarterDatum,
      ∀ gap start L : ℝ,
        0 < gap →
        0 < L →
        (∀ k : D.ι → ℤ,
          D.ModeWithinBudget k →
          D.QuarterCompatible k) →
        (∀ k : D.ι → ℤ,
          D.ModeWithinBudget k →
          D.linearForm k ≠ 0 →
          gap ≤ |D.linearForm k|) →
        ∃ t : ℝ, ∃ W : FiniteChenResidualWitness D t,
          start ≤ t ∧ t ≤ start + L ∧
          W.energy ≤
            C₁ * D.approximationCost faceChenFixedBudgetError +
            C₂ * (∑ i : D.ι, D.weight i) *
              D.entropyFactor / (L * gap)

/--
Adapter target from the generic finite theorem-port to the literal sparse
zeta-face theorem-port.

The proof is finite reindexing:
  * retain exactly the coordinates with B_gamma>0;
  * use faceCoreChenScale to enter the nearest-integer fundamental interval;
  * transport quarter compatibility and the nonzero-form gap;
  * map the residual witness back to the full packet;
  * pay omitted coordinates separately.

No number-theoretic estimate belongs in this adapter.
-/
def GenericChenToSparseWA07Adapter : Prop :=
  GenericFiniteWeightedCompatibleChenPort →
    QuantitativeChenFaceCoreSparseBudgetPort

end WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON
end Spine
end MontgomeryTheoremPackage
