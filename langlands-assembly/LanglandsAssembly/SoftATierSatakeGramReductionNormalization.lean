import LanglandsAssembly.SoftATierAHVRPNTPrimeWindowSatakeGramReduction

set_option autoImplicit false
noncomputable section

namespace LanglandsAssembly
namespace SoftATierSatakeGramReductionNormalization

open ATierGrandRHStructural
open PoissonLelongTopLevel
open SoftATierExactPLSIMasterClosure
open SoftATierExactPLSIBalancedMomentAmplification
open SoftATierExactPLSISatakeGramEnergy
open SoftATierExactPLSIPositiveSatakeGramReduction
open SoftATierAHVRPNTPrimeWindowSatakeGramReduction

/-!
# Normal form of the positive Satake-Gram reverse interfaces

The previously introduced positive reduction permits its local index and scale
to depend arbitrarily on the global zero.  Before an arithmetic provenance
condition is imposed, that flexibility contains no more information than:

* nonnegativity of the Cayley defect at family zeros; and
* qualitative Satake Gram-energy completeness.

This module makes that fact explicit.  It prevents the existential
prime-window syntax from being mistaken for the arithmetic theorem still
needed.  The genuine next target must construct a fixed prime-window scheme
from Euler/Hecke/AHVRPNT data and then prove its certificate.

No selected inhabitant of any reverse condition is asserted here.
-/

/-- Pointwise nonnegativity of the registered Cayley defect on family zeros. -/
def CayleyDefectNonnegativeOnZeros
    (A : IdentityPackage) (F : LanglandsFamily) : Prop :=
  ∀ D : F.Datum, ∀ ρ : ℂ,
    F.nontrivialZero D ρ → 0 ≤ A.cayleyDefect ρ.re

/-- Every positive one-place reduction exposes exactly the two qualitative
conditions used by its Ramanujan-to-GrandRH proof. -/
theorem conditionsOfPositiveReduction
    (A : IdentityPackage) (F : LanglandsFamily)
    {V : Type} (S : V → SatakeDatum)
    (R : PositiveCayleySatakeGramReduction A F S) :
    CayleyDefectNonnegativeOnZeros A F ∧
      SatakeGramEnergyCompleteness F S :=
  ⟨fun D ρ hρ => (R.dominate D ρ hρ).1,
    gramEnergyCompletenessOfPositiveSatakeGramReduction A F S R⟩

/-- Conversely, once a place type is nonempty, qualitative Gram completeness
and Cayley-defect nonnegativity manufacture an arbitrary one-place reduction.
The manufactured scale is the quotient defect/energy at off-line zeros and
zero elsewhere.  This construction is intentionally non-arithmetic. -/
noncomputable def positiveReductionOfConditions
    (A : IdentityPackage) (F : LanglandsFamily)
    {V : Type} [Nonempty V] (S : V → SatakeDatum)
    (hNonneg : CayleyDefectNonnegativeOnZeros A F)
    (C : SatakeGramEnergyCompleteness F S) :
    PositiveCayleySatakeGramReduction A F S := by
  classical
  let v0 : V := Classical.choice (inferInstance : Nonempty V)
  let index : F.Datum → ℂ → V := fun D ρ =>
    if h : F.nontrivialZero D ρ ∧ ρ.re ≠ (1 : ℝ) / 2 then
      Classical.choose (C.detect D ρ h.1 h.2)
    else
      v0
  let scale : F.Datum → ℂ → ℝ := fun D ρ =>
    if h : F.nontrivialZero D ρ ∧ ρ.re ≠ (1 : ℝ) / 2 then
      A.cayleyDefect ρ.re /
        satakeBalancedEnergy (S (index D ρ))
    else
      0
  refine
    { localIndex := index
      scale := scale
      scale_nonneg := ?_
      dominate := ?_ }
  · intro D ρ hρ
    by_cases hline : ρ.re = (1 : ℝ) / 2
    · simp [scale, hρ, hline]
    · have hcase : F.nontrivialZero D ρ ∧ ρ.re ≠ (1 : ℝ) / 2 :=
        ⟨hρ, hline⟩
      have hEnergy :
          0 < satakeBalancedEnergy (S (index D ρ)) := by
        simpa [index, hcase] using
          (Classical.choose_spec (C.detect D ρ hρ hline))
      simp only [scale, dif_pos hcase]
      exact div_nonneg (hNonneg D ρ hρ) hEnergy.le
  · intro D ρ hρ
    by_cases hline : ρ.re = (1 : ℝ) / 2
    · have hDefect : A.cayleyDefect ρ.re = 0 :=
        (A.cayleyDefect_eq_zero_iff ρ.re).2 hline
      simp [scale, hρ, hline, hDefect]
    · have hcase : F.nontrivialZero D ρ ∧ ρ.re ≠ (1 : ℝ) / 2 :=
        ⟨hρ, hline⟩
      have hEnergy :
          0 < satakeBalancedEnergy (S (index D ρ)) := by
        simpa [index, hcase] using
          (Classical.choose_spec (C.detect D ρ hρ hline))
      have hEnergyNe :
          satakeBalancedEnergy (S (index D ρ)) ≠ 0 :=
        ne_of_gt hEnergy
      constructor
      · exact hNonneg D ρ hρ
      · simp only [scale, dif_pos hcase]
        rw [div_mul_cancel₀ _ hEnergyNe]

/-- The arbitrary-scale positive reduction is therefore exactly the qualitative
normal form, up to nonemptiness of the place type. -/
theorem nonemptyPositiveReduction_iff_conditions
    (A : IdentityPackage) (F : LanglandsFamily)
    {V : Type} [Nonempty V] (S : V → SatakeDatum) :
    Nonempty (PositiveCayleySatakeGramReduction A F S) ↔
      CayleyDefectNonnegativeOnZeros A F ∧
        SatakeGramEnergyCompleteness F S := by
  constructor
  · rintro ⟨R⟩
    exact conditionsOfPositiveReduction A F S R
  · rintro ⟨hNonneg, C⟩
    exact ⟨positiveReductionOfConditions A F S hNonneg C⟩

/-- The epsilon-form asymptotic reduction also implies qualitative Gram
completeness: at an off-line zero choose epsilon equal to half its positive
defect.  If every local energy in the chosen support vanished, the defect
would be at most half itself. -/
theorem conditionsOfAsymptoticReduction
    (A : IdentityPackage) (F : LanglandsFamily)
    {V : Type} [DecidableEq V] (S : V → SatakeDatum)
    (R : AsymptoticPositiveCayleySatakeGramReduction A F S) :
    CayleyDefectNonnegativeOnZeros A F ∧
      SatakeGramEnergyCompleteness F S := by
  refine ⟨R.defect_nonneg, ?_⟩
  refine
    { detect := ?_ }
  intro D ρ hρ hline
  have hDefectNe : A.cayleyDefect ρ.re ≠ 0 := by
    intro hz
    exact hline ((A.cayleyDefect_eq_zero_iff ρ.re).1 hz)
  have hDefectPos : 0 < A.cayleyDefect ρ.re :=
    lt_of_le_of_ne (R.defect_nonneg D ρ hρ) (Ne.symm hDefectNe)
  obtain ⟨support, weight, hWeight, hDom⟩ :=
    R.approximate D ρ hρ
      (A.cayleyDefect ρ.re / 2) (by linarith)
  by_contra hNoWitness
  have hZero :
      ∀ v ∈ support, satakeBalancedEnergy (S v) = 0 := by
    intro v hv
    have hNonneg := SATAKE_BALANCED_ENERGY_NONNEG (S v)
    have hNotPos : ¬ 0 < satakeBalancedEnergy (S v) := by
      intro hp
      exact hNoWitness ⟨v, hp⟩
    exact le_antisymm (le_of_not_gt hNotPos) hNonneg
  have hSum :
      (∑ v ∈ support,
        weight v * satakeBalancedEnergy (S v)) = 0 := by
    apply Finset.sum_eq_zero
    intro v hv
    rw [hZero v hv, mul_zero]
  rw [hSum, add_zero] at hDom
  linarith

/-- Any one-place reduction gives an asymptotic reduction by the already
constructed zero-remainder singleton prime window. -/
noncomputable def asymptoticReductionOfConditions
    (A : IdentityPackage) (F : LanglandsFamily)
    {V : Type} [Nonempty V] [DecidableEq V] (S : V → SatakeDatum)
    (hNonneg : CayleyDefectNonnegativeOnZeros A F)
    (C : SatakeGramEnergyCompleteness F S) :
    AsymptoticPositiveCayleySatakeGramReduction A F S :=
  asymptoticReductionOfPrimeWindow A F S
    (primeWindowReductionOfPositiveReduction A F S
      (positiveReductionOfConditions A F S hNonneg C))

/-- The epsilon-form existential interface has the same qualitative normal
form before arithmetic provenance is imposed. -/
theorem nonemptyAsymptoticReduction_iff_conditions
    (A : IdentityPackage) (F : LanglandsFamily)
    {V : Type} [Nonempty V] [DecidableEq V] (S : V → SatakeDatum) :
    Nonempty (AsymptoticPositiveCayleySatakeGramReduction A F S) ↔
      CayleyDefectNonnegativeOnZeros A F ∧
        SatakeGramEnergyCompleteness F S := by
  constructor
  · rintro ⟨R⟩
    exact conditionsOfAsymptoticReduction A F S R
  · rintro ⟨hNonneg, C⟩
    exact ⟨asymptoticReductionOfConditions A F S hNonneg C⟩

/-- A concrete prime-window reduction has the same normal form if its support,
weights, and remainder are allowed to be arbitrary existential data. -/
theorem nonemptyPrimeWindowReduction_iff_conditions
    (A : IdentityPackage) (F : LanglandsFamily)
    {V : Type} [Nonempty V] [DecidableEq V] (S : V → SatakeDatum) :
    Nonempty (PrimeWindowPositiveCayleySatakeGramReduction A F S) ↔
      CayleyDefectNonnegativeOnZeros A F ∧
        SatakeGramEnergyCompleteness F S := by
  constructor
  · rintro ⟨P⟩
    exact conditionsOfAsymptoticReduction A F S
      (asymptoticReductionOfPrimeWindow A F S P)
  · rintro ⟨hNonneg, C⟩
    exact
      ⟨primeWindowReductionOfPositiveReduction A F S
        (positiveReductionOfConditions A F S hNonneg C)⟩

/-- Fixed data of a prime-window scheme.  Unlike the existential reduction,
these fields are chosen before the proof.  Arithmetic work should construct
this object from actual Euler/Hecke/AHVRPNT formulas. -/
structure PrimeWindowScheme
    (F : LanglandsFamily) (V : Type) where
  support : F.Datum → ℂ → ℕ → Finset V
  weight : F.Datum → ℂ → ℕ → V → ℝ
  remainder : F.Datum → ℂ → ℕ → ℝ

/-- Certificate for one fixed prime-window scheme.  This is the provenance-safe
replacement target: the scheme is data, while positivity, tail decay and the
Cayley/Gram domination are proof obligations. -/
structure PrimeWindowSchemeCertificate
    (A : IdentityPackage) (F : LanglandsFamily)
    {V : Type} [DecidableEq V] (S : V → SatakeDatum)
    (W : PrimeWindowScheme F V) : Prop where
  defect_nonneg :
    CayleyDefectNonnegativeOnZeros A F
  weight_nonneg :
    ∀ D : F.Datum, ∀ ρ : ℂ,
      F.nontrivialZero D ρ →
      ∀ X : ℕ, ∀ v ∈ W.support D ρ X,
        0 ≤ W.weight D ρ X v
  remainder_nonneg :
    ∀ D : F.Datum, ∀ ρ : ℂ,
      F.nontrivialZero D ρ →
      ∀ X : ℕ, 0 ≤ W.remainder D ρ X
  remainder_vanishes :
    ∀ D : F.Datum, ∀ ρ : ℂ,
      F.nontrivialZero D ρ →
      ∀ ε : ℝ, 0 < ε →
        ∃ X : ℕ, W.remainder D ρ X ≤ ε
  dominate :
    ∀ D : F.Datum, ∀ ρ : ℂ,
      F.nontrivialZero D ρ →
      ∀ X : ℕ,
        A.cayleyDefect ρ.re ≤ W.remainder D ρ X +
          ∑ v ∈ W.support D ρ X,
            W.weight D ρ X v * satakeBalancedEnergy (S v)

/-- A certified fixed scheme yields the earlier generic prime-window reduction. -/
def primeWindowReductionOfSchemeCertificate
    (A : IdentityPackage) (F : LanglandsFamily)
    {V : Type} [DecidableEq V] (S : V → SatakeDatum)
    (W : PrimeWindowScheme F V)
    (C : PrimeWindowSchemeCertificate A F S W) :
    PrimeWindowPositiveCayleySatakeGramReduction A F S where
  support := W.support
  weight := W.weight
  remainder := W.remainder
  defect_nonneg := C.defect_nonneg
  weight_nonneg := C.weight_nonneg
  remainder_nonneg := C.remainder_nonneg
  remainder_vanishes := C.remainder_vanishes
  dominate := C.dominate

end SoftATierSatakeGramReductionNormalization
end LanglandsAssembly
