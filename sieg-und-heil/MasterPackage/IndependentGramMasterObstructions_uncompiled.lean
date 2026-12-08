import MasterPackage.IndependentObservableGramEnergy_uncompiled
import MasterPackage.IndependentNormalizedMasterClosure_uncompiled
import MasterPackage.IndependentRawCoordinateStability_uncompiled

set_option autoImplicit false
noncomputable section

open Filter
open scoped Topology BigOperators

namespace MasterPackage.IndependentGramMasterObstructions

open LanglandsAssembly
open SectorIdentity SectorIdentityMinimal MomentBKQRRib
open IndependentNormalizedHerglotzEdges IndependentFixedHeightInverse
open IndependentPoissonQuadraticEdges IndependentMovingGramRoot
open IndependentNormalizedMasterClosure IndependentGlobalZeroDefectEdges
open IndependentDenseOnePointEdges IndependentRawCoordinateStability
open NativeCayleyMinimalAX GoldbachSectorGPRib

/-!
SOURCE PREPARED / UNCOMPILED. No new axiom.
A scalar finite Gram energy for the packed four-sector master tower.
For each growing finite coordinate budget, its convergence to zero is
equivalent to the repaired master (conditional on the existing V34 source
and approximate sharp task provider).

Two explicit persistent obstruction bounds are obtained without a limit
assumption: an off-critical marked zero gives a strictly positive floor;
one failed even Goldbach input gives the numerical floor 1/512.
The global zero supremum is classical, not a computable oracle.
-/

def packedGramEnergy (M : HausdorffMomentData) (cut : ℕ → ℕ) (r : ℕ) : ℝ :=
  movingGramEnergy cut (packedMoment M) (packedTarget M) r

def GramMasterRoot (M : HausdorffMomentData) (cut : ℕ → ℕ) : Prop :=
  Tendsto (packedGramEnergy M cut) atTop (𝓝 0)

theorem PACKED_CONVERGENCE_IFF_GRAM_ZERO
    (M : HausdorffMomentData) (cut : ℕ → ℕ) (hc : Tendsto cut atTop atTop) :
    PackedConvergence M ↔ GramMasterRoot M cut :=
  (MOVING_GRAM_ZERO_IFF_COORDINATES cut hc (packedMoment M) (packedTarget M)).symm

theorem FOUR_GP_IFF_GRAM_ZERO
    (M : HausdorffMomentData) (cut : ℕ → ℕ) (hc : Tendsto cut atTop atTop) :
    FourSectorGP M ↔ GramMasterRoot M cut :=
  (FOUR_GP_IFF_PACKED_CONVERGENCE M).trans
    (PACKED_CONVERGENCE_IFF_GRAM_ZERO M cut hc)

theorem SINGLE_HERGLOTZ_IFF_GRAM_ZERO
    (M : HausdorffMomentData) (cut : ℕ → ℕ) (hc : Tendsto cut atTop atTop) :
    SingleInteriorHerglotzRoot M ↔ GramMasterRoot M cut :=
  (PACKED_CONVERGENCE_IFF_SINGLE_HERGLOTZ M).symm.trans
    (PACKED_CONVERGENCE_IFF_GRAM_ZERO M cut hc)

theorem NATIVE_CAYLEY_MASTER_IFF_GRAM_ZERO
    (U : UniversalCompletedLFamily) (P : ApproximateSharpPresentation)
    (cut : ℕ → ℕ) (hc : Tendsto cut atTop atTop) :
    MASTER_FORMULATION_AHVR_MINIMAL U NATIVE_CAYLEY_MINIMAL_AX_INPUTS ↔
      GramMasterRoot (globalRepairedTower U NATIVE_CAYLEY_MINIMAL_AX_INPUTS P) cut :=
  (NATIVE_CAYLEY_MASTER_IFF_SINGLE_INTERIOR_HERGLOTZ U P).trans
    (SINGLE_HERGLOTZ_IFF_GRAM_ZERO _ cut hc)

theorem NATIVE_CAYLEY_GRAM_ZERO_MASTER_AND_CHALLENGERS
    (U : UniversalCompletedLFamily) (P : ApproximateSharpPresentation)
    (cut : ℕ → ℕ) (hc : Tendsto cut atTop atTop)
    (h : GramMasterRoot (globalRepairedTower U NATIVE_CAYLEY_MINIMAL_AX_INPUTS P) cut) :
    MASTER_PACKAGE_MINIMAL_AX U NATIVE_CAYLEY_MINIMAL_AX_INPUTS
      (normalizedRepresentations
        (globalRepairedTower U NATIVE_CAYLEY_MINIMAL_AX_INPUTS P)) ∧
      CHALLENGERS U :=
  NATIVE_CAYLEY_SINGLE_HERGLOTZ_MASTER_AND_CHALLENGERS U P
    ((SINGLE_HERGLOTZ_IFF_GRAM_ZERO _ cut hc).mpr h)

/-- Every individual packed error contributes a noncancellable energy floor. -/
theorem packed_mass_sq_le_energy (M : HausdorffMomentData)
    (cut : ℕ → ℕ) (r m : ℕ) (hm : m < cut r) :
    (massDifference (packedMoment M r) (packedTarget M) m)^2 ≤
      2 * packedGramEnergy M cut r :=
  SINGLE_COORDINATE_SQUARE_LE_ENERGY (Finset.range (cut r)) _
    m (Finset.mem_range.mpr hm)

theorem packed_zero_line_moment (U : UniversalCompletedLFamily)
    (AX : MinimalAXInputs) (P : ApproximateSharpPresentation) (r : ℕ) :
    packedMoment (globalRepairedTower U AX P) r 0 =
      globalZeroDefect AX.AX_CAYLEY_STRUCTURAL U := by
  rfl

theorem packed_zero_line_target (U : UniversalCompletedLFamily)
    (AX : MinimalAXInputs) (P : ApproximateSharpPresentation) :
    packedTarget (globalRepairedTower U AX P) 0 = 0 := by
  rfl

theorem packed_goldbach_moment (U : UniversalCompletedLFamily)
    (AX : MinimalAXInputs) (P : ApproximateSharpPresentation) (r : ℕ) :
    packedMoment (globalRepairedTower U AX P) r 3 = goldbachPrefixIndicator r := by
  rfl

theorem packed_goldbach_target (U : UniversalCompletedLFamily)
    (AX : MinimalAXInputs) (P : ApproximateSharpPresentation) :
    packedTarget (globalRepairedTower U AX P) 3 = 1 := by
  rfl

/-- On the nonnegative unit interval the squash cannot shrink a defect by
more than a factor of two. -/
theorem half_le_squash_of_unit_interval (x : ℝ)
    (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    x / 2 ≤ squash x := by
  unfold squash
  rw [abs_of_nonneg h0]
  apply (le_div_iff₀ (by linarith : 0 < 1+x)).mpr
  nlinarith [mul_nonneg h0 (sub_nonneg.mpr h1)]

/-- A marked off-critical zero forces the energy to stay above d^2/8,
where d is its clipped literal Cayley defect. No cancellation from any
other sector can remove this obstruction. -/
theorem ZERO_WITNESS_FORCES_GRAM_FLOOR
    (U : UniversalCompletedLFamily) (AX : MinimalAXInputs)
    (P : ApproximateSharpPresentation) (cut : ℕ → ℕ) (r : ℕ)
    (hcut : 0 < cut r) (L : U.Object) (ρ : ℂ)
    (hρ : U.nontrivialZero L ρ) :
    (min 1 |AX.AX_CAYLEY_STRUCTURAL.cayleyDefect ρ.re|)^2 / 8 ≤
      packedGramEnergy (globalRepairedTower U AX P) cut r := by
  let d : ℝ := min 1 |AX.AX_CAYLEY_STRUCTURAL.cayleyDefect ρ.re|
  let g : ℝ := globalZeroDefect AX.AX_CAYLEY_STRUCTURAL U
  have hd0 : 0 ≤ d := le_min (by norm_num) (abs_nonneg _)
  have hdg : d ≤ g := clipped_zeroDefect_le_global AX.AX_CAYLEY_STRUCTURAL U L ρ hρ
  have hg0 : 0 ≤ g := globalZeroDefect_nonneg AX.AX_CAYLEY_STRUCTURAL U
  have hg1 : g ≤ 1 := globalZeroDefect_le_one AX.AX_CAYLEY_STRUCTURAL U
  have hs : d/2 ≤ squash g := by
    exact (by linarith : d/2 ≤ g/2).trans (half_le_squash_of_unit_interval g hg0 hg1)
  have hsq := mul_le_mul hs hs (by linarith : 0 ≤ d/2)
    (by linarith : 0 ≤ squash g)
  have h := packed_mass_sq_le_energy (globalRepairedTower U AX P) cut r 0 hcut
  unfold massDifference at h
  rw [packed_zero_line_moment, packed_zero_line_target] at h
  change (encodedMass 0 g - encodedMass 0 0)^2 ≤ _ at h
  have heq : encodedMass 0 g - encodedMass 0 0 = squash g := by
    simp [encodedMass, dyadicWeight, squash]
  rw [heq] at h
  change d^2 / 8 ≤ _
  nlinarith only [hsq, h]

theorem OFF_LINE_ZERO_PERSISTENT_GRAM_OBSTRUCTION
    (U : UniversalCompletedLFamily) (AX : MinimalAXInputs)
    (P : ApproximateSharpPresentation) (cut : ℕ → ℕ)
    (hc : Tendsto cut atTop atTop)
    (L : U.Object) (ρ : ℂ) (hρ : U.nontrivialZero L ρ)
    (hOff : ρ.re ≠ (1 : ℝ)/2) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ r : ℕ in atTop,
      c ≤ packedGramEnergy (globalRepairedTower U AX P) cut r := by
  let d : ℝ := min 1 |AX.AX_CAYLEY_STRUCTURAL.cayleyDefect ρ.re|
  have hne : AX.AX_CAYLEY_STRUCTURAL.cayleyDefect ρ.re ≠ 0 := by
    intro he
    exact hOff ((AX.AX_CAYLEY_STRUCTURAL.cayleyDefect_eq_zero_iff ρ.re).mp he)
  have hd : 0 < d := lt_min zero_lt_one (abs_pos.mpr hne)
  refine ⟨d^2/8, by positivity, ?_⟩
  filter_upwards [(tendsto_atTop.1 hc) 1] with r hr
  exact ZERO_WITNESS_FORCES_GRAM_FLOOR U AX P cut r (by omega) L ρ hρ

/-- Failure of a single eligible Goldbach input forces the binary prefix
coordinate to be zero at every later arithmetic cutoff. At packed index 3
the encoded discrepancy is -1/16, hence the energy floor is 1/512. -/
theorem GOLDBACH_FAILURE_FORCES_GRAM_FLOOR
    (U : UniversalCompletedLFamily) (AX : MinimalAXInputs)
    (P : ApproximateSharpPresentation) (cut : ℕ → ℕ)
    (r N : ℕ) (hcut : 3 < cut r) (hN : N ≤ r)
    (h4 : 4 ≤ N) (he : 2 ∣ N)
    (hFail : ¬ GoldbachConjecture.FiniteCore.HasPrimePair N) :
    (1 : ℝ)/512 ≤ packedGramEnergy (globalRepairedTower U AX P) cut r := by
  have hbad : ¬ GoldbachValidUpTo r := by
    intro h
    exact hFail (GoldbachConjecture.FiniteCore.pair_of_weightedCount_pos (h N hN h4 he))
  have hind : goldbachPrefixIndicator r = 0 := by
    classical
    simp [goldbachPrefixIndicator, hbad]
  have h := packed_mass_sq_le_energy (globalRepairedTower U AX P) cut r 3 hcut
  unfold massDifference at h
  rw [packed_goldbach_moment, packed_goldbach_target, hind] at h
  norm_num [encodedMass, dyadicWeight, squash] at h
  linarith

theorem GOLDBACH_FAILURE_PERSISTENT_GRAM_OBSTRUCTION
    (U : UniversalCompletedLFamily) (AX : MinimalAXInputs)
    (P : ApproximateSharpPresentation) (cut : ℕ → ℕ)
    (hc : Tendsto cut atTop atTop)
    (N : ℕ) (h4 : 4 ≤ N) (he : 2 ∣ N)
    (hFail : ¬ GoldbachConjecture.FiniteCore.HasPrimePair N) :
    ∀ᶠ r : ℕ in atTop,
      (1 : ℝ)/512 ≤ packedGramEnergy (globalRepairedTower U AX P) cut r := by
  filter_upwards [(tendsto_atTop.1 hc) 4, eventually_ge_atTop N] with r hcut hN
  exact GOLDBACH_FAILURE_FORCES_GRAM_FLOOR U AX P cut r N
    (by omega) hN h4 he hFail

/-- Even cofinal smallness of this energy rules out the two persistent
obstructions. No claim is made that cofinal smallness gives full affine
or sharp AHVRPNT convergence. -/
theorem COFINAL_GRAM_SMALLNESS_TO_RH_AND_GOLDBACH
    (U : UniversalCompletedLFamily) (AX : MinimalAXInputs)
    (P : ApproximateSharpPresentation) (cut : ℕ → ℕ)
    (hc : Tendsto cut atTop atTop)
    (h : ∀ ε : ℝ, 0 < ε → ∀ R : ℕ, ∃ r : ℕ, R ≤ r ∧
      packedGramEnergy (globalRepairedTower U AX P) cut r < ε) :
    UNIVERSAL_RH_PLUS U ∧ GoldbachConjecture.FiniteCore.StrongGoldbach := by
  constructor
  · intro L ρ hρ
    by_contra hOff
    obtain ⟨c, hc0, hfloor⟩ :=
      OFF_LINE_ZERO_PERSISTENT_GRAM_OBSTRUCTION U AX P cut hc L ρ hρ hOff
    obtain ⟨R, hR⟩ := eventually_atTop.1 hfloor
    obtain ⟨r, hr, hsmall⟩ := h c hc0 R
    exact (not_lt_of_ge (hR r hr)) hsmall
  · intro N h4 he
    by_contra hFail
    have hfloor := GOLDBACH_FAILURE_PERSISTENT_GRAM_OBSTRUCTION U AX P cut hc N h4 he hFail
    obtain ⟨R, hR⟩ := eventually_atTop.1 hfloor
    obtain ⟨r, hr, hsmall⟩ := h (1/512) (by norm_num) R
    exact (not_lt_of_ge (hR r hr)) hsmall

/-- Full fixed-height probe energy, with no truncation-budget argument. -/
def ObservableGramMasterRoot (M : HausdorffMomentData) : Prop :=
  Tendsto (fun r => IndependentObservableGramEnergy.observableEnergy
    (packedMoment M r) (packedTarget M)) atTop (𝓝 0)

theorem NATIVE_CAYLEY_MASTER_IFF_OBSERVABLE_GRAM_ZERO
    (U : UniversalCompletedLFamily) (P : ApproximateSharpPresentation) :
    MASTER_FORMULATION_AHVR_MINIMAL U NATIVE_CAYLEY_MINIMAL_AX_INPUTS ↔
      ObservableGramMasterRoot
        (globalRepairedTower U NATIVE_CAYLEY_MINIMAL_AX_INPUTS P) := by
  let M := globalRepairedTower U NATIVE_CAYLEY_MINIMAL_AX_INPUTS P
  exact (NATIVE_CAYLEY_MASTER_IFF_GRAM_ZERO U P id tendsto_id).trans
    (IndependentObservableGramEnergy.OBSERVABLE_ZERO_IFF_MOVING_GRAM_ZERO
      id tendsto_id (packedMoment M) (packedTarget M)).symm

theorem NATIVE_CAYLEY_OBSERVABLE_GRAM_ZERO_MASTER_AND_CHALLENGERS
    (U : UniversalCompletedLFamily) (P : ApproximateSharpPresentation)
    (h : ObservableGramMasterRoot
      (globalRepairedTower U NATIVE_CAYLEY_MINIMAL_AX_INPUTS P)) :
    MASTER_PACKAGE_MINIMAL_AX U NATIVE_CAYLEY_MINIMAL_AX_INPUTS
      (normalizedRepresentations
        (globalRepairedTower U NATIVE_CAYLEY_MINIMAL_AX_INPUTS P)) ∧ CHALLENGERS U := by
  let M := globalRepairedTower U NATIVE_CAYLEY_MINIMAL_AX_INPUTS P
  apply NATIVE_CAYLEY_GRAM_ZERO_MASTER_AND_CHALLENGERS U P id tendsto_id
  exact (IndependentObservableGramEnergy.OBSERVABLE_ZERO_IFF_MOVING_GRAM_ZERO
    id tendsto_id (packedMoment M) (packedTarget M)).mp h

#print axioms NATIVE_CAYLEY_MASTER_IFF_OBSERVABLE_GRAM_ZERO
#print axioms NATIVE_CAYLEY_OBSERVABLE_GRAM_ZERO_MASTER_AND_CHALLENGERS

#print axioms NATIVE_CAYLEY_GRAM_ZERO_MASTER_AND_CHALLENGERS
#print axioms ZERO_WITNESS_FORCES_GRAM_FLOOR
#print axioms OFF_LINE_ZERO_PERSISTENT_GRAM_OBSTRUCTION
#print axioms GOLDBACH_FAILURE_FORCES_GRAM_FLOOR
#print axioms COFINAL_GRAM_SMALLNESS_TO_RH_AND_GOLDBACH

end MasterPackage.IndependentGramMasterObstructions
