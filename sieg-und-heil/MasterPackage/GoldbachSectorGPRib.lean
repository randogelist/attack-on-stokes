import MasterPackage.TwinSectorGPRib

set_option autoImplicit false
noncomputable section

open Filter
open scoped Topology

namespace MasterPackage.GoldbachSectorGPRib

open SectorIdentity
open SectorIdentityMinimal
open GPTraceMomentRib
open MomentBKQRRib
open CanonicalGPHVRRib
open TwinSectorGPRib

/-!
# Theoremic Goldbach-sector AHVR/GP rib

The all-range Goldbach sector is naturally a convergence statement.  At cutoff
`R`, `goldbachPrefixIndicator R` is one exactly when every eligible even input
up to `R` has positive project-native weighted count.  The indicator converges
to one exactly when the all-range statement holds: any failed input would keep
every later prefix indicator equal to zero.
-/

/-- Goldbach weighted positivity holds for every eligible input up to `R`. -/
def GoldbachValidUpTo (R : ℕ) : Prop :=
  ∀ N : ℕ, N ≤ R → 4 ≤ N → 2 ∣ N →
    0 < GoldbachConjecture.FiniteCore.weightedCount N

/-- Binary prefix-validity readout. -/
noncomputable def goldbachPrefixIndicator (R : ℕ) : ℝ := by
  classical
  exact if GoldbachValidUpTo R then 1 else 0

@[simp] theorem goldbachPrefixIndicator_eq_one_iff (R : ℕ) :
    goldbachPrefixIndicator R = 1 ↔ GoldbachValidUpTo R := by
  classical
  unfold goldbachPrefixIndicator
  by_cases h : GoldbachValidUpTo R <;> simp [h]

/-- GP trace data whose Goldbach coordinate is the prefix-validity indicator. -/
noncomputable def goldbachPrefixTraceData : GPTraceMomentData where
  traceMoment := fun sector r _m =>
    match sector with
    | .goldbachReflection => goldbachPrefixIndicator r
    | _ => 0
  targetTraceMoment := fun sector _m =>
    match sector with
    | .goldbachReflection => 1
    | _ => 0

/-- The all-range Goldbach sector makes every prefix indicator equal to one. -/
theorem GOLDBACH_SECTOR_TO_PREFIX_TRACE
    (h : ArithmeticSpecialisations.GoldbachAllRangeWeightedPositiveSector) :
    GPTraceMomentAt goldbachPrefixTraceData .goldbachReflection := by
  have hprefix : ∀ R : ℕ, GoldbachValidUpTo R := by
    intro R N _hNR h4 heven
    exact h N h4 heven
  intro m
  have hseq :
      (fun r : ℕ =>
        goldbachPrefixTraceData.traceMoment .goldbachReflection r m) =
        (fun _ : ℕ => (1 : ℝ)) := by
    funext r
    simp [goldbachPrefixTraceData, goldbachPrefixIndicator, hprefix r]
  rw [hseq]
  simpa [goldbachPrefixTraceData] using
    (tendsto_const_nhds :
      Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 (1 : ℝ)))

/-- Convergence of prefix validity to one gives positivity at every eligible input. -/
theorem PREFIX_TRACE_TO_GOLDBACH_SECTOR
    (h : GPTraceMomentAt goldbachPrefixTraceData .goldbachReflection) :
    ArithmeticSpecialisations.GoldbachAllRangeWeightedPositiveSector := by
  intro N h4 heven
  have hlim :
      Tendsto goldbachPrefixIndicator atTop (𝓝 (1 : ℝ)) := by
    simpa [goldbachPrefixTraceData] using h 0
  obtain ⟨K, hK⟩ :=
    (Metric.tendsto_atTop.mp hlim) (1 / 2 : ℝ) (by norm_num)
  let R : ℕ := max N K
  have hRK : K ≤ R := by
    dsimp [R]
    exact le_max_right _ _
  have hdist := hK R hRK
  have hvalid : GoldbachValidUpTo R := by
    by_contra hnot
    have hzero : goldbachPrefixIndicator R = 0 := by
      simp [goldbachPrefixIndicator, hnot]
    have hfalse : dist (0 : ℝ) 1 < (1 / 2 : ℝ) := by
      simpa [hzero] using hdist
    norm_num [Real.dist_eq] at hfalse
  exact hvalid N (le_max_left N K) h4 heven

/-- The literal all-range sector is exactly convergence of the prefix GP trace. -/
theorem GOLDBACH_SECTOR_IFF_PREFIX_TRACE :
    ArithmeticSpecialisations.GoldbachAllRangeWeightedPositiveSector ↔
      GPTraceMomentAt goldbachPrefixTraceData .goldbachReflection :=
  ⟨GOLDBACH_SECTOR_TO_PREFIX_TRACE, PREFIX_TRACE_TO_GOLDBACH_SECTOR⟩

/-- Exact identification of an arbitrary common Hausdorff tower with the Goldbach trace. -/
structure GoldbachPrefixHausdorffIdentification
    (M : HausdorffMomentData) : Prop where
  moment_eq :
    ∀ r m,
      M.moment .goldbachReflection r m = goldbachPrefixIndicator r
  target_eq :
    ∀ m,
      M.targetMoment .goldbachReflection m = 1

/-- The explicit Goldbach trace and an identified canonical GP carrier agree. -/
theorem GOLDBACH_TRACE_IFF_CANONICAL_GP
    (M : HausdorffMomentData)
    (I : GoldbachPrefixHausdorffIdentification M) :
    GPTraceMomentAt goldbachPrefixTraceData .goldbachReflection ↔
      GPTraceMomentAt (gpTraceDataOfHausdorff M) .goldbachReflection := by
  constructor
  · intro h m
    have hm := h m
    simpa only [
      goldbachPrefixTraceData,
      gpTraceDataOfHausdorff,
      I.moment_eq,
      I.target_eq
    ] using hm
  · intro h m
    have hm := h m
    simpa only [
      goldbachPrefixTraceData,
      gpTraceDataOfHausdorff,
      I.moment_eq,
      I.target_eq
    ] using hm

/--
Override the twin and Goldbach coordinates of a common Hausdorff tower by their
literal arithmetic traces.  The remaining four sector coordinates are retained
from `M`.
-/
noncomputable def hausdorffWithTwinAndGoldbach
    (M : HausdorffMomentData) : HausdorffMomentData where
  moment := fun sector r m =>
    match sector with
    | .goldbachReflection => goldbachPrefixIndicator r
    | _ => (hausdorffWithTwinTail M).moment sector r m
  targetMoment := fun sector m =>
    match sector with
    | .goldbachReflection => 1
    | _ => (hausdorffWithTwinTail M).targetMoment sector m

/-- The combined tower retains the explicit future-twin coordinates. -/
def combinedTwinIdentification
    (M : HausdorffMomentData) :
    TwinTailHausdorffIdentification (hausdorffWithTwinAndGoldbach M) where
  moment_eq := by
    intro r m
    rfl
  target_eq := by
    intro m
    rfl

/-- The combined tower has the explicit Goldbach prefix coordinates. -/
def combinedGoldbachIdentification
    (M : HausdorffMomentData) :
    GoldbachPrefixHausdorffIdentification
      (hausdorffWithTwinAndGoldbach M) where
  moment_eq := by
    intro r m
    rfl
  target_eq := by
    intro m
    rfl

/-- The twin sector is theoremic in the combined canonical tower. -/
theorem AHVR_TWIN_IFF_COMBINED_CANONICAL_GP
    (U : LanglandsAssembly.UniversalCompletedLFamily)
    (AX : MinimalAXInputs)
    (M : HausdorffMomentData) :
    AHVRSectorStatementMinimal U AX .twinPair ↔
      GPTraceMomentAt
        (gpTraceDataOfHausdorff (hausdorffWithTwinAndGoldbach M))
        .twinPair :=
  TwinSectorGPRib.AHVR_TWIN_IFF_CANONICAL_GP
    U AX (hausdorffWithTwinAndGoldbach M)
    (combinedTwinIdentification M)

/-- The Goldbach sector is theoremic in the combined canonical tower. -/
theorem AHVR_GOLDBACH_IFF_COMBINED_CANONICAL_GP
    (U : LanglandsAssembly.UniversalCompletedLFamily)
    (AX : MinimalAXInputs)
    (M : HausdorffMomentData) :
    AHVRSectorStatementMinimal U AX .goldbachReflection ↔
      GPTraceMomentAt
        (gpTraceDataOfHausdorff (hausdorffWithTwinAndGoldbach M))
        .goldbachReflection := by
  change ArithmeticSpecialisations.GoldbachAllRangeWeightedPositiveSector ↔
    GPTraceMomentAt
      (gpTraceDataOfHausdorff (hausdorffWithTwinAndGoldbach M))
      .goldbachReflection
  exact
    GOLDBACH_SECTOR_IFF_PREFIX_TRACE.trans
      (GOLDBACH_TRACE_IFF_CANONICAL_GP
        (hausdorffWithTwinAndGoldbach M)
        (combinedGoldbachIdentification M))

#print axioms MasterPackage.GoldbachSectorGPRib.GOLDBACH_SECTOR_IFF_PREFIX_TRACE
#print axioms MasterPackage.GoldbachSectorGPRib.GOLDBACH_TRACE_IFF_CANONICAL_GP
#print axioms MasterPackage.GoldbachSectorGPRib.AHVR_TWIN_IFF_COMBINED_CANONICAL_GP
#print axioms MasterPackage.GoldbachSectorGPRib.AHVR_GOLDBACH_IFF_COMBINED_CANONICAL_GP

end MasterPackage.GoldbachSectorGPRib
