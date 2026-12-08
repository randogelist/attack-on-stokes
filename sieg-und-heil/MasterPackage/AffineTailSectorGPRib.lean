import MasterPackage.GoldbachSectorGPRib

set_option autoImplicit false
noncomputable section

open Filter
open scoped Topology

namespace MasterPackage.AffineTailSectorGPRib

open SectorIdentity
open SectorIdentityMinimal
open GPTraceMomentRib
open MomentBKQRRib
open CanonicalGPHVRRib
open ChallengerDefinitions
open GoldbachSectorGPRib

/-!
# Theoremic affine-tail AHVR/GP rib

A GP moment index encodes one finite affine system and one requested lower
radius.  At cutoff `X`, the corresponding trace coordinate is one exactly when
the decoded eligible system has a simultaneous prime hit in `[R,X]`.

The finite-window affine-tail sector is equivalent to convergence of every such
coordinate to one.  Invalid and ineligible task codes are assigned the constant
one sequence, so the trace imposes exactly the intended eligible obligations.
-/

/-- Encode one affine system and lower radius as a GP moment index. -/
def affineTailTaskCode
    (S : FiniteAffineSystem) (R : ℕ) : ℕ :=
  Nat.pair (Encodable.encode S) R

/-- Decode the affine-system component of one GP moment index. -/
def decodedAffineSystem
    (task : ℕ) : Option FiniteAffineSystem :=
  Encodable.decode (Nat.unpair task).1

/-- Decode the lower-radius component of one GP moment index. -/
def decodedAffineRadius (task : ℕ) : ℕ :=
  (Nat.unpair task).2

@[simp] theorem decodedAffineSystem_taskCode
    (S : FiniteAffineSystem) (R : ℕ) :
    decodedAffineSystem (affineTailTaskCode S R) = some S := by
  simp [decodedAffineSystem, affineTailTaskCode, Nat.unpair_pair]

@[simp] theorem decodedAffineRadius_taskCode
    (S : FiniteAffineSystem) (R : ℕ) :
    decodedAffineRadius (affineTailTaskCode S R) = R := by
  simp [decodedAffineRadius, affineTailTaskCode, Nat.unpair_pair]

/-- One simultaneous-prime hit in the decoded finite tail window. -/
def AffinePatternInWindow
    (S : FiniteAffineSystem) (R X : ℕ) : Prop :=
  ∃ n : ℕ, R ≤ n ∧ n ≤ X ∧ S.PrimePatternAt n

/-- Binary finite-window trace at one encoded affine task. -/
noncomputable def affineTailIndicator
    (task X : ℕ) : ℝ := by
  classical
  exact match decodedAffineSystem task with
  | none => 1
  | some S =>
      if S.Eligible then
        if AffinePatternInWindow S (decodedAffineRadius task) X then 1 else 0
      else
        1

/-- GP trace data carrying all encoded affine-tail tasks. -/
noncomputable def affineTailTraceData : GPTraceMomentData where
  traceMoment := fun sector X task =>
    match sector with
    | .affineTail => affineTailIndicator task X
    | _ => 0
  targetTraceMoment := fun sector _task =>
    match sector with
    | .affineTail => 1
    | _ => 0

/-- Positive finite-window counts make every encoded task converge to one. -/
theorem AFFINE_TAIL_SECTOR_TO_TRACE
    (h : ArithmeticSpecialisations.AffineTailPrimeCountPositiveSector) :
    GPTraceMomentAt affineTailTraceData .affineTail := by
  classical
  intro task
  change
    Tendsto (fun X : ℕ => affineTailIndicator task X)
      atTop (𝓝 (1 : ℝ))
  cases hdecode : decodedAffineSystem task with
  | none =>
      apply tendsto_const_nhds.congr'
      exact Filter.Eventually.of_forall (fun X => by
        simp [affineTailIndicator, hdecode])
  | some S =>
      by_cases hEligible : S.Eligible
      · obtain ⟨X₀, _hRX₀, hcount⟩ :=
          h S hEligible (decodedAffineRadius task)
        have hcard :
            0 < ((Finset.Icc (decodedAffineRadius task) X₀).filter
              (fun n => S.PrimePatternAt n)).card := by
          simpa [ArithmeticSpecialisations.affineTailPrimePatternCount] using hcount
        have hnonempty :
            ((Finset.Icc (decodedAffineRadius task) X₀).filter
              (fun n => S.PrimePatternAt n)).Nonempty :=
          Finset.card_pos.mp hcard
        obtain ⟨n, hn⟩ := hnonempty
        have hmem := Finset.mem_filter.mp hn
        have hinterval := Finset.mem_Icc.mp hmem.1
        apply tendsto_const_nhds.congr'
        filter_upwards [eventually_ge_atTop X₀] with X hX
        have hpattern :
            AffinePatternInWindow S (decodedAffineRadius task) X :=
          ⟨n, hinterval.1, hinterval.2.trans hX, hmem.2⟩
        simp [affineTailIndicator, hdecode, hEligible, hpattern]
      · apply tendsto_const_nhds.congr'
        exact Filter.Eventually.of_forall (fun X => by
          simp [affineTailIndicator, hdecode, hEligible])

/-- Convergence of every encoded finite-window trace recovers the sector law. -/
theorem AFFINE_TAIL_TRACE_TO_SECTOR
    (h : GPTraceMomentAt affineTailTraceData .affineTail) :
    ArithmeticSpecialisations.AffineTailPrimeCountPositiveSector := by
  classical
  intro S hEligible R
  let task : ℕ := affineTailTaskCode S R
  have hlim :
      Tendsto (fun X : ℕ => affineTailIndicator task X)
        atTop (𝓝 (1 : ℝ)) := by
    simpa [affineTailTraceData] using h task
  obtain ⟨K, hK⟩ :=
    (Metric.tendsto_atTop.mp hlim) (1 / 2 : ℝ) (by norm_num)
  let X : ℕ := max R K
  have hXK : K ≤ X := by
    dsimp [X]
    exact le_max_right _ _
  have hdist := hK X hXK
  have hpattern : AffinePatternInWindow S R X := by
    by_contra hnot
    have hzero : affineTailIndicator task X = 0 := by
      simp [
        affineTailIndicator,
        task,
        hEligible,
        hnot
      ]
    have hfalse : dist (0 : ℝ) 1 < (1 / 2 : ℝ) := by
      simpa [hzero] using hdist
    norm_num [Real.dist_eq] at hfalse
  rcases hpattern with ⟨n, hRn, hnX, hprime⟩
  refine ⟨X, le_max_left R K, ?_⟩
  unfold ArithmeticSpecialisations.affineTailPrimePatternCount
  apply Finset.card_pos.mpr
  refine ⟨n, Finset.mem_filter.mpr ⟨?_, hprime⟩⟩
  exact Finset.mem_Icc.mpr ⟨hRn, hnX⟩

/-- The finite affine-tail sector is exactly its explicit GP trace law. -/
theorem AFFINE_TAIL_SECTOR_IFF_TRACE :
    ArithmeticSpecialisations.AffineTailPrimeCountPositiveSector ↔
      GPTraceMomentAt affineTailTraceData .affineTail :=
  ⟨AFFINE_TAIL_SECTOR_TO_TRACE, AFFINE_TAIL_TRACE_TO_SECTOR⟩

/-- Exact identification of an arbitrary common Hausdorff tower with the affine-tail trace. -/
structure AffineTailHausdorffIdentification
    (M : HausdorffMomentData) : Prop where
  moment_eq :
    ∀ X task,
      M.moment .affineTail X task = affineTailIndicator task X
  target_eq :
    ∀ task,
      M.targetMoment .affineTail task = 1

/-- The explicit affine-tail trace and an identified canonical GP carrier agree. -/
theorem AFFINE_TAIL_TRACE_IFF_CANONICAL_GP
    (M : HausdorffMomentData)
    (I : AffineTailHausdorffIdentification M) :
    GPTraceMomentAt affineTailTraceData .affineTail ↔
      GPTraceMomentAt (gpTraceDataOfHausdorff M) .affineTail := by
  constructor
  · intro h task
    have ht := h task
    simpa only [
      affineTailTraceData,
      gpTraceDataOfHausdorff,
      I.moment_eq,
      I.target_eq
    ] using ht
  · intro h task
    have ht := h task
    simpa only [
      affineTailTraceData,
      gpTraceDataOfHausdorff,
      I.moment_eq,
      I.target_eq
    ] using ht

/--
Override the affine-tail coordinate in the already combined twin/Goldbach tower.
The zero-line, one-point and affine-correlation coordinates remain from `M`.
-/
noncomputable def hausdorffWithArithmeticTraces
    (M : HausdorffMomentData) : HausdorffMomentData where
  moment := fun sector X task =>
    match sector with
    | .affineTail => affineTailIndicator task X
    | _ => (hausdorffWithTwinAndGoldbach M).moment sector X task
  targetMoment := fun sector task =>
    match sector with
    | .affineTail => 1
    | _ => (hausdorffWithTwinAndGoldbach M).targetMoment sector task

/-- The fully arithmetic tower has the explicit affine-tail coordinates. -/
def arithmeticAffineTailIdentification
    (M : HausdorffMomentData) :
    AffineTailHausdorffIdentification (hausdorffWithArithmeticTraces M) where
  moment_eq := by
    intro X task
    rfl
  target_eq := by
    intro task
    rfl

/-- The fully arithmetic tower retains the explicit future-twin coordinates. -/
def arithmeticTwinIdentification
    (M : HausdorffMomentData) :
    TwinSectorGPRib.TwinTailHausdorffIdentification
      (hausdorffWithArithmeticTraces M) where
  moment_eq := by
    intro X task
    rfl
  target_eq := by
    intro task
    rfl

/-- The fully arithmetic tower retains the explicit Goldbach coordinates. -/
def arithmeticGoldbachIdentification
    (M : HausdorffMomentData) :
    GoldbachPrefixHausdorffIdentification
      (hausdorffWithArithmeticTraces M) where
  moment_eq := by
    intro X task
    rfl
  target_eq := by
    intro task
    rfl

/-- The affine-tail sector is theoremic in the arithmetic canonical tower. -/
theorem AHVR_AFFINE_TAIL_IFF_ARITHMETIC_CANONICAL_GP
    (U : LanglandsAssembly.UniversalCompletedLFamily)
    (AX : MinimalAXInputs)
    (M : HausdorffMomentData) :
    AHVRSectorStatementMinimal U AX .affineTail ↔
      GPTraceMomentAt
        (gpTraceDataOfHausdorff (hausdorffWithArithmeticTraces M))
        .affineTail := by
  change ArithmeticSpecialisations.AffineTailPrimeCountPositiveSector ↔
    GPTraceMomentAt
      (gpTraceDataOfHausdorff (hausdorffWithArithmeticTraces M))
      .affineTail
  exact
    AFFINE_TAIL_SECTOR_IFF_TRACE.trans
      (AFFINE_TAIL_TRACE_IFF_CANONICAL_GP
        (hausdorffWithArithmeticTraces M)
        (arithmeticAffineTailIdentification M))

/-- The twin sector remains theoremic in the arithmetic canonical tower. -/
theorem AHVR_TWIN_IFF_ARITHMETIC_CANONICAL_GP
    (U : LanglandsAssembly.UniversalCompletedLFamily)
    (AX : MinimalAXInputs)
    (M : HausdorffMomentData) :
    AHVRSectorStatementMinimal U AX .twinPair ↔
      GPTraceMomentAt
        (gpTraceDataOfHausdorff (hausdorffWithArithmeticTraces M))
        .twinPair :=
  TwinSectorGPRib.AHVR_TWIN_IFF_CANONICAL_GP
    U AX (hausdorffWithArithmeticTraces M)
    (arithmeticTwinIdentification M)

/-- The Goldbach sector remains theoremic in the arithmetic canonical tower. -/
theorem AHVR_GOLDBACH_IFF_ARITHMETIC_CANONICAL_GP
    (U : LanglandsAssembly.UniversalCompletedLFamily)
    (AX : MinimalAXInputs)
    (M : HausdorffMomentData) :
    AHVRSectorStatementMinimal U AX .goldbachReflection ↔
      GPTraceMomentAt
        (gpTraceDataOfHausdorff (hausdorffWithArithmeticTraces M))
        .goldbachReflection := by
  change ArithmeticSpecialisations.GoldbachAllRangeWeightedPositiveSector ↔
    GPTraceMomentAt
      (gpTraceDataOfHausdorff (hausdorffWithArithmeticTraces M))
      .goldbachReflection
  exact
    GOLDBACH_SECTOR_IFF_PREFIX_TRACE.trans
      (GOLDBACH_TRACE_IFF_CANONICAL_GP
        (hausdorffWithArithmeticTraces M)
        (arithmeticGoldbachIdentification M))

#print axioms MasterPackage.AffineTailSectorGPRib.AFFINE_TAIL_SECTOR_IFF_TRACE
#print axioms MasterPackage.AffineTailSectorGPRib.AFFINE_TAIL_TRACE_IFF_CANONICAL_GP
#print axioms MasterPackage.AffineTailSectorGPRib.AHVR_AFFINE_TAIL_IFF_ARITHMETIC_CANONICAL_GP
#print axioms MasterPackage.AffineTailSectorGPRib.AHVR_TWIN_IFF_ARITHMETIC_CANONICAL_GP
#print axioms MasterPackage.AffineTailSectorGPRib.AHVR_GOLDBACH_IFF_ARITHMETIC_CANONICAL_GP

end MasterPackage.AffineTailSectorGPRib
