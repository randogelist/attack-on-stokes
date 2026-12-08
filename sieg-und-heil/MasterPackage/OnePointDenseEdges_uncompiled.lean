import MasterPackage.OnePointSectorGPRib

set_option autoImplicit false
noncomputable section

open Filter
open scoped Topology

namespace MasterPackage.OnePointDenseEdges_uncompiled

open LanglandsAssembly
open AHVRPNTSharpCutoff AHVRPNTATierToSharp
open OnePointSectorGPRib GPTraceMomentRib SectorIdentity

/-! SOURCE ONLY — UNCOMPILED.
Replace exact countable representation of all real-valued test statistics
by approximate matching, eventually uniformly in the cutoff. The analytic
approximation estimate is explicit. No exact enumeration of all tests is
assumed and no standing reconstruction axiom is used in the proof text. -/

theorem literalZeroStatistic_nonnegative
    (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
    (f : TestFunction) (hf : ∀ t : ℝ, 0 ≤ f t) :
    0 ≤ AHVRPNTSharpCutoff.zeroStatistic χ f := by
  unfold AHVRPNTSharpCutoff.zeroStatistic
  exact tsum_nonneg (fun t => mul_nonneg (Nat.cast_nonneg _) (hf t))

/-- The converse lift is constructed from the literal sharp law, not assumed. -/
def characterwiseEndpointOfSharp
    (h : AHVRPNT_UNCONDITIONAL) : CharacterwiseSharpAHVRPNTEndpoint where
  endpoint := fun q _inst χ hχ => {
    primeStatistic := AHVRPNTSharpCutoff.primeStatistic χ
    zeroStatistic := AHVRPNTSharpCutoff.zeroStatistic χ
    reconstruction := h q χ hχ
    positiveZeroStatistic := literalZeroStatistic_nonnegative q χ
  }
  prime_identification := by intros; rfl
  zero_identification := by intros; rfl

theorem SHARP_LIFT_IFF_LITERAL_AHVRPNT :
    SharpLiftConditions ↔ AHVRPNT_UNCONDITIONAL :=
  ⟨AHVRPNT_SHARP_OF_A_TIER_LIFT_CONDITIONS,
    fun h => ⟨characterwiseEndpointOfSharp h⟩⟩

/-- Approximate both literal statistics on a single presented test task.
The prime approximation is eventually uniform over the remaining cutoffs. -/
structure ApproximateTaskPresentation where
  task : ℕ → PrimitiveSharpTask
  approximate : ∀ (T : PrimitiveSharpTask) (ε : ℝ), 0 < ε →
    ∃ j N : ℕ,
      dist (task j).zeroStatistic T.zeroStatistic < ε ∧
      ∀ X : ℕ, N ≤ X →
        dist (T.primeStatistic X) ((task j).primeStatistic X) < ε

def approximateOnePointTraceData (P : ApproximateTaskPresentation) :
    GPTraceMomentData where
  traceMoment := fun s X j =>
    match s with
    | .onePoint => (P.task j).primeStatistic X
    | _ => 0
  targetTraceMoment := fun s j =>
    match s with
    | .onePoint => (P.task j).zeroStatistic
    | _ => 0

/-- Three-error argument: approximate source, converge on one task, approximate
target. This does not require the exact uncountable equality presentation. -/
theorem DENSE_TASK_GP_TO_ANY_TASK
    (P : ApproximateTaskPresentation)
    (h : GPTraceMomentAt (approximateOnePointTraceData P) .onePoint)
    (T : PrimitiveSharpTask) :
    Tendsto T.primeStatistic atTop (𝓝 T.zeroStatistic) := by
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  obtain ⟨j, N, hz, hp⟩ := P.approximate T (ε / 3) (by linarith)
  have hj : Tendsto (P.task j).primeStatistic atTop
      (𝓝 (P.task j).zeroStatistic) := by
    simpa [approximateOnePointTraceData] using h j
  obtain ⟨M, hM⟩ := (Metric.tendsto_atTop.mp hj) (ε / 3) (by linarith)
  refine ⟨max N M, ?_⟩
  intro X hX
  have ha := hp X (le_trans (le_max_left N M) hX)
  have hb := hM X (le_trans (le_max_right N M) hX)
  calc
    dist (T.primeStatistic X) T.zeroStatistic ≤
        dist (T.primeStatistic X) ((P.task j).primeStatistic X) +
          dist ((P.task j).primeStatistic X) T.zeroStatistic :=
      dist_triangle _ _ _
    _ ≤ dist (T.primeStatistic X) ((P.task j).primeStatistic X) +
          (dist ((P.task j).primeStatistic X) (P.task j).zeroStatistic +
            dist (P.task j).zeroStatistic T.zeroStatistic) := by
      have htri :
          dist ((P.task j).primeStatistic X) T.zeroStatistic ≤
            dist ((P.task j).primeStatistic X) (P.task j).zeroStatistic +
              dist (P.task j).zeroStatistic T.zeroStatistic :=
        dist_triangle _ _ _
      linarith
    _ < ε := by linarith

theorem DENSE_TASK_GP_TO_LITERAL_AHVRPNT
    (P : ApproximateTaskPresentation)
    (h : GPTraceMomentAt (approximateOnePointTraceData P) .onePoint) :
    AHVRPNT_UNCONDITIONAL := by
  intro q _ χ hχ f
  change Tendsto
    (fun X : ℕ => sharpPrimeStatistic q (NeZero.ne q) χ X f)
    atTop (𝓝 (sharpZeroStatistic q (NeZero.ne q) χ f))
  exact DENSE_TASK_GP_TO_ANY_TASK P h
    ⟨q, NeZero.ne q, χ, hχ, f⟩

theorem LITERAL_AHVRPNT_TO_DENSE_TASK_GP
    (P : ApproximateTaskPresentation) (h : AHVRPNT_UNCONDITIONAL) :
    GPTraceMomentAt (approximateOnePointTraceData P) .onePoint := by
  intro j
  simpa [approximateOnePointTraceData] using
    (P.task j).reconstruction (characterwiseEndpointOfSharp h)

theorem DENSE_ONE_POINT_GP_IFF_LITERAL_AHVRPNT
    (P : ApproximateTaskPresentation) :
    GPTraceMomentAt (approximateOnePointTraceData P) .onePoint ↔
      AHVRPNT_UNCONDITIONAL :=
  ⟨DENSE_TASK_GP_TO_LITERAL_AHVRPNT P, LITERAL_AHVRPNT_TO_DENSE_TASK_GP P⟩

theorem DENSE_ONE_POINT_GP_IFF_SHARP_LIFT
    (P : ApproximateTaskPresentation) :
    GPTraceMomentAt (approximateOnePointTraceData P) .onePoint ↔
      SharpLiftConditions :=
  (DENSE_ONE_POINT_GP_IFF_LITERAL_AHVRPNT P).trans
    SHARP_LIFT_IFF_LITERAL_AHVRPNT.symm

end MasterPackage.OnePointDenseEdges_uncompiled
