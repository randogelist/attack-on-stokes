import MasterPackage.ScalarDefectEdges_uncompiled
import MasterPackage.HerglotzBoundaryEdges_uncompiled
import MasterPackage.RepairedFourSectorMaster_uncompiled
import MasterPackage.AffineSingularSeriesConvergenceV34_uncompiled

set_option autoImplicit false
noncomputable section

open Filter
open scoped Topology

namespace MasterPackage.RepairedScalarMasterEdges_uncompiled

open LanglandsAssembly SectorIdentity SectorIdentityMinimal
open GPTraceMomentRib MomentBKQRRib CanonicalGPHVRRib FiveFormulations
open ScalarDefectEdges_uncompiled HerglotzBoundaryEdges_uncompiled
open IndependentDenseOnePointEdges RepairedFourSectorMaster_uncompiled
open ZeroLineSectorGPRib GenuineHerglotz LocalInterpolationSeriesEdges_uncompiled
open AffineSingularSeriesConvergenceV34 NativeCayleyMinimalAX

/-! SOURCE ONLY — UNCOMPILED.
Integrates the concurrently prepared V34 affine convergence and repaired
four-sector master. Unlike the older three-coordinate scalar theorem this
does not take a character-wise reconstruction endpoint as data. All four
literal roots are counted, including one-point. The zero presentation and
statistical approximation are still explicit data; the local interpolation
and boundary approximation are additional hypotheses for the Herglotz face.
Every imported candidate also needs its own native check. -/

def fourSectorDefect (G : GPTraceMomentData) (r : ℕ) : ℝ :=
  threeSectorDefect G r + sectorDefect G .onePoint r

private theorem sector_nonneg (G : GPTraceMomentData) (s : MasterSector)
    (r : ℕ) : 0 ≤ sectorDefect G s r :=
  countableDefect_nonneg (G.traceMoment s) (G.targetTraceMoment s) r

private theorem three_nonneg (G : GPTraceMomentData) (r : ℕ) :
    0 ≤ threeSectorDefect G r := by
  unfold threeSectorDefect
  exact add_nonneg
    (add_nonneg (sector_nonneg G .zeroLine r)
      (sector_nonneg G .affineCorrelation r))
    (sector_nonneg G .goldbachReflection r)

private theorem dominated_zero_limit (f g : ℕ → ℝ)
    (hf : ∀ r, 0 ≤ f r) (hfg : ∀ r, f r ≤ g r)
    (hg : Tendsto g atTop (𝓝 0)) : Tendsto f atTop (𝓝 0) := by
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hg) ε hε
  refine ⟨N, ?_⟩
  intro r hr
  have hn : 0 ≤ g r := (hf r).trans (hfg r)
  have hs : g r < ε := by
    simpa [Real.dist_eq, abs_of_nonneg hn] using hN r hr
  simpa [Real.dist_eq, abs_of_nonneg (hf r)] using
    lt_of_le_of_lt (hfg r) hs

theorem FOUR_SECTOR_DEFECT_IFF_GP (G : GPTraceMomentData) :
    Tendsto (fourSectorDefect G) atTop (𝓝 0) ↔
      GPTraceMomentAt G .zeroLine ∧ GPTraceMomentAt G .onePoint ∧
      GPTraceMomentAt G .affineCorrelation ∧
      GPTraceMomentAt G .goldbachReflection := by
  constructor
  · intro h
    have h3 : Tendsto (threeSectorDefect G) atTop (𝓝 0) := by
      refine dominated_zero_limit _ _ (three_nonneg G) ?_ h
      intro r
      unfold fourSectorDefect
      linarith [sector_nonneg G .onePoint r]
    have h1 : Tendsto (sectorDefect G .onePoint) atTop (𝓝 0) := by
      refine dominated_zero_limit _ _ (sector_nonneg G .onePoint) ?_ h
      intro r
      unfold fourSectorDefect
      linarith [three_nonneg G r]
    obtain ⟨hZ, hA, hG⟩ := (THREE_SECTOR_DEFECT_IFF_GP G).mp h3
    exact ⟨hZ, (SECTOR_DEFECT_IFF_GP G .onePoint).mp h1, hA, hG⟩
  · rintro ⟨hZ, hOne, hA, hG⟩
    have h3 := (THREE_SECTOR_DEFECT_IFF_GP G).mpr ⟨hZ, hA, hG⟩
    have h1 := (SECTOR_DEFECT_IFF_GP G .onePoint).mpr hOne
    simpa [fourSectorDefect] using h3.add h1

/-- All-affine singular-series convergence and prime-power stripping are
supplied by the V34 source candidate. No sharp reconstruction provider is
consumed by the definition of the repaired four-coordinate tower. -/
theorem REPAIRED_MASTER_IFF_SINGLE_SCALAR_DEFECT
    (U : UniversalCompletedLFamily) (AX : MinimalAXInputs)
    (P0 : ZeroLineTaskPresentation U) (P : ApproximateSharpPresentation) :
    MASTER_FORMULATION_AHVR_MINIMAL U AX ↔
      Tendsto (fourSectorDefect
        (gpTraceDataOfHausdorff (repairedTower U AX P0 P))) atTop (𝓝 0) :=
  (REPAIRED_MASTER_IFF_FOUR_GP U AX P0 P
    NATIVE_AFFINE_SINGULAR_SERIES_SECTOR
    NATIVE_AFFINE_STRIPPING_OF_GENUINE_CONVERGENCE).trans
    (FOUR_SECTOR_DEFECT_IFF_GP _).symm

theorem REPAIRED_SINGLE_DEFECT_TO_CHALLENGERS
    (U : UniversalCompletedLFamily)
    (P0 : ZeroLineTaskPresentation U) (P : ApproximateSharpPresentation)
    (h : Tendsto (fourSectorDefect (gpTraceDataOfHausdorff
      (repairedTower U NATIVE_CAYLEY_MINIMAL_AX_INPUTS P0 P))) atTop (𝓝 0)) :
    CHALLENGERS U :=
  MASTER_FORMULATION_AHVR_MINIMAL_DEFEATS_CHALLENGERS
    U NATIVE_CAYLEY_MINIMAL_AX_INPUTS
    ((REPAIRED_MASTER_IFF_SINGLE_SCALAR_DEFECT
      U NATIVE_CAYLEY_MINIMAL_AX_INPUTS P0 P).mpr h)

/-- The local-tail interpolation repairs the original global uniform-tail
condition; boundary compatibility makes the reverse implication use only
values genuinely approached from inside the upper half-plane. -/
theorem LOCAL_BKQR_IFF_INTERIOR_HERGLOTZ
    (B : BKQRData) (D : GenuineHerglotzData)
    (C : MarkedBoundaryCompatibility D)
    (S : LocalInterpolatingSeries B D.toHerglotzData) :
    BKQRFormulation B ↔ ∀ s : MasterSector, InteriorHerglotzAt D s := by
  constructor
  · intro h s z hz
    exact (BKQR_IFF_HERGLOTZ_OF_LOCAL_INTERPOLATING_SERIES
      B D.toHerglotzData S).mp h s z
  · intro h s
    exact INTERIOR_HERGLOTZ_TO_BKQR_OF_BOUNDARY
      B D C S.toSamplingIdentification s (h s)

/-- Strong integrated edge: one bounded four-sector scalar limit is equivalent
to genuine interior convergence of the local interpolating series.
The analytic realization and approximation packets remain explicit. -/
theorem REPAIRED_SINGLE_DEFECT_IFF_INTERIOR_HERGLOTZ
    (U : UniversalCompletedLFamily) (AX : MinimalAXInputs)
    (P0 : ZeroLineTaskPresentation U) (P : ApproximateSharpPresentation)
    (D : GenuineHerglotzData) (C : MarkedBoundaryCompatibility D)
    (S : LocalInterpolatingSeries
      (derivedBKQRData (repairedTower U AX P0 P)) D.toHerglotzData) :
    Tendsto (fourSectorDefect
      (gpTraceDataOfHausdorff (repairedTower U AX P0 P))) atTop (𝓝 0) ↔
      ∀ s : MasterSector, InteriorHerglotzAt D s := by
  let M := repairedTower U AX P0 P
  have hGP : MASTER_FORMULATION_AHVR_MINIMAL U AX ↔
      GPTraceMomentFormulation (gpTraceDataOfHausdorff M) := by
    constructor
    · intro h s
      exact (REPAIRED_ALL_SECTOR_AHVR_IFF_GP U AX P0 P
        NATIVE_AFFINE_SINGULAR_SERIES_SECTOR s).mp (h s)
    · intro h s
      exact (REPAIRED_ALL_SECTOR_AHVR_IFF_GP U AX P0 P
        NATIVE_AFFINE_SINGULAR_SERIES_SECTOR s).mpr (h s)
  have hB := hGP.trans
    ((CANONICAL_GP_TRACE_MOMENT_IFF_HVR_MOMENT M).trans
      (HVR_MOMENT_IFF_DERIVED_BKQR M))
  exact (REPAIRED_MASTER_IFF_SINGLE_SCALAR_DEFECT U AX P0 P).symm.trans
    (hB.trans (LOCAL_BKQR_IFF_INTERIOR_HERGLOTZ _ D C S))

end MasterPackage.RepairedScalarMasterEdges_uncompiled
