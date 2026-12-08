import MasterPackage.IndependentDenseOnePointEdges_uncompiled

set_option autoImplicit false
noncomputable section

open Filter
open scoped Topology

namespace MasterPackage.IndependentGlobalZeroDefectEdges

open LanglandsAssembly
open SectorIdentity SectorIdentityMinimal
open MomentBKQRRib GPTraceMomentRib CanonicalGPHVRRib
open AffineCorrelationSectorGPRib IndependentDenseOnePointEdges

/-!
SOURCE PREPARED / UNCOMPILED. No new axiom.
The zero-line sector does not need a countable exact presentation of all
(object, zero) pairs. A bounded supremum of literal Cayley defects gives
one scalar coordinate, including for an empty or uncountable family.
The supremum is classical and need not be computationally accessible.
-/

def zeroDefectValues (A : ATierGrandRHStructural.IdentityPackage)
    (U : UniversalCompletedLFamily) : Set ℝ :=
  {x | x = 0 ∨ ∃ L : U.Object, ∃ ρ : ℂ,
    U.nontrivialZero L ρ ∧ x = min 1 |A.cayleyDefect ρ.re|}

def globalZeroDefect (A : ATierGrandRHStructural.IdentityPackage)
    (U : UniversalCompletedLFamily) : ℝ :=
  sSup (zeroDefectValues A U)

theorem zero_mem_zeroDefectValues
    (A : ATierGrandRHStructural.IdentityPackage) (U : UniversalCompletedLFamily) :
    (0 : ℝ) ∈ zeroDefectValues A U := by
  exact Or.inl rfl

theorem zeroDefectValues_bddAbove
    (A : ATierGrandRHStructural.IdentityPackage) (U : UniversalCompletedLFamily) :
    BddAbove (zeroDefectValues A U) := by
  refine ⟨1, ?_⟩
  intro x hx
  change x = 0 ∨ ∃ L : U.Object, ∃ ρ : ℂ,
    U.nontrivialZero L ρ ∧ x = min 1 |A.cayleyDefect ρ.re| at hx
  rcases hx with rfl | ⟨L, ρ, _, rfl⟩
  · norm_num
  · exact min_le_left _ _

theorem globalZeroDefect_nonneg
    (A : ATierGrandRHStructural.IdentityPackage) (U : UniversalCompletedLFamily) :
    0 ≤ globalZeroDefect A U :=
  le_csSup (zeroDefectValues_bddAbove A U) (zero_mem_zeroDefectValues A U)

theorem globalZeroDefect_le_one
    (A : ATierGrandRHStructural.IdentityPackage) (U : UniversalCompletedLFamily) :
    globalZeroDefect A U ≤ 1 := by
  apply csSup_le ⟨0, zero_mem_zeroDefectValues A U⟩
  intro x hx
  exact (show (1 : ℝ) ∈ upperBounds (zeroDefectValues A U) from by
    intro v hv
    change v = 0 ∨ ∃ L : U.Object, ∃ ρ : ℂ,
      U.nontrivialZero L ρ ∧ v = min 1 |A.cayleyDefect ρ.re| at hv
    rcases hv with rfl | ⟨L, ρ, _, rfl⟩
    · norm_num
    · exact min_le_left _ _) hx

theorem clipped_zeroDefect_le_global
    (A : ATierGrandRHStructural.IdentityPackage) (U : UniversalCompletedLFamily)
    (L : U.Object) (ρ : ℂ) (hρ : U.nontrivialZero L ρ) :
    min 1 |A.cayleyDefect ρ.re| ≤ globalZeroDefect A U :=
  le_csSup (zeroDefectValues_bddAbove A U) (Or.inr ⟨L, ρ, hρ, rfl⟩)

theorem GLOBAL_DEFECT_ZERO_IFF_CAYLEY_LOSS
    (A : ATierGrandRHStructural.IdentityPackage) (U : UniversalCompletedLFamily) :
    globalZeroDefect A U = 0 ↔ UniversalCayleyZeroLoss A U := by
  constructor
  · intro h L ρ hρ
    have hle := clipped_zeroDefect_le_global A U L ρ hρ
    rw [h] at hle
    by_contra hn
    have habs : 0 < |A.cayleyDefect ρ.re| := abs_pos.mpr hn
    exact (not_lt_of_ge hle) (lt_min zero_lt_one habs)
  · intro h
    apply le_antisymm _ (globalZeroDefect_nonneg A U)
    apply csSup_le ⟨0, zero_mem_zeroDefectValues A U⟩
    intro x hx
    change x = 0 ∨ ∃ L : U.Object, ∃ ρ : ℂ,
      U.nontrivialZero L ρ ∧ x = min 1 |A.cayleyDefect ρ.re| at hx
    rcases hx with rfl | ⟨L, ρ, hρ, rfl⟩
    · exact le_rfl
    · simp [h L ρ hρ]

theorem GLOBAL_DEFECT_ZERO_IFF_UNIVERSAL_RH
    (A : ATierGrandRHStructural.IdentityPackage) (U : UniversalCompletedLFamily) :
    globalZeroDefect A U = 0 ↔ UNIVERSAL_RH_PLUS U :=
  (GLOBAL_DEFECT_ZERO_IFF_CAYLEY_LOSS A U).trans
    (UNIVERSAL_RH_PLUS_iff_universalCayleyZeroLoss A U).symm

/-- Subunit global error controls EVERY individual, unclipped Cayley defect. -/
theorem individual_abs_defect_le_global_of_lt_one
    (A : ATierGrandRHStructural.IdentityPackage) (U : UniversalCompletedLFamily)
    (hg : globalZeroDefect A U < 1)
    (L : U.Object) (ρ : ℂ) (hρ : U.nontrivialZero L ρ) :
    |A.cayleyDefect ρ.re| ≤ globalZeroDefect A U := by
  have h := clipped_zeroDefect_le_global A U L ρ hρ
  by_cases ha : |A.cayleyDefect ρ.re| ≤ 1
  · simpa only [min_eq_right ha] using h
  · rw [min_eq_left (le_of_lt (lt_of_not_ge ha))] at h
    exact False.elim ((not_lt_of_ge h) hg)

/-- The one-point family remains countably approximate, while the zero-line
coordinate now uses a bounded global defect and requires no zero enumeration. -/
def globalSpectralBackground
    (U : UniversalCompletedLFamily) (AX : MinimalAXInputs)
    (P : ApproximateSharpPresentation) : HausdorffMomentData where
  moment := fun s X m =>
    match s with
    | .zeroLine => globalZeroDefect AX.AX_CAYLEY_STRUCTURAL U
    | _ => (countableOnePointBackground P).moment s X m
  targetMoment := fun s m =>
    match s with
    | .zeroLine => 0
    | _ => (countableOnePointBackground P).targetMoment s m

def globalRepairedTower
    (U : UniversalCompletedLFamily) (AX : MinimalAXInputs)
    (P : ApproximateSharpPresentation) : HausdorffMomentData :=
  hausdorffWithAllArithmeticTraces (globalSpectralBackground U AX P)

theorem GLOBAL_REPAIRED_ZERO_LINE_IFF_GP
    (U : UniversalCompletedLFamily) (AX : MinimalAXInputs)
    (P : ApproximateSharpPresentation) :
    AHVRSectorStatementMinimal U AX .zeroLine ↔
      GPTraceMomentAt (gpTraceDataOfHausdorff (globalRepairedTower U AX P))
        .zeroLine := by
  change UniversalCayleyZeroLoss AX.AX_CAYLEY_STRUCTURAL U ↔
    (∀ m : ℕ, Tendsto (fun _ : ℕ => globalZeroDefect AX.AX_CAYLEY_STRUCTURAL U)
      atTop (𝓝 (0 : ℝ)))
  constructor
  · intro h m
    rw [(GLOBAL_DEFECT_ZERO_IFF_CAYLEY_LOSS AX.AX_CAYLEY_STRUCTURAL U).mpr h]
    exact tendsto_const_nhds
  · intro h
    apply (GLOBAL_DEFECT_ZERO_IFF_CAYLEY_LOSS AX.AX_CAYLEY_STRUCTURAL U).mp
    exact tendsto_nhds_unique
      (tendsto_const_nhds : Tendsto
        (fun _ : ℕ => globalZeroDefect AX.AX_CAYLEY_STRUCTURAL U) atTop
        (𝓝 (globalZeroDefect AX.AX_CAYLEY_STRUCTURAL U))) (h 0)

theorem GLOBAL_REPAIRED_ONE_POINT_IFF_GP
    (U : UniversalCompletedLFamily) (AX : MinimalAXInputs)
    (P : ApproximateSharpPresentation) :
    AHVRSectorStatementMinimal U AX .onePoint ↔
      GPTraceMomentAt (gpTraceDataOfHausdorff (globalRepairedTower U AX P))
        .onePoint := by
  change AHVRPNTATierToSharp.SharpLiftConditions ↔ CountableSharpConvergence P
  exact SHARP_LIFT_IFF_LITERAL_AHVRPNT.trans
    (SHARP_AHVRPNT_IFF_COUNTABLE_CONVERGENCE P)

theorem GLOBAL_REPAIRED_ALL_SECTOR_AHVR_IFF_GP
    (U : UniversalCompletedLFamily) (AX : MinimalAXInputs)
    (P : ApproximateSharpPresentation) (hs : AffineSingularSeriesSector) :
    ∀ s : MasterSector, AHVRSectorStatementMinimal U AX s ↔
      GPTraceMomentAt (gpTraceDataOfHausdorff (globalRepairedTower U AX P)) s := by
  intro s
  cases s with
  | zeroLine => exact GLOBAL_REPAIRED_ZERO_LINE_IFF_GP U AX P
  | onePoint => exact GLOBAL_REPAIRED_ONE_POINT_IFF_GP U AX P
  | affineCorrelation =>
      exact AHVR_AFFINE_CORRELATION_IFF_ALL_ARITHMETIC_CANONICAL_GP U AX _ hs
  | affineTail => exact AHVR_AFFINE_TAIL_IFF_ALL_ARITHMETIC_CANONICAL_GP U AX _
  | twinPair => exact AHVR_TWIN_IFF_ALL_ARITHMETIC_CANONICAL_GP U AX _
  | goldbachReflection => exact AHVR_GOLDBACH_IFF_ALL_ARITHMETIC_CANONICAL_GP U AX _

#print axioms GLOBAL_DEFECT_ZERO_IFF_CAYLEY_LOSS
#print axioms GLOBAL_DEFECT_ZERO_IFF_UNIVERSAL_RH
#print axioms individual_abs_defect_le_global_of_lt_one
#print axioms GLOBAL_REPAIRED_ALL_SECTOR_AHVR_IFF_GP

end MasterPackage.IndependentGlobalZeroDefectEdges
