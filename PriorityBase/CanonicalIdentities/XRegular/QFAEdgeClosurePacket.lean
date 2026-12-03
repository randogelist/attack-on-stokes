import XRegular.QFACompactH1Edge
import XRegular.QFAClosureEdges
import XRegular.QFAStressWorkEdges
import XRegular.QFAFiniteWorkLimit
import XRegular.QFAKineticSignedEdges

/-! The concrete C01 graph plugs into both conditional root routes.
Keep this integration module independent of the default audited package.
The remaining analytic bridges are explicit theorem premises. -/

namespace AttackOnStokes.QFAEquivalence3.BottomUp

open Set Filter MeasureTheory MethbokeAddon QuasiFeffermanA
open QFA.Representation CompactTestDensity
open scoped ContDiff

noncomputable section

def zeroMomentumTest : SpatialMomentumTest where
  value := fun _ => 0
  smooth := contDiff_const
  compact_support := HasCompactSupport.zero
  solenoidal := by intro x; simp

theorem qfaTestH1_zero : qfaTestH1 zeroMomentumTest = 0 := by
  apply physicalH1Sigma_velocity_injective
  rw [qfaTestH1_velocity]
  change zeroMomentumTest.toSpatialL2 = (0 : SpatialL2)
  apply Lp.ext
  have h := (zeroMomentumTest.smooth.continuous.memLp_of_hasCompactSupport
    (p := 2) zeroMomentumTest.compact_support).coeFn_toLp
  filter_upwards [h,Lp.coeFn_zero Space 2 (volume : Measure Space)] with x hx hz
  change zeroMomentumTest.toSpatialL2 x = zeroMomentumTest.value x at hx
  rw [hx,hz] <;> rfl

/-- The actual compact tests and their physical gradients, not an
abstract choice of dense vectors in an unspecified graph. -/
def concreteTestGraph : TestGraphCalibration where
  graph := qfaTestH1
  velocity := qfaTestH1_velocity
  gradient := qfaTestH1_gradient_ae

theorem edge_C01 : C01 concreteTestGraph :=
  ⟨denseRange_qfaTestH1, ⟨zeroMomentumTest,qfaTestH1_zero⟩⟩

/-- Native conditional closure with C01 supplied by the actual test graph.
Still-open C03/C04/C05/R01/R02/S/U bridges are explicit hypotheses. -/
theorem conditional_QFA3_from_native_edges
    (comparisonEdges : ComparisonEdges concreteTestGraph)
    (continuationEdges : ContinuationEdges)
    (glue : SmoothGluing3) (localSmooth : LocalSmoothWindow3)
    (existsPath : WeakExistence3) :
    PhysicalRoot.QuasiFeffermanA :=
  conditional_QFA3_native concreteTestGraph edge_C01 comparisonEdges
    continuationEdges glue localSmooth existsPath

/-- Merged conditional closure: after the native energy/future lane,
smoothness may be supplied by the periodic recovery or native Fourierman
lane on each individual strict tail. -/
theorem conditional_QFA3_from_merged_edges
    (comparisonEdges : ComparisonEdges concreteTestGraph)
    (continuationEdges : ContinuationEdges)
    (smooth : SharpSmooth3) (existsPath : WeakExistence3) :
    PhysicalRoot.QuasiFeffermanA :=
  conditional_QFA3_merged concreteTestGraph edge_C01 comparisonEdges
    continuationEdges smooth existsPath

/-- Reduced native conditional assembly after C05p/R01/R02 construction.
The remaining moving-test, work, kinetic, signed-residual, smooth
readout/gluing and existence edges are explicit premises. No unconditional
claim is made until those premises have independent proofs. -/
theorem conditional_QFA3_reduced_native
    (moving : C01 concreteTestGraph → C03 concreteTestGraph)
    (work : C03 concreteTestGraph → C04 concreteTestGraph)
    (kinetic : C01 concreteTestGraph → C03 concreteTestGraph → C05Kinetic)
    (signed : C01 concreteTestGraph → C05Signed)
    (glue : SmoothGluing3) (localSmooth : LocalSmoothWindow3)
    (existsPath : WeakExistence3) :
    PhysicalRoot.QuasiFeffermanA :=
  conditional_QFA3_from_native_edges
    (comparisonEdges_of_remaining concreteTestGraph moving work kinetic signed)
    nativeContinuationEdges glue localSmooth existsPath

/-- The reduced merged route needs no native smooth gluing; its sharp
per-path smooth provider may instead use an independently proved
periodic recovery. -/
theorem conditional_QFA3_reduced_merged
    (moving : C01 concreteTestGraph → C03 concreteTestGraph)
    (work : C03 concreteTestGraph → C04 concreteTestGraph)
    (kinetic : C01 concreteTestGraph → C03 concreteTestGraph → C05Kinetic)
    (signed : C01 concreteTestGraph → C05Signed)
    (smooth : SharpSmooth3) (existsPath : WeakExistence3) :
    PhysicalRoot.QuasiFeffermanA :=
  conditional_QFA3_from_merged_edges
    (comparisonEdges_of_remaining concreteTestGraph moving work kinetic signed)
    nativeContinuationEdges smooth existsPath

/-- Batch 03: C03 uses the native projected heat lift. Only the finite
work limit and the remaining kinetic/signed identities feed C06.
C04 integrability, C05p, R01 and R02 are supplied by source candidates. -/
theorem conditional_QFA3_heat_native
    (work : C04WorkLimit concreteTestGraph)
    (kinetic : C05Kinetic) (signed : C05Signed)
    (glue : SmoothGluing3) (localSmooth : LocalSmoothWindow3)
    (existsPath : WeakExistence3) :
    PhysicalRoot.QuasiFeffermanA :=
  conditional_QFA3_reduced_native
    (edge_C03 concreteTestGraph)
    (fun _ => edge_C04_of_work_limit concreteTestGraph work)
    (fun _ _ => kinetic) (fun _ => signed)
    glue localSmooth existsPath

/-- Keep Top-Down/QNSED readout as a per-path alternative to native
Fourierman smoothing. No additional domain equivalence is assumed. -/
theorem conditional_QFA3_heat_merged
    (work : C04WorkLimit concreteTestGraph)
    (kinetic : C05Kinetic) (signed : C05Signed)
    (smooth : SharpSmooth3) (existsPath : WeakExistence3) :
    PhysicalRoot.QuasiFeffermanA :=
  conditional_QFA3_reduced_merged
    (edge_C03 concreteTestGraph)
    (fun _ => edge_C04_of_work_limit concreteTestGraph work)
    (fun _ _ => kinetic) (fun _ => signed)
    smooth existsPath

/-- Batch 05: all analytic comparison implications now have written
proof candidates. C01 remains the independent compact density proof. -/
theorem nativeComparisonEdges (g : TestGraphCalibration) : ComparisonEdges g :=
  ⟨edge_C03 g,fun _ => edge_C04 g,
    fun density _ => edge_C05Kinetic g density,
    edge_C05Signed g,edge_C05Polarization⟩

/-- The exact finite-window comparison is the receiving endpoint, with
no extra moving-test, work, kinetic or signed-balance hypothesis.
This declaration still requires matching compilation evidence. -/
theorem native_H1WindowWeakComparison : Comparison3 :=
  edge_conditional_comparison concreteTestGraph edge_C01
    (nativeComparisonEdges concreteTestGraph)

/-- The native conditional root now depends only on smoothing and
weak existence; comparison and continuation are supplied by the
constructed candidate proof chain. -/
theorem conditional_QFA3_smoothing_existence
    (glue : SmoothGluing3) (localSmooth : LocalSmoothWindow3)
    (existsPath : WeakExistence3) :
    PhysicalRoot.QuasiFeffermanA := by
  exact conditional_QFA3_from_native_edges
    (nativeComparisonEdges concreteTestGraph) nativeContinuationEdges
    glue localSmooth existsPath

/-- The clause-level merge needs only exact smooth coverage and
weak existence once the native comparison chain is established. -/
theorem conditional_QFA3_sharp_smooth_existence
    (smooth : SharpSmooth3) (existsPath : WeakExistence3) :
    PhysicalRoot.QuasiFeffermanA :=
  conditional_QFA3_from_merged_edges
    (nativeComparisonEdges concreteTestGraph) nativeContinuationEdges
    smooth existsPath

end
end AttackOnStokes.QFAEquivalence3.BottomUp
