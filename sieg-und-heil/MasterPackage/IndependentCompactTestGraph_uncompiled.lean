import MasterPackage.IndependentSubsqrtFullMaster_uncompiled
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.Topology.ContinuousMap.Compact

set_option autoImplicit false
noncomputable section

open Set Filter TopologicalSpace
open scoped Topology CompactlySupported

namespace MasterPackage.IndependentCompactTestGraph

open LanglandsAssembly AHVRPNTSharpCutoff
open IndependentSubsqrtFullMaster

/-!
SOURCE PREPARED / UNCOMPILED. No new axiom.
For each fixed conductor, character and integer height, use the graph
of the literal zero statistic on tests supported in that height band.
This graph is a subspace of C(K, R) x R, a second-countable metric space.
Its countable dense sequence simultaneously approximates the test in
sup norm and the literal zero statistic. No continuity of the zero
statistic or sharp reconstruction is needed to choose this sequence.
The choice is classical, not an effective enumeration of rational tests.
-/

def band (k : ℕ) : Set ℝ := Icc (-(k : ℝ)) (k : ℝ)

instance bandCompactSpace (k : ℕ) : CompactSpace (band k) :=
  isCompact_iff_compactSpace.mp isCompact_Icc

def SupportedTest (k : ℕ) :=
  {f : TestFunction // ∀ t : ℝ, t ∉ band k → f t = 0}

instance supportedTest_nonempty (k : ℕ) : Nonempty (SupportedTest k) :=
  ⟨⟨0, by intro t _; simp⟩⟩

def restrictTest (k : ℕ) (f : SupportedTest k) : C(band k, ℝ) :=
  ⟨fun t => f.1 t, f.1.continuous.comp continuous_subtype_val⟩

def graphMap {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (k : ℕ) (f : SupportedTest k) : C(band k, ℝ) × ℝ :=
  (restrictTest k f, zeroStatistic χ f.1)

def TestGraph {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (k : ℕ) :=
  Set.range (graphMap χ k)

instance graph_nonempty {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (k : ℕ) : Nonempty (TestGraph χ k) := by
  let f : SupportedTest k := Classical.choice (supportedTest_nonempty k)
  exact ⟨⟨graphMap χ k f, ⟨f,rfl⟩⟩⟩

/-- Each graph point has a genuine supported compact test representative. -/
def graphRepresentative {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (k : ℕ) (p : TestGraph χ k) : SupportedTest k :=
  Classical.choose p.property

theorem graphRepresentative_readout {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (k : ℕ) (p : TestGraph χ k) :
    graphMap χ k (graphRepresentative χ k p) = p.val :=
  Classical.choose_spec p.property

def denseSupportedTest {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (k j : ℕ) : SupportedTest k :=
  graphRepresentative χ k (denseSeq (TestGraph χ k) j)

theorem GRAPH_DENSE_SIMULTANEOUS_APPROXIMATION
    {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (k : ℕ) (f : SupportedTest k) (δ : ℝ) (hδ : 0 < δ) :
    ∃ j : ℕ,
      (∀ t : ℝ, |f.1 t - (denseSupportedTest χ k j).1 t| ≤ δ) ∧
      dist (zeroStatistic χ (denseSupportedTest χ k j).1)
        (zeroStatistic χ f.1) < δ := by
  let p : TestGraph χ k := ⟨graphMap χ k f, ⟨f,rfl⟩⟩
  obtain ⟨j,hj⟩ := (denseRange_denseSeq (TestGraph χ k)).exists_dist_lt p hδ
  have hh : dist (graphMap χ k f) (graphMap χ k (denseSupportedTest χ k j)) < δ := by
    unfold denseSupportedTest
    rw [graphRepresentative_readout]
    exact hj
  change dist (restrictTest k f,zeroStatistic χ f.1)
    (restrictTest k (denseSupportedTest χ k j),
      zeroStatistic χ (denseSupportedTest χ k j).1) < δ at hh
  rw [Prod.dist_eq,max_lt_iff] at hh
  refine ⟨j, ?_, ?_⟩
  · intro t
    by_cases ht : t ∈ band k
    · have hnorm := ContinuousMap.norm_coe_le_norm
        (restrictTest k f-restrictTest k (denseSupportedTest χ k j)) ⟨t,ht⟩
      change ‖f.1 t-(denseSupportedTest χ k j).1 t‖ ≤ _ at hnorm
      rw [Real.norm_eq_abs,←dist_eq_norm] at hnorm
      exact hnorm.trans hh.1.le
    · rw [f.property t ht,(denseSupportedTest χ k j).property t ht,sub_self,abs_zero]
      exact hδ.le
  · exact (dist_comm _ _).le.trans_lt hh.2

/-- All literal compact tests enter some integer-height chart. -/
theorem ALL_TESTS_ENTER_INTEGER_CHART (f : TestFunction) :
    ∃ k : ℕ, 0 < k ∧ ∃ F : SupportedTest k, F.val = f := by
  obtain ⟨T,hT,hTf⟩ := compact_test_height f
  obtain ⟨k,hk⟩ := exists_nat_gt T
  have hk0 : 0 < k := by
    exact_mod_cast (hT.trans hk)
  refine ⟨k,hk0,⟨f,?_⟩,rfl⟩
  intro t ht
  by_contra hn
  apply ht
  have hh := hTf t hn
  exact ⟨by linarith [hh.1],by linarith [hh.2]⟩

/-- Re-express a supported test as the native compact-cutoff test of its
bounded continuous function. -/
theorem supported_cutoff_test_eq (k : ℕ) (f : SupportedTest k) :
    compactCutoffTest (k : ℝ) f.val.toBoundedContinuousFunction = f.val := by
  ext t
  change compactCutoff (k : ℝ) t * f.val t = f.val t
  by_cases ht : t ∈ band k
  · rw [compactCutoff_eq_one (k : ℝ) t ht,one_mul]
  · rw [f.property t ht,mul_zero]

#print axioms GRAPH_DENSE_SIMULTANEOUS_APPROXIMATION
#print axioms ALL_TESTS_ENTER_INTEGER_CHART

end MasterPackage.IndependentCompactTestGraph
