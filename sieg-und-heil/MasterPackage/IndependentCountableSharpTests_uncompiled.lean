import MasterPackage.IndependentCompactTestGraph_uncompiled
import LanglandsAssembly.AHVRPNTSharpCutoffDuality
import Mathlib.NumberTheory.DirichletCharacter.Orthogonality

set_option autoImplicit false
noncomputable section

open Filter Set
open scoped Topology CompactlySupported

namespace MasterPackage.IndependentCountableSharpTests

open LanglandsAssembly AHVRPNTSharpCutoff
open IndependentCompactTestGraph IndependentDenseOnePointEdges
open OnePointSectorGPRib

/-!
SOURCE PREPARED / UNCOMPILED. No new axiom.
For every primitive character and integer height, add one literal test
selected by the contrapositive of uniform boundedness, if such an
unbounded point-evaluation exists. Convergence on this test excludes
unboundedness of the entire family of native compact-cutoff operators.
The test selection is classical and is not an executable oracle.

Together with the graph-dense tests, this removes the independent
equicontinuity assumption from the countable convergence criterion.
The chosen tests depend on the actual finite-cutoff operator family,
not on a witness of failure of AHVRPNT itself.
-/

def UnboundedEvaluation {q : ℕ} (χ : DirichletCharacter ℂ q) (k : ℕ) :=
  ∃ g : BoundedContinuousFunction ℝ ℝ, ¬ ∃ C : ℝ,
    ∀ X : ℕ, ‖(actualLocalDualityProvider χ (k : ℝ)).functional X g‖ ≤ C

def boundednessTest {q : ℕ} (χ : DirichletCharacter ℂ q) (k : ℕ) : TestFunction := by
  classical
  exact if h : UnboundedEvaluation χ k then
    (actualLocalDualityProvider χ (k : ℝ)).test (Classical.choose h) else 0

/-- This invokes the native Banach-Steinhaus theorem on the actual
compact-height continuous-linear operators, not a reconstruction axiom. -/
theorem BOUNDEDNESS_TEST_CONVERGENCE_TO_OPERATOR_BOUND
    {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (k : ℕ)
    (h : Tendsto (fun X => primeStatistic χ X (boundednessTest χ k))
      atTop (𝓝 (zeroStatistic χ (boundednessTest χ k)))) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ X : ℕ,
      ‖(actualLocalDualityProvider χ (k : ℝ)).functional X‖ ≤ B := by
  classical
  let D := actualLocalDualityProvider χ (k : ℝ)
  have hn : ¬ UnboundedEvaluation χ k := by
    intro he
    let g := Classical.choose he
    have hg : ¬ ∃ C : ℝ, ∀ X : ℕ, ‖D.functional X g‖ ≤ C :=
      Classical.choose_spec he
    have htest : boundednessTest χ k = D.test g := by
      unfold boundednessTest
      rw [dif_pos he]
    rw [htest] at h
    have ht : Tendsto (fun X => D.functional X g)
        atTop (𝓝 (zeroStatistic χ (D.test g))) := by
      simpa only [D.evaluate] using h
    obtain ⟨C,hC⟩ := (isBounded_iff_forall_norm_le).mp
      (Metric.isBounded_range_of_tendsto _ ht)
    exact hg ⟨C,fun X => hC _ ⟨X,rfl⟩⟩
  have hp : ∀ g : BoundedContinuousFunction ℝ ℝ, ∃ C : ℝ,
      ∀ X : ℕ, ‖D.functional X g‖ ≤ C := by
    intro g
    by_contra hb
    exact hn ⟨g,hb⟩
  obtain ⟨B,hB⟩ := banach_steinhaus (g := D.functional) hp
  exact ⟨max B 0,le_max_right _ _,fun X => (hB X).trans (le_max_left _ _)⟩

/-- The selected norm witness is an additional literal compact test,
while positive j enumerate the graph-dense compact-band tests. -/
def chosenTest {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (k : ℕ) : ℕ → TestFunction
  | 0 => boundednessTest χ k
  | j+1 => (denseSupportedTest χ k j).val

def ChartSharpConvergence : Prop :=
  ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
    χ.IsPrimitive → ∀ k j : ℕ,
      Tendsto (fun X => primeStatistic χ X (chosenTest χ k j)) atTop
        (𝓝 (zeroStatistic χ (chosenTest χ k j)))

/-- The actual prime-statistic difference is Lipschitz on one support
band, with the native compact-cutoff operator norm as its constant. -/
theorem SUP_NORM_TO_LITERAL_PRIME_DISTANCE
    {q : ℕ} (χ : DirichletCharacter ℂ q) (k X : ℕ)
    (f g : SupportedTest k) (δ : ℝ) (hδ : 0 ≤ δ)
    (hfg : ∀ t : ℝ, |f.val t-g.val t| ≤ δ) :
    dist (primeStatistic χ X f.val) (primeStatistic χ X g.val) ≤
      ‖(actualLocalDualityProvider χ (k : ℝ)).functional X‖ * δ := by
  let D := actualLocalDualityProvider χ (k : ℝ)
  let a := f.val.toBoundedContinuousFunction
  let b := g.val.toBoundedContinuousFunction
  have ha : D.test a = f.val := supported_cutoff_test_eq k f
  have hb : D.test b = g.val := supported_cutoff_test_eq k g
  have hd : ‖a-b‖ ≤ δ := by
    apply BoundedContinuousFunction.norm_le_of_nonempty.mpr
    intro t
    change |f.val t-g.val t| ≤ δ
    exact hfg t
  have hpa : D.functional X a = primeStatistic χ X f.val := by rw [D.evaluate,ha]
  have hpb : D.functional X b = primeStatistic χ X g.val := by rw [D.evaluate,hb]
  rw [←hpa,←hpb,dist_eq_norm,←map_sub]
  exact ((D.functional X).le_opNorm (a-b)).trans
    (mul_le_mul_of_nonneg_left hd (norm_nonneg _))

/-- A chosen test for a packaged task, with its stored nonzero modulus. -/
def taskChosenTest (T : PrimitiveSharpTask) (k j : ℕ) : TestFunction := by
  letI : NeZero T.modulus := ⟨T.modulus_ne_zero⟩
  exact chosenTest T.character k j

/-- Uniform local operator control and graph approximation give the
original eventual statistical approximation contract. The operator bound
is now derived from the countable test convergence, not assumed in the
test family's definition. -/
theorem CHART_SHARP_TO_APPROXIMATION
    (h : ChartSharpConvergence) (T : PrimitiveSharpTask)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ k j : ℕ, ∀ X : ℕ,
      dist (T.primeStatistic X)
        (sharpPrimeStatistic T.modulus T.modulus_ne_zero T.character X
          (taskChosenTest T k j)) < ε ∧
      dist (sharpZeroStatistic T.modulus T.modulus_ne_zero T.character
        (taskChosenTest T k j)) T.zeroStatistic < ε := by
  letI : NeZero T.modulus := ⟨T.modulus_ne_zero⟩
  obtain ⟨k,_,f,hf⟩ := ALL_TESTS_ENTER_INTEGER_CHART T.test
  obtain ⟨B,hB,hbound⟩ := BOUNDEDNESS_TEST_CONVERGENCE_TO_OPERATOR_BOUND
    T.character k (h T.modulus T.character T.primitive k 0)
  let δ : ℝ := ε/(B+1)
  have hd : 0 < δ := by dsimp [δ]; positivity
  have hdle : δ ≤ ε := by
    dsimp [δ]
    exact (div_le_iff₀ (by positivity : 0<B+1)).mpr (by nlinarith)
  obtain ⟨j,hfg,hz⟩ := GRAPH_DENSE_SIMULTANEOUS_APPROXIMATION T.character k f δ hd
  refine ⟨k,j+1,?_⟩
  intro X
  have hp := SUP_NORM_TO_LITERAL_PRIME_DISTANCE T.character k X f
    (denseSupportedTest T.character k j) δ hd.le hfg
  rw [hf] at hp hz
  have hsmall : B*δ < ε := by
    have he : δ*(B+1)=ε := by
      dsimp [δ]
      field_simp [show B+1≠0 by positivity]
    nlinarith only [he,hd]
  constructor
  · have hh := hp.trans (mul_le_mul_of_nonneg_right (hbound X) hd.le)
    simpa [taskChosenTest,chosenTest,PrimitiveSharpTask.primeStatistic,sharpPrimeStatistic] using hh.trans_lt hsmall
  · simpa [taskChosenTest,chosenTest,PrimitiveSharpTask.zeroStatistic,sharpZeroStatistic] using hz.trans_le hdle

/-- One compact graph chart per primitive character, with a countable
enumeration of its tests. A modulus is positive by construction. -/
abbrev PositiveModulus := {q : ℕ // q ≠ 0}
abbrev PrimitiveKey := Σ q : PositiveModulus,
  {χ : DirichletCharacter ℂ q.val // χ.IsPrimitive}

instance primitiveKey_nonempty : Nonempty PrimitiveKey := by
  refine ⟨⟨⟨1,by norm_num⟩,⟨1,?_⟩⟩⟩
  rw [DirichletCharacter.isPrimitive_def,DirichletCharacter.conductor_one]

instance primitiveKey_countable : Countable PrimitiveKey := by
  letI (q : PositiveModulus) : NeZero q.val := ⟨q.property⟩
  letI (q : PositiveModulus) : Finite (DirichletCharacter ℂ q.val) :=
    MulChar.finite
  letI (q : PositiveModulus) : Countable
      {χ : DirichletCharacter ℂ q.val // χ.IsPrimitive} := inferInstance
  infer_instance

abbrev TestKey := PrimitiveKey × ℕ × ℕ

def testKeys : ℕ → TestKey := Classical.choose (exists_surjective_nat TestKey)

theorem testKeys_surjective : Function.Surjective testKeys :=
  Classical.choose_spec (exists_surjective_nat TestKey)

def taskOfKey (K : TestKey) : PrimitiveSharpTask := by
  letI : NeZero K.1.1.val := ⟨K.1.1.property⟩
  exact ⟨K.1.1.val,K.1.1.property,K.1.2.val,K.1.2.property,
    chosenTest K.1.2.val K.2.1 K.2.2⟩

def literalTestAt (n : ℕ) : PrimitiveSharpTask :=
  taskOfKey (testKeys n)

def LiteralTestConvergence : Prop :=
  ∀ n : ℕ, Tendsto (literalTestAt n).primeStatistic atTop
    (𝓝 (literalTestAt n).zeroStatistic)

theorem LITERAL_TEST_CONVERGENCE_IFF_CHART :
    LiteralTestConvergence ↔ ChartSharpConvergence := by
  constructor
  · intro h q _ χ hp k j
    let K : TestKey := (⟨⟨q,NeZero.ne q⟩,χ,hp⟩,k,j)
    obtain ⟨n,hn⟩ := testKeys_surjective K
    have hh := h n
    unfold literalTestAt at hh
    rw [hn] at hh
    simpa [taskOfKey,K,PrimitiveSharpTask.primeStatistic,
      PrimitiveSharpTask.zeroStatistic,sharpPrimeStatistic,sharpZeroStatistic] using hh
  · intro h n
    let K := testKeys n
    letI : NeZero K.1.1.val := ⟨K.1.1.property⟩
    exact h K.1.1.val K.1.2.val K.1.2.property K.2.1 K.2.2

/-- Construct the previously external approximation provider from
convergence of the fixed selected tests. Its task list is unchanged. -/
def presentationOfLiteralTestConvergence (h : LiteralTestConvergence) :
    ApproximateSharpPresentation where
  task := literalTestAt
  approximate := by
    intro T ε hε
    letI : NeZero T.modulus := ⟨T.modulus_ne_zero⟩
    obtain ⟨k,j,hkj⟩ := CHART_SHARP_TO_APPROXIMATION
      (LITERAL_TEST_CONVERGENCE_IFF_CHART.mp h) T ε hε
    let K : TestKey := (⟨⟨T.modulus,T.modulus_ne_zero⟩,
      T.character,T.primitive⟩,k,j)
    obtain ⟨n,hn⟩ := testKeys_surjective K
    refine ⟨n,0,?_,?_⟩
    · intro X _
      simpa [literalTestAt,hn,taskOfKey,K,PrimitiveSharpTask.primeStatistic,
        sharpPrimeStatistic,taskChosenTest] using (hkj X).1
    · simpa [literalTestAt,hn,taskOfKey,K,PrimitiveSharpTask.zeroStatistic,
        sharpZeroStatistic,taskChosenTest] using (hkj 0).2

theorem LITERAL_TEST_CONVERGENCE_IFF_SHARP :
    LiteralTestConvergence ↔ AHVRPNT_UNCONDITIONAL := by
  constructor
  · intro h
    exact (SHARP_AHVRPNT_IFF_COUNTABLE_CONVERGENCE
      (presentationOfLiteralTestConvergence h)).mpr h
  · intro h
    exact LITERAL_TEST_CONVERGENCE_IFF_CHART.mpr
      (fun q _ χ hp k j => h q χ hp (chosenTest χ k j))

#print axioms BOUNDEDNESS_TEST_CONVERGENCE_TO_OPERATOR_BOUND
#print axioms presentationOfLiteralTestConvergence
#print axioms LITERAL_TEST_CONVERGENCE_IFF_SHARP

end MasterPackage.IndependentCountableSharpTests
