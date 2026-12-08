import MasterPackage.IndependentDenseOnePointEdges_uncompiled

set_option autoImplicit false
noncomputable section

open Filter
open scoped Topology

namespace MasterPackage.IndependentDenseChartEdges

open LanglandsAssembly
open OnePointSectorGPRib IndependentDenseOnePointEdges

/-!
SOURCE PREPARED / UNCOMPILED. No new axiom.
A countable chart system with a dense normed model, literal statistic
readouts and eventual local operator-norm control constructs the
ApproximateSharpPresentation. The charts can index conductor, primitive
character, and compact support radius. Their literal realization for the
actual sharp prime/zero statistics is not asserted here.

No full sharp reconstruction is a field of the chart system.
-/

variable (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]

structure SharpDenseChartSystem where
  chart : ℕ → E → PrimitiveSharpTask
  dense : ℕ → E
  dense_approx : ∀ x : E, ∀ δ : ℝ, 0 < δ →
    ∃ j : ℕ, ‖x - dense j‖ < δ
  cover : ∀ T : PrimitiveSharpTask, ∃ i : ℕ, ∃ x : E, chart i x = T
  primeMap : ℕ → ℕ → E →L[ℝ] ℝ
  targetMap : ℕ → E →L[ℝ] ℝ
  prime_readout : ∀ i X x, (chart i x).primeStatistic X = primeMap i X x
  target_readout : ∀ i x, (chart i x).zeroStatistic = targetMap i x
  eventual_prime_bound : ∀ i : ℕ, ∃ R : ℕ, ∃ B : ℝ,
    0 ≤ B ∧ ∀ X : ℕ, R ≤ X → ‖primeMap i X‖ ≤ B

variable {E}

def decodeChartIndex (n : ℕ) : ℕ × ℕ :=
  (Encodable.decode n).getD (0, 0)

def chartTaskAt (D : SharpDenseChartSystem E) (n : ℕ) : PrimitiveSharpTask :=
  D.chart (decodeChartIndex n).1 (D.dense (decodeChartIndex n).2)

@[simp] theorem decodeChartIndex_encode (i j : ℕ) :
    decodeChartIndex (Encodable.encode (i, j)) = (i, j) := by
  simp [decodeChartIndex]

@[simp] theorem chartTaskAt_encode (D : SharpDenseChartSystem E) (i j : ℕ) :
    chartTaskAt D (Encodable.encode (i, j)) = D.chart i (D.dense j) := by
  simp [chartTaskAt]

/-- A direct norm estimate for the actual continuous-linear statistic maps. -/
theorem clm_statistic_dist_le (F : E →L[ℝ] ℝ) (x y : E) :
    dist (F x) (F y) ≤ ‖F‖ * ‖x - y‖ := by
  rw [dist_eq_norm, ← map_sub]
  exact F.le_opNorm (x - y)

/-- One dense chart point approximates both the target and every sufficiently
late prime statistic. The cutoff threshold depends only on the chart bound. -/
theorem CHART_UNIFORM_STATISTIC_APPROXIMATION
    (D : SharpDenseChartSystem E) (T : PrimitiveSharpTask)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ j R : ℕ,
      (∀ X : ℕ, R ≤ X →
        dist (T.primeStatistic X) ((chartTaskAt D j).primeStatistic X) < ε) ∧
      dist ((chartTaskAt D j).zeroStatistic) T.zeroStatistic < ε := by
  obtain ⟨i, x, rfl⟩ := D.cover T
  obtain ⟨R, B, hB, hBound⟩ := D.eventual_prime_bound i
  let C : ℝ := B + ‖D.targetMap i‖ + 1
  have hC : 0 < C := by dsimp [C]; linarith [norm_nonneg (D.targetMap i)]
  have hBC : B ≤ C := by dsimp [C]; linarith [norm_nonneg (D.targetMap i)]
  have hTC : ‖D.targetMap i‖ ≤ C := by dsimp [C]; linarith
  obtain ⟨j, hj⟩ := D.dense_approx x (ε / C) (div_pos hε hC)
  have he : C * ‖x - D.dense j‖ < ε := by
    have hh := (lt_div_iff₀ hC).mp hj
    simpa only [mul_comm] using hh
  refine ⟨Encodable.encode (i, j), R, ?_, ?_⟩
  · intro X hX
    rw [chartTaskAt_encode, D.prime_readout, D.prime_readout]
    calc
      _ ≤ ‖D.primeMap i X‖ * ‖x - D.dense j‖ :=
        clm_statistic_dist_le _ _ _
      _ ≤ C * ‖x - D.dense j‖ :=
        mul_le_mul_of_nonneg_right ((hBound X hX).trans hBC) (norm_nonneg _)
      _ < ε := he
  · rw [chartTaskAt_encode, D.target_readout, D.target_readout, dist_comm]
    calc
      _ ≤ ‖D.targetMap i‖ * ‖x - D.dense j‖ :=
        clm_statistic_dist_le _ _ _
      _ ≤ C * ‖x - D.dense j‖ :=
        mul_le_mul_of_nonneg_right hTC (norm_nonneg _)
      _ < ε := he

/-- The receiving provider is now constructed from local norm estimates,
rather than assumed as an approximate-statistics oracle. -/
def SharpDenseChartSystem.toApproximate (D : SharpDenseChartSystem E) :
    ApproximateSharpPresentation where
  task := chartTaskAt D
  approximate := CHART_UNIFORM_STATISTIC_APPROXIMATION D

def DenseChartConvergence (D : SharpDenseChartSystem E) : Prop :=
  ∀ i j : ℕ, Tendsto (fun X : ℕ => D.primeMap i X (D.dense j))
    atTop (𝓝 (D.targetMap i (D.dense j)))

theorem DENSE_CHART_IFF_COUNTABLE_SHARP_CONVERGENCE
    (D : SharpDenseChartSystem E) :
    DenseChartConvergence D ↔ CountableSharpConvergence D.toApproximate := by
  constructor
  · intro h n
    let ij := decodeChartIndex n
    change Tendsto (fun X => (D.chart ij.1 (D.dense ij.2)).primeStatistic X)
      atTop (𝓝 ((D.chart ij.1 (D.dense ij.2)).zeroStatistic))
    simpa only [D.prime_readout, D.target_readout] using h ij.1 ij.2
  · intro h i j
    have ht := h (Encodable.encode (i, j))
    change Tendsto (fun X => (chartTaskAt D (Encodable.encode (i, j))).primeStatistic X)
      atTop (𝓝 ((chartTaskAt D (Encodable.encode (i, j))).zeroStatistic)) at ht
    simpa only [chartTaskAt_encode, D.prime_readout, D.target_readout] using ht

theorem DENSE_CHART_IFF_LITERAL_AHVRPNT
    (D : SharpDenseChartSystem E) :
    DenseChartConvergence D ↔ AHVRPNTSharpCutoff.AHVRPNT_UNCONDITIONAL :=
  (DENSE_CHART_IFF_COUNTABLE_SHARP_CONVERGENCE D).trans
    (SHARP_AHVRPNT_IFF_COUNTABLE_CONVERGENCE D.toApproximate).symm

/-- Independent formulation for every actual task in the chart cover. -/
theorem DENSE_CHART_TO_ALL_SHARP_TASKS
    (D : SharpDenseChartSystem E) (h : DenseChartConvergence D)
    (T : PrimitiveSharpTask) :
    Tendsto T.primeStatistic atTop (𝓝 T.zeroStatistic) :=
  ALL_TASKS_OF_COUNTABLE_CONVERGENCE D.toApproximate
    ((DENSE_CHART_IFF_COUNTABLE_SHARP_CONVERGENCE D).mp h) T

#print axioms CHART_UNIFORM_STATISTIC_APPROXIMATION
#print axioms SharpDenseChartSystem.toApproximate
#print axioms DENSE_CHART_IFF_LITERAL_AHVRPNT
#print axioms DENSE_CHART_TO_ALL_SHARP_TASKS

end MasterPackage.IndependentDenseChartEdges
