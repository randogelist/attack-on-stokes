import Spine.Bridges.M3_1
import Spine.Bridges.CriticalPositiveContinuity
import Spine.Bridges.CriticalSynthesisTime
import Spine.Bridges.CriticalWeightedTime
import Spine.Bridges.CriticalTracePressure
import Spine.Bridges.CriticalSpatialSynthesis
import Spine.Bridges.CriticalVelocityFamilies
import Spine.Bridges.CriticalCanonicalRate

/-! Positive-time physical regularity of one global critical trajectory from
the native M3.1 restart calibration on arbitrarily long finite horizons. -/

namespace AttackOnStokes.Bridges.D4_CRITICAL
noncomputable section
open Set Filter MeasureTheory FourierPressure PhysicalGraph M3_1
open scoped ENNReal ContDiff Topology

variable {d : ℕ} {K : Type*} [NormedAddCommGroup K] [NormedSpace ℂ K]
    {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {Xs As Fs : ℕ → ℝ → Type*}
    [∀ n s, NormedAddCommGroup (Xs n s)] [∀ n s, NormedSpace ℝ (Xs n s)] [∀ n s, CompleteSpace (Xs n s)]
    [∀ n s, NormedAddCommGroup (As n s)] [∀ n s, NormedSpace ℝ (As n s)]
    [∀ n s, NormedAddCommGroup (Fs n s)] [∀ n s, NormedSpace ℝ (Fs n s)]
    {Es : ℕ → ℝ → ℕ → Type*}
    [∀ n s i, NormedAddCommGroup (Es n s i)] [∀ n s i, NormedSpace ℝ (Es n s i)] [∀ n s i, CompleteSpace (Es n s i)]
    {T : ℕ → ℝ} {v : ℝ → Vec d → Vec d}
    {S : ∀ n s, Xs n s ≃L[ℝ] As n s × Fs n s}
    {B : ∀ n s, Xs n s →L[ℝ] Xs n s →L[ℝ] Fs n s}
    {μ : ℕ → ℝ → Measure Ω} {k : ℕ → ℝ → Fin d → Ω → ℂ}
    {C : ∀ n s, Xs n s →L[ℝ] Lp K 2 (μ n s)} {ξ : ℕ → Measure Ξ} [∀ n, SFinite (ξ n)]

/-- Critical rough data smooth on the entire open positive-time region.
Every prefix uses the very same physical velocity. Domain-specific higher-order
slice and restriction information is supplied by the M3.1 restart calibration. -/
theorem global_positive_of_native_restarts
    (cofinal : ∀ t : ℝ, ∃ n, t < T n)
    (R : ∀ n, RestartCalibration (Es := Es n) (T n) v (S n) (B n) (μ n) (k n) (C n) (ξ n)) :
    ContDiffOn ℝ ∞ (fun z : ℝ × Vec d => v z.1 z.2) (Ioi 0 ×ˢ univ) := by
  intro z hz
  obtain ⟨n,hn⟩ := cofinal z.1
  obtain ⟨δ,hδ,ht⟩ := exists_between (show 0 < z.1 from hz.1)
  let r := R n
  have H := smoothingOnRestarts (T n) v (S n) (B n) (μ n) (k n) (C n) r.W (ξ n) r.weight r.modes
    r.smoothingCoordinate r.dataCalibration r.restrictOrder δ ⟨hδ,ht.trans hn⟩
  apply (H z ⟨⟨ht.le,hn.le⟩,trivial⟩).mono_of_mem_nhdsWithin
  apply mem_nhdsWithin_of_mem_nhds
  filter_upwards [(continuous_fst : Continuous (Prod.fst : ℝ × Vec d → ℝ)).continuousAt.preimage_mem_nhds
    (Icc_mem_nhds ht hn)] with w hw
  exact ⟨hw,trivial⟩

omit [∀ n, SFinite (ξ n)] in
/-- Smooth-core initial data upgrade the identical physical trajectory to the
closed half-line. The initial hypothesis is the data-translation Sobolev
calibration at every order, as in the actual native graph theorem. -/
theorem global_closed_of_native_smooth_trace
    (hT : ∀ n, 0 < T n) (cofinal : ∀ t : ℝ, ∃ n, t < T n)
    (R : ∀ n, RestartCalibration (Es := Es n) (T n) v (S n) (B n) (μ n) (k n) (C n) (ξ n))
    (dataOrder : ∀ n j, let w := (R n).W 0 ⟨le_rfl,hT n⟩; w.tr.dataOrder w.a j) :
    ContDiffOn ℝ ∞ (fun z : ℝ × Vec d => v z.1 z.2) (Ici 0 ×ˢ univ) := by
  intro z hz
  obtain ⟨n,hn⟩ := cofinal z.1
  let w := (R n).W 0 ⟨le_rfl,hT n⟩
  have H := w.scale.smoothOfOrders (hT n) w.hit (fun j => w.tr.gain w.hit w.inverse w.differential j (dataOrder n j))
  have HV : ContDiffOn ℝ ∞ (fun z : ℝ × Vec d => v z.1 z.2) (Icc 0 (T n) ×ˢ univ) :=
    H.congr (fun z hz => congrFun (w.same z.1 hz.1).symm z.2)
  apply (HV z ⟨⟨hz.1,hn.le⟩,trivial⟩).mono_of_mem_nhdsWithin
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    ((continuous_fst : Continuous (Prod.fst : ℝ × Vec d → ℝ)).continuousAt.preimage_mem_nhds (Iio_mem_nhds hn))] with y hy hyT
  exact ⟨⟨hy.1,hyT.le⟩,trivial⟩

end
end AttackOnStokes.Bridges.D4_CRITICAL
