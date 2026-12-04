import Spine.Bridges.O6PrefixExhaustion
import Spine.Bridges.CriticalLifetime
import Spine.Bridges.CriticalContinuation
import Spine.Bridges.CriticalInhomogeneous
import Mathlib.MeasureTheory.Function.L1Space.HasFiniteIntegral

/-!
# O6: continuation from cofinally bounded local graph action

This route does not require a global Galerkin weak limit. It transfers
cutoff action only on intervals where the native critical graph already
exists. The registered kinetic cancellation, inhomogeneous L4
continuation and strict extension then yield all finite graph horizons.

LocalActionTransfer is the remaining consistency estimate between the
actual cutoff actions and the reached native graph. It can be proved by
local strong Galerkin convergence on regular slabs; it is not asserted
here. The physical same-trace global graph readout is a separate O4
calibration input. The fixed-law cofinal tightness estimate remains open.

This file is source preparation, not a native work-pass receipt.
-/

set_option autoImplicit false
set_option maxHeartbeats 1500000

namespace AttackOnStokes.Bridges.O6LocalFrontContinuation

open MeasureTheory Set Filter FourierTrace StokesSpectrum
open scoped ENNReal Topology InnerProductSpace Interval
open CriticalEndpoint CriticalLifetime CriticalMetric

noncomputable section

/-- A cofinal budget cap controls the lower limit of the original
sequence, with no global all-cutoff bound. -/
theorem liminf_le_of_cofinalBound {S : Type*}
    (b : ℕ → S → ℝ≥0∞) (a : S)
    (h : O6PrefixExhaustion.CofinalBound b a) :
    ∃ k : ℕ, liminf (fun j => b j a) atTop ≤ (k : ℝ≥0∞) := by
  obtain ⟨k,hk⟩ := h
  refine ⟨k,?_⟩
  rw [liminf_eq_iSup_iInf_of_nat]
  apply iSup_le
  intro n
  obtain ⟨j,hj,hb⟩ := hk n
  exact iInf_le_of_le j (iInf_le_of_le hj hb)

section Graph

variable {d : ℕ} {K : Type*} [MeasurableSpace K]
variable (G : Model d K) (b : Bool)
variable (A : H G →L[ℝ] H G →L[ℝ] H G)
variable {ν : ℝ} (hν : 0 < ν) (r : ℕ)

def graphAction (a : H G) (T : ℝ) : ℝ≥0∞ :=
  ∫⁻ t in Ioo 0 T, ENNReal.ofReal
    (‖Q (physical G b) (r+1) (middleField G b A hν a t)‖^4 / ν^3)

/-- The literal native critical graph action is compared with the
registered cutoff actions only on reached, positive closed slabs.
A finite-time global weak-limit construction is not an input. -/
def LocalActionTransfer {S : Type*} (graphDatum : S → H G)
    (cutoff : ℕ → ℕ → S → ℝ≥0∞) : Prop :=
  ∀ (a : S) (n : ℕ) (T : ℝ), T ≤ DimensionalGGHMMSM.horizon n →
    Reaches G b A hν (graphDatum a) T →
    graphAction G b A hν r (graphDatum a) T ≤
      liminf (fun j => cutoff n j a) atTop

/-- Integrability and the unnormalized action cap from an extended
nonnegative normalized budget. In particular a divergent integral
cannot be made finite by converting it to Real. -/
theorem real_action_of_lintegral_cap {T : ℝ} (f : ℝ → ℝ) (k : ℕ)
    (meas : AEStronglyMeasurable f (volume.restrict (Ioo 0 T)))
    (pos : ∀ t, 0 ≤ f t)
    (cap : (∫⁻ t in Ioo 0 T, ENNReal.ofReal (f t / ν^3)) ≤ (k : ℝ≥0∞)) :
    IntegrableOn f (Ioo 0 T) ∧ (∫ t in Ioo 0 T, f t) ≤ (k : ℝ) * ν^3 := by
  let g : ℝ → ℝ := fun t => f t / ν^3
  have gn : ∀ᵐ t ∂volume.restrict (Ioo 0 T), 0 ≤ g t :=
    .of_forall fun t => div_nonneg (pos t) (pow_nonneg hν.le _)
  have hg : IntegrableOn g (Ioo 0 T) :=
    ⟨meas.div_const _, (hasFiniteIntegral_iff_ofReal gn).mpr
      (cap.trans_lt (ENNReal.natCast_lt_top k))⟩
  have hi : IntegrableOn f (Ioo 0 T) := by
    apply (hg.const_mul (ν^3)).congr
    exact .of_forall fun t => by
      dsimp [g]
      field_simp [hν.ne']
  have hb : ENNReal.ofReal (∫ t in Ioo 0 T, g t) ≤ ENNReal.ofReal (k : ℝ) := by
    rw [ofReal_integral_eq_lintegral_ofReal hg gn]
    simpa [g] using cap
  have hr := (ENNReal.ofReal_le_ofReal_iff (Nat.cast_nonneg k)).mp hb
  refine ⟨hi,?_⟩
  apply (div_le_iff₀ (pow_pos hν 3)).mp
  simpa only [g,integral_div] using hr

/-- Canonical local graph continuation, with actual kinetic cancellation
instead of a small critical initial norm. The action bound on reached
slabs is the only additional continuation estimate. -/
theorem all_horizons_of_local_action
    (a : H G) (emb : Embeddings G b A hν)
    (cancel : ∀ u : H G,
      ⟪Q (kinetic G) r (A (SpectralInterpolation.middle G u)
        (SpectralInterpolation.middle G u)), Q (kinetic G) r u⟫_ℝ = 0)
    (cap : ∀ T : ℝ, 0 < T → ∃ k : ℕ, ∀ S ∈ Ioo 0 T,
      Reaches G b A hν a S → graphAction G b A hν r a S ≤ (k : ℝ≥0∞)) :
    ∀ T, 0 < T → Reaches G b A hν a T := by
  obtain ⟨c,he,hc⟩ := emb 1 zero_lt_one
  have start := CriticalContinuation.localStart G b A zero_lt_one hν he hc
  apply CriticalLifetime.all_horizons G b A hν a emb start
  intro T hT u q p
  have reaches : ∀ S ∈ Ioo 0 T, Reaches G b A hν a S := by
    intro S hS
    obtain ⟨x,hi,hx,_,_⟩ := p S hS.1 hS.2
    exact ⟨hS.1,x,hi,hx⟩
  have canonical := CriticalLifetime.prefixes_of_reaches G b A hν a emb reaches
  obtain ⟨k,hk⟩ := cap T hT
  apply CriticalExtension.strict_extension G b (-A) hT hν a u q _ p start
  apply CriticalInhomogeneous.criterion G b hT hν p r
    (E := ‖Q (kinetic G) r a‖^2) (C := (k : ℝ)*ν^3)
  · intro t ht
    obtain ⟨S,htS,hST⟩ := exists_between ht.2
    have hS : 0 < S := ht.1.trans_lt htS
    obtain ⟨x,hi,hx,tr,_⟩ := p S hS hST
    have htI : t ∈ Icc 0 S := ⟨ht.1,htS.le⟩
    have eq := CriticalGraphBudget.kinetic G (kinetic G) r b hS x A
      ((solves_iff G b (-A) hS hν x).mp hx) cancel t htI
    change ‖Q (kinetic G) r (trace G hS x t)‖^2 +
      2*ν*(∫ z in Icc 0 t, CriticalGraphBudget.magnitude G (kinetic G) r b
        (x.1.2.1 z)) = ‖Q (kinetic G) r x.1.1‖^2 at eq
    rw [tr htI,hi] at eq
    have hd : 0 ≤ ∫ z in Icc 0 t,
        CriticalGraphBudget.magnitude G (kinetic G) r b (x.1.2.1 z) :=
      integral_nonneg (fun _ => sq_nonneg _)
    linarith only [eq,mul_nonneg (show 0 ≤ 2*ν by positivity) hd]
  · intro S hS
    obtain ⟨x,hi,hx,_,hm⟩ := p S hS.1 hS.2
    obtain ⟨y,yi,hy,_,hn⟩ := canonical S hS.1 hS.2
    have eq := CriticalLifetime.unique_slab G b A hν hS.1 emb x y
      (hi.trans yi.symm) hx hy
    have same : q =ᵐ[volume.restrict (Ioo 0 S)] middleField G b A hν a := by
      rw [← eq] at hn
      exact (hm.symm.trans hn).filter_mono
        (ae_mono (Measure.restrict_mono Ioo_subset_Icc_self le_rfl))
    let f : ℝ → ℝ := fun t => ‖Q (physical G b) (r+1) (q t)‖^4
    have mq := (CriticalInhomogeneous.prefix_kinetic G b hν p r hS).1
    have mf : AEStronglyMeasurable f (volume.restrict (Ioo 0 S)) :=
      ((Q (physical G b) (r+1)).continuous.comp_aestronglyMeasurable mq).norm.pow 4
    have hf : (∫⁻ t in Ioo 0 S, ENNReal.ofReal (f t/ν^3)) =
        graphAction G b A hν r a S := by
      unfold graphAction
      apply lintegral_congr_ae
      filter_upwards [same] with t ht
      simp only [f,ht]
    apply real_action_of_lintegral_cap hν f k mf (fun _ => by positivity)
    rw [hf]
    exact hk S hS (reaches S hS)

/-- At one datum, cofinal action bounds at the integer horizons are
enough for global graph continuation. No bound on a fixed common
cutoff subsequence or on the action after a possible singularity is
needed. -/
theorem reaches_of_cofinal_local_action {S : Type*}
    (graphDatum : S → H G) (cutoff : ℕ → ℕ → S → ℝ≥0∞)
    (emb : Embeddings G b A hν)
    (cancel : ∀ u : H G,
      ⟪Q (kinetic G) r (A (SpectralInterpolation.middle G u)
        (SpectralInterpolation.middle G u)), Q (kinetic G) r u⟫_ℝ = 0)
    (transfer : LocalActionTransfer G b A hν r graphDatum cutoff)
    (a : S) (ht : ∀ n, O6PrefixExhaustion.CofinalBound (cutoff n) a) :
    ∀ T, 0 < T → Reaches G b A hν (graphDatum a) T := by
  apply all_horizons_of_local_action G b A hν r (graphDatum a) emb cancel
  intro T hT
  obtain ⟨n,hn⟩ := exists_nat_gt T
  have hN : T ≤ DimensionalGGHMMSM.horizon n := by
    unfold DimensionalGGHMMSM.horizon
    linarith
  obtain ⟨k,hk⟩ := liminf_le_of_cofinalBound (cutoff n) a (ht n)
  exact ⟨k,fun S hS hs => (transfer a n S (hS.2.le.trans hN) hs).trans hk⟩

end Graph

section PhysicalReceiver
variable {d : ℕ} {K Ω : Type*} [MeasurableSpace K] [MeasurableSpace Ω]
  [TopologicalSpace Ω]
variable (G : Model d K) (b : Bool)
variable (A : H G →L[ℝ] H G →L[ℝ] H G) {ν : ℝ} (hν : 0 < ν) (r : ℕ)
variable (M : D3_QFB.EnergyPath.Space d Ω)
variable {S : Type*} [MeasurableSpace S]
open D3_QFB.EnergyPath WeakQFDimensional

/-- O6 receiver using the exact physical cutoffBudget, the native
critical graph, and its same-original-trace readout. The readout is
a calibration of the global graph supplied by O4, not a construction
of a global Galerkin weak limit. -/
theorem O6_PREFIX_OF_LOCAL_GRAPH_ACTION
    (μ : Measure S) [IsProbabilityMeasure μ]
    (datum : S → Field M) (graphDatum : S → H G)
    (midpointCharge : Field M → ℝ≥0∞)
    (v : ℕ → S → ℝ → Field M)
    (emb : Embeddings G b A hν)
    (cancel : ∀ u : H G,
      ⟪CriticalMetric.Q (kinetic G) r (A (SpectralInterpolation.middle G u)
        (SpectralInterpolation.middle G u)), CriticalMetric.Q (kinetic G) r u⟫_ℝ = 0)
    (transfer : LocalActionTransfer G b A hν r graphDatum
      (O6PrefixExhaustion.cutoffBudget M midpointCharge ν v))
    (readout : ∀ a : S,
      (∀ T, 0 < T → Reaches G b A hν (graphDatum a) T) →
      ∃ p : LHPath M ν (datum a), ∀ n : ℕ,
        DimensionalGGHMMSM.action M midpointCharge ν p.1
          (Icc 0 (DimensionalGGHMMSM.horizon n)) ≤
        graphAction G b A hν r (graphDatum a) (DimensionalGGHMMSM.horizon n))
    (tight : ∀ n, O6PrefixExhaustion.CofinalTight μ
      (O6PrefixExhaustion.cutoffBudget M midpointCharge ν v n)) :
    ∀ᵐ a ∂μ, ∃ p : LHPath M ν (datum a), ∀ n : ℕ,
      DimensionalGGHMMSM.action M midpointCharge ν p.1
        (Icc 0 (DimensionalGGHMMSM.horizon n)) < ⊤ := by
  have hb : ∀ᵐ a ∂μ, ∀ n : ℕ, O6PrefixExhaustion.CofinalBound
      (O6PrefixExhaustion.cutoffBudget M midpointCharge ν v n) a :=
    ae_all_iff.mpr (fun n =>
      O6PrefixExhaustion.ae_cofinalBound_of_cofinalTight μ _ (tight n))
  filter_upwards [hb] with a ha
  have reach := reaches_of_cofinal_local_action G b A hν r graphDatum _ emb cancel
    transfer a ha
  obtain ⟨p,hp⟩ := readout a reach
  refine ⟨p,?_⟩
  intro n
  have hT : 0 < DimensionalGGHMMSM.horizon n := by
    unfold DimensionalGGHMMSM.horizon
    positivity
  obtain ⟨k,hk⟩ := liminf_le_of_cofinalBound _ a (ha n)
  exact (hp n).trans_lt (((transfer a n _ le_rfl (reach _ hT)).trans hk).trans_lt
    (ENNReal.natCast_lt_top k))

end PhysicalReceiver

#check @all_horizons_of_local_action
#check @reaches_of_cofinal_local_action
#check @O6_PREFIX_OF_LOCAL_GRAPH_ACTION

end
end AttackOnStokes.Bridges.O6LocalFrontContinuation
