import Spine.Bridges.O6ProjectedResponse
import Spine.Bridges.O6SpectralLimit

/-!
# O6: native spectral bands and critical action transfer

Use exactly StokesSpectrum.P (the registered Fourier cutoff), not an
arbitrary projection sequence. The native graph-to-L4 map followed by
the physical midpoint multiplier computes the finite-slab action.
Strong convergence of exact projected hits therefore gives convergence
of their actual graph actions. For O6's physical receiver the remaining
cutoff identification is stated as a slice equality, including the
normalization and the same original projected datum. No action bound,
probability tightness or global Galerkin limit is included in that
identification.

Source candidate only; native elaboration is pending.
-/

set_option autoImplicit false
set_option maxHeartbeats 1500000

namespace AttackOnStokes.Bridges.O6BandActionTransfer
open MeasureTheory Set Filter FourierTrace StokesSpectrum
open scoped ENNReal Topology InnerProductSpace Interval
open AttackOnStokes
open O6ProjectedResponse
noncomputable section

local instance : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩

section Fourth

variable {V A : Type*} [NormedAddCommGroup V] [MeasurableSpace A]

/-- Fourth-power Lp norm, retaining the nonnegative integral. -/
theorem fourth_enorm (μ : Measure A) (f : Lp V 4 μ) :
    ‖f‖ₑ^4 = ∫⁻ t, ‖f t‖ₑ^4 ∂μ := by
  rw [Lp.enorm_def, eLpNorm_eq_lintegral_rpow_enorm_toReal
    (by norm_num : (4 : ℝ≥0∞) ≠ 0) (by norm_num : (4 : ℝ≥0∞) ≠ ⊤)]
  simp only [ENNReal.toReal_ofNat]
  rw [← ENNReal.rpow_natCast _ 4, ← ENNReal.rpow_mul]
  norm_num [ENNReal.rpow_one, ENNReal.rpow_natCast]

end Fourth

section Native

open GraphData CriticalMetric
variable {d : ℕ} {K : Type*} [MeasurableSpace K] (G : Model d K)
variable {b : Bool} {T ν c : ℝ} {hT : 0 < T} {hν : 0 < ν}
variable (emb : Bounded G b hT hν c) (hc : 0 ≤ c)

theorem band_norm (j : ℕ) : ‖StokesSpectrum.P G j‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro a
  simpa only [one_mul] using (FourierTrace.scale G).contraction j a

/-- The actual native cutoff multiplier gives graph convergence on a
reached slab for any exact projected solutions on that slab. -/
theorem native_band_hits_tendsto
    (B : H G →L[ℝ] H G →L[ℝ] H G) (sym : ∀ x y, B x y = B y x)
    (a : H G) (x : Data G T) (u : ℕ → Data G T)
    (hx : criticalDuhamelGraph (quadratic G emb hc B) x =
      (ResponseCoordinates.coordinates G hν).symm (a,0))
    (hit : ∀ j, criticalDuhamelGraph
      (quadratic G emb hc (projectB (StokesSpectrum.P G j) B)) (u j) =
      (ResponseCoordinates.coordinates G hν).symm (StokesSpectrum.P G j a,0)) :
    Tendsto u atTop (𝓝 x) :=
  native_projected_hits_of_strong G emb hc B sym (StokesSpectrum.P G)
    (band_norm G) (FourierTrace.scale G).strong a x u hx hit

/-- Continuous readout of the physical homogeneous midpoint on the
registered finite-slab L4 space. The exponent r+1 encodes order
(d-1)/2 for r=d-2. -/
def actionRead (r : ℕ) : Data G T →L[ℝ] L4 G T :=
  ((CriticalMetric.Q (physical G b) (r+1)).compLpL 4
    (volume.restrict (Icc 0 T))).comp (embedding G emb hc)

theorem actionRead_ae (r : ℕ) (x : Data G T) :
    (actionRead G emb hc r x : ℝ → H G) =ᵐ[volume.restrict (Icc 0 T)]
      fun t => CriticalMetric.Q (physical G b) (r+1)
        (GraphData.mid G (b:=b) (hT:=hT) (hν:=hν) x t) := by
  filter_upwards [(CriticalMetric.Q (physical G b) (r+1)).coeFn_compLpL
    (embedding G emb hc x), embedding_ae G emb hc x] with t h₁ h₂
  exact h₁.trans (congrArg (CriticalMetric.Q (physical G b) (r+1)) h₂)

def slabAction (r : ℕ) (x : Data G T) : ℝ≥0∞ :=
  ‖actionRead G emb hc r x‖ₑ^4 / ENNReal.ofReal (ν^3)

theorem slabAction_continuous (r : ℕ) : Continuous (slabAction G emb hc r) := by
  have hn : ENNReal.ofReal (ν^3) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (pow_pos hν 3)).ne'
  exact (ENNReal.continuous_div_const _ hn).comp
    ((ENNReal.continuous_pow 4).comp
      (continuous_enorm.comp (actionRead G emb hc r).continuous))

theorem slabAction_integral (r : ℕ) (x : Data G T) :
    slabAction G emb hc r x =
      ∫⁻ t in Icc 0 T, ENNReal.ofReal
        (‖CriticalMetric.Q (physical G b) (r+1)
          (GraphData.mid G (b:=b) (hT:=hT) (hν:=hν) x t)‖^4 / ν^3) := by
  let f := actionRead G emb hc r x
  have hf : AEMeasurable (fun t => ‖f t‖ₑ^4) (volume.restrict (Icc 0 T)) :=
    (f.aestronglyMeasurable.enorm.aemeasurable.pow_const 4)
  change ‖f‖ₑ^4 / ENNReal.ofReal (ν^3) = _
  rw [fourth_enorm (volume.restrict (Icc 0 T)) f, div_eq_mul_inv,
    ← lintegral_mul_const'' _ hf]
  apply lintegral_congr_ae
  filter_upwards [actionRead_ae G emb hc r x] with t ht
  change ‖f t‖ₑ^4 * (ENNReal.ofReal (ν^3))⁻¹ = _
  rw [show f t = _ from ht, ENNReal.ofReal_div_of_pos (pow_pos hν 3),
    ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm, div_eq_mul_inv]

/-- The finite-slab critical action is continuous in the actual graph
data, not only lower semicontinuous in energy-space trajectories. -/
theorem band_actions_tendsto
    (B : H G →L[ℝ] H G →L[ℝ] H G) (sym : ∀ x y, B x y = B y x)
    (a : H G) (x : Data G T) (u : ℕ → Data G T) (r : ℕ)
    (hx : criticalDuhamelGraph (quadratic G emb hc B) x =
      (ResponseCoordinates.coordinates G hν).symm (a,0))
    (hit : ∀ j, criticalDuhamelGraph
      (quadratic G emb hc (projectB (StokesSpectrum.P G j) B)) (u j) =
      (ResponseCoordinates.coordinates G hν).symm (StokesSpectrum.P G j a,0)) :
    Tendsto (fun j => slabAction G emb hc r (u j)) atTop
      (𝓝 (slabAction G emb hc r x)) :=
  (slabAction_continuous G emb hc r).continuousAt.tendsto.comp
    (native_band_hits_tendsto G emb hc B sym a x u hx hit)

end Native

section Transfer
open CriticalEndpoint CriticalLifetime CriticalMetric
open O6LocalFrontContinuation O6PrefixExhaustion
open D3_QFB.EnergyPath WeakQFDimensional
variable {d : ℕ} {K Ω : Type*} [MeasurableSpace K] [MeasurableSpace Ω]
  [TopologicalSpace Ω]
variable (G : Model d K) (b : Bool)
variable (B : H G →L[ℝ] H G →L[ℝ] H G)
variable {ν : ℝ} (hν : 0 < ν) (r : ℕ)
variable (M : D3_QFB.EnergyPath.Space d Ω)
variable {S : Type*}

/-- On each reached slab, the physical cutoff is represented by the
exact native band equation. Its midpoint charge is the corresponding
weighted norm, and the reference readout agrees with the canonical
middle field. No action convergence is assumed in this calibration. -/
def BandCalibration (graphDatum : S → H G)
    (midpointCharge : D3_QFB.EnergyPath.Field M → ℝ≥0∞)
    (v : ℕ → S → ℝ → D3_QFB.EnergyPath.Field M) : Prop :=
  ∀ (a : S) (T : ℝ) (hT : 0 < T),
    Reaches G b B hν (graphDatum a) T →
    ∃ (c : ℝ) (emb : GraphData.Bounded G b hT hν c) (hc : 0 ≤ c)
      (x : GraphData.Data G T) (u : ℕ → GraphData.Data G T),
      criticalDuhamelGraph (quadratic G emb hc B) x =
        (ResponseCoordinates.coordinates G hν).symm (graphDatum a,0) ∧
      (∀ j, criticalDuhamelGraph
        (quadratic G emb hc (projectB (StokesSpectrum.P G j) B)) (u j) =
          (ResponseCoordinates.coordinates G hν).symm
            (StokesSpectrum.P G j (graphDatum a),0)) ∧
      (GraphData.mid G (b:=b) (hT:=hT) (hν:=hν) x =ᵐ[volume.restrict (Icc 0 T)]
        middleField G b B hν (graphDatum a)) ∧
      ∀ j, ∀ᵐ t ∂volume.restrict (Icc 0 T),
        midpointCharge (v j a t) =
          ENNReal.ofReal
            (‖CriticalMetric.Q (physical G b) (r+1)
              (GraphData.mid G (b:=b) (hT:=hT) (hν:=hν) (u j) t)‖^2)

/-- The local action transfer in the O6 continuation receiver now follows
from the actual spectral cutoff family and the slice calibration.
This comparison is with the full physical horizon budget, not a
separate arbitrary graph cost. -/
theorem localActionTransfer_of_bandCalibration
    (sym : ∀ x y, B x y = B y x)
    (graphDatum : S → H G)
    (midpointCharge : D3_QFB.EnergyPath.Field M → ℝ≥0∞)
    (v : ℕ → S → ℝ → D3_QFB.EnergyPath.Field M)
    (cal : BandCalibration G b B hν r M graphDatum midpointCharge v) :
    LocalActionTransfer G b B hν r graphDatum
      (cutoffBudget M midpointCharge ν v) := by
  intro a n T hTN reach
  obtain ⟨hT, z, hz⟩ := reach
  have reach' : Reaches G b B hν (graphDatum a) T := ⟨hT,z,hz⟩
  obtain ⟨c,emb,hc,x,u,hx,hit,ref,read⟩ := cal a T hT reach'
  have href : graphAction G b B hν r (graphDatum a) T =
      slabAction G emb hc r x := by
    rw [slabAction_integral]
    unfold graphAction
    rw [Measure.restrict_congr_set (μ:=volume) (Ioo_ae_eq_Icc (a:=0) (b:=T))]
    apply lintegral_congr_ae
    filter_upwards [ref] with t ht
    rw [ht]
  have hcut (j : ℕ) : slabAction G emb hc r (u j) ≤
      cutoffBudget M midpointCharge ν v n j a := by
    rw [slabAction_integral]
    unfold cutoffBudget DimensionalGGHMMSM.action
    apply le_trans _ (lintegral_mono_set (Icc_subset_Icc_right hTN))
    apply le_of_eq
    apply lintegral_congr_ae
    filter_upwards [read j] with t ht
    rw [ht, ← ENNReal.ofReal_pow (sq_nonneg _),
      ← pow_mul, ENNReal.ofReal_div_of_pos (pow_pos hν 3)]
    norm_num
  have hconv := band_actions_tendsto G emb hc B sym (graphDatum a) x u r hx hit
  rw [href, ← hconv.liminf_eq]
  rw [liminf_eq_iSup_iInf_of_nat,liminf_eq_iSup_iInf_of_nat]
  exact iSup_mono (fun k => iInf_mono (fun j => iInf_mono (fun _ => hcut j)))

end Transfer

#check @native_band_hits_tendsto
#check @band_actions_tendsto
#check @localActionTransfer_of_bandCalibration

end
end AttackOnStokes.Bridges.O6BandActionTransfer
