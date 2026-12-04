import Spine.Bridges.DimensionalGGHMMSM
import Spine.Bridges.CriticalGlobal
import Spine.Bridges.CriticalRestartRestriction

/-! O3.1: native calibrated restart action. Candidate, not a work-pass
receipt. The same-path physical readout is an explicit remaining bridge.
No uniqueness of energy paths is inferred from graph uniqueness. -/

namespace AttackOnStokes.Bridges.O3RestartAction
open MeasureTheory Set Filter
open scoped ENNReal Topology Interval
noncomputable section

theorem native_margin {C D nu m : ℝ} (hnu : 0 < nu)
    (hCD : C ≤ D) (hm : 0 ≤ m) (small : D * m < nu / 2) :
    C * m < nu := by
  have h := mul_le_mul_of_nonneg_right hCD hm
  linarith

theorem half_margin_cap {C D nu m : ℝ} (hnu : 0 < nu) (hD : 0 < D)
    (hCD : C ≤ D) (hm : 0 ≤ m) (small : D * m < nu / 2) :
    m ^ 4 / (2 * (nu - C * m)) ≤ nu ^ 3 / (16 * D ^ 4) := by
  have hCm := mul_le_mul_of_nonneg_right hCD hm
  have hden : nu ≤ 2 * (nu - C * m) := by linarith
  have hpos : 0 < 2 * (nu - C * m) := hnu.trans_le hden
  have hD2 : 0 < 2 * D := by positivity
  have htrace : m ≤ nu / (2 * D) := by
    apply (le_div_iff₀ hD2).2
    nlinarith only [small]
  have hp := pow_le_pow_left₀ hm htrace 4
  calc
    _ ≤ m ^ 4 / nu := (div_le_div_iff₀ hpos hnu).2
      (mul_le_mul_of_nonneg_left hden (pow_nonneg hm 4))
    _ ≤ (nu / (2 * D)) ^ 4 / nu := div_le_div_of_nonneg_right hp hnu.le
    _ = _ := by field_simp [hnu.ne', hD.ne'] <;> ring

section Native
open FourierTrace CriticalMetric CriticalLifetime
variable {d : ℕ} {K : Type*} [MeasurableSpace K]
    (M : Model d K) (b : Bool)
    (B : H M →L[ℝ] H M →L[ℝ] H M) (n : ℕ)
    {nu : ℝ} (hnu : 0 < nu) (a : H M)

theorem native_global_cap {C D : ℝ} (hD : 0 < D) (hCD : C ≤ D)
    (small : D * ‖Q (physical M b) n a‖ < nu / 2)
    (global : CriticalGlobal.Conclusion M b B n hnu a C) :
    let f := fun t => ‖Q (physical M b) (n+1)
      (middleField M b B hnu a t)‖ ^ 4
    IntegrableOn f (Ioi 0) ∧
      (∫ t in Ioi 0, f t) ≤ nu ^ 3 / (16 * D ^ 4) := by
  dsimp only [CriticalGlobal.Conclusion] at global
  exact ⟨global.2.1, global.2.2.trans
    (half_margin_cap hnu hD hCD (norm_nonneg _) small)⟩

theorem euclidean_cap (n : ℕ) {nu D : ℝ} (hnu : 0 < nu) (hD : 0 < D)
    (a : H (CriticalEuclidean.M n))
    (hCD : CriticalDomainBudget.euclideanD n ≤ D)
    (small : D * ‖Q (physical _ true) n a‖ < nu / 2) :
    let f := fun t => ‖Q (physical _ true) (n+1)
      (middleField _ true (SpatialFlux.Euclidean.B n) hnu a t)‖ ^ 4
    IntegrableOn f (Ioi 0) ∧
      (∫ t in Ioi 0, f t) ≤ nu ^ 3 / (16 * D ^ 4) := by
  have global := CriticalGlobal.euclidean n hnu a
    (native_margin hnu hCD (norm_nonneg _) small)
  exact native_global_cap _ true (SpatialFlux.Euclidean.B n) n hnu a
    hD hCD small global

theorem periodic_cap (n : ℕ) {nu D : ℝ} (hnu : 0 < nu) (hD : 0 < D)
    (a : H (CriticalPeriodic.M n false))
    (hCD : CriticalDomainBudget.periodicD n ≤ D)
    (small : D * ‖Q (physical _ true) n a‖ < nu / 2) :
    let f := fun t => ‖Q (physical _ true) (n+1)
      (middleField _ true (SpatialFlux.Periodic.B n false) hnu a t)‖ ^ 4
    IntegrableOn f (Ioi 0) ∧
      (∫ t in Ioi 0, f t) ≤ nu ^ 3 / (16 * D ^ 4) := by
  have global := CriticalGlobal.periodic n hnu a
    (native_margin hnu hCD (norm_nonneg _) small)
  exact native_global_cap _ true (SpatialFlux.Periodic.B n false) n hnu a
    hD hCD small global
end Native

/-- Translation with the actual half-line measure, even for an infinite charge. -/
theorem shifted_lintegral_le (f : ℝ → ℝ≥0∞) {s delta : ℝ}
    (hs : s < delta) :
    (∫⁻ t in Ici delta, f t) ≤ ∫⁻ r in Ioi 0, f (r+s) := by
  let e : ℝ ≃ᵐ ℝ :=
    { toEquiv :=
        { toFun := fun r => r+s
          invFun := fun t => t-s
          left_inv := by intro r; dsimp; ring
          right_inv := by intro t; dsimp; ring }
      measurable_toFun := measurable_id.add_const s
      measurable_invFun := measurable_id.sub_const s }
  have he : MeasurableEmbedding (fun r : ℝ => r+s) := e.measurableEmbedding
  have hpre : (fun r : ℝ => r+s) ⁻¹' Ioi s = Ioi 0 := by
    ext r
    simp only [mem_preimage, mem_Ioi]
    constructor <;> intro h <;> linarith
  have mp := (measurePreserving_add_right (volume : Measure ℝ) s).restrict_preimage
    (s := Ioi s) measurableSet_Ioi
  rw [hpre] at mp
  calc
    _ ≤ ∫⁻ t in Ioi s, f t := lintegral_mono_set (fun _ ht => hs.trans_le ht)
    _ = _ := (mp.lintegral_comp_emb he f).symm

theorem normalized_reference_cap {f : ℝ → ℝ} {nu D : ℝ}
    (hnu : 0 < nu) (hD : 0 < D)
    (hf : IntegrableOn f (Ioi 0)) (hn : ∀ t, 0 ≤ f t)
    (hb : (∫ t in Ioi 0, f t) ≤ nu ^ 3 / (16 * D ^ 4)) :
    (∫⁻ t in Ioi 0, ENNReal.ofReal (f t) / ENNReal.ofReal (nu ^ 3)) ≤
      DimensionalGGHMMSM.tailCap D := by
  have hnu3 : 0 < nu ^ 3 := pow_pos hnu 3
  have hm : AEMeasurable (fun t => ENNReal.ofReal (f t))
      (volume.restrict (Ioi 0)) :=
    ENNReal.measurable_ofReal.comp_aemeasurable hf.aestronglyMeasurable.aemeasurable
  have hi : (∫⁻ t in Ioi 0, ENNReal.ofReal (f t) / ENNReal.ofReal (nu ^ 3)) =
      ENNReal.ofReal ((∫ t in Ioi 0, f t) / nu ^ 3) := by
    rw [ENNReal.ofReal_div_of_pos hnu3]
    simp_rw [div_eq_mul_inv]
    rw [lintegral_mul_const'' _ hm,
      ← ofReal_integral_eq_lintegral_ofReal hf (.of_forall hn)]
  rw [hi, DimensionalGGHMMSM.tailCap]
  apply ENNReal.ofReal_le_ofReal
  calc
    _ ≤ (nu ^ 3 / (16 * D ^ 4)) / nu ^ 3 := div_le_div_of_nonneg_right hb hnu3.le
    _ = _ := by field_simp [hnu.ne', hD.ne'] <;> ring

section Physical
open D3_QFB.EnergyPath
variable {d : ℕ} {Omega : Type*} [MeasurableSpace Omega] [TopologicalSpace Omega]
    (M : Space d Omega)

/-- Physical readout equality must be supplied by the actual restart
comparison and Plancherel calibration. -/
theorem physical_tail_cap (mid : Field M → ℝ≥0∞) (u : ℝ → Field M)
    (f : ℝ → ℝ) {nu D s delta : ℝ}
    (hnu : 0 < nu) (hD : 0 < D) (hs : s < delta)
    (hf : IntegrableOn f (Ioi 0)) (hn : ∀ t, 0 ≤ f t)
    (hb : (∫ t in Ioi 0, f t) ≤ nu ^ 3 / (16 * D ^ 4))
    (same : ∀ᵐ r ∂volume.restrict (Ioi 0),
      (mid (u (r+s))) ^ 2 = ENNReal.ofReal (f r)) :
    DimensionalGGHMMSM.action M mid nu u (Ici delta) ≤
      DimensionalGGHMMSM.tailCap D := by
  unfold DimensionalGGHMMSM.action
  calc
    _ ≤ ∫⁻ r in Ioi 0, (mid (u (r+s))) ^ 2 / ENNReal.ofReal (nu ^ 3) :=
      shifted_lintegral_le _ hs
    _ = ∫⁻ r in Ioi 0, ENNReal.ofReal (f r) / ENNReal.ofReal (nu ^ 3) := by
      apply lintegral_congr_ae
      filter_upwards [same] with r hr
      rw [hr]
    _ ≤ _ := normalized_reference_cap hnu hD hf hn hb
end Physical

#check @euclidean_cap
#check @periodic_cap
#check @physical_tail_cap
end
end AttackOnStokes.Bridges.O3RestartAction
