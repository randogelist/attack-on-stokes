import XRegular.QNSEDPhysicalRestart
import XRegular.QFAUniformRestart
import XRegular.QFAEnstrophyControl

/-! Exact restart times and uniqueness of whole-space Leray–Hopf futures. -/
namespace MethbokeAddon.QuasiFeffermanA

open Filter MeasureTheory Set QFA.Representation
open scoped Interval Topology

/-- Admissible energy starts occur arbitrarily close on the right of every
nonnegative time, with an arbitrary finite upper bound. -/
theorem LerayHopf.frequently_energyStart {ν s T : ℝ} {a : SpatialL2}
    {u : Velocity} {G : WeakGradient} (hu : LerayHopf ν a u G) (hs : 0 ≤ s) (hT : s < T) :
    ∃ᶠ q in 𝓝[>] s, q ∈ Ioo s T ∧ EnergyStart ν u G q := by
  apply Filter.frequently_iff.mpr
  intro U hU
  obtain ⟨b, hb, hsub⟩ := (mem_nhdsGT_iff_exists_mem_Ioc_Ioo_subset hT).mp hU
  have hn : volume (Ioo s b) ≠ 0 := by
    rw [Real.volume_Ioo]
    exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr hb.1)).ne'
  have ae := (hu.energy_starts T (hs.trans_lt hT)).filter_mono
    (ae_mono (Measure.restrict_mono_set volume (Ioo_subset_Ioo hs hb.2)))
  obtain ⟨q, hq, he⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hn ae
  exact ⟨q, hsub hq, ⟨hq.1, hq.2.trans_le hb.2⟩, he⟩

private theorem energyStart_of_approaching_starts {ν s : ℝ} {a : SpatialL2}
    {u : Velocity} {G : WeakGradient} (hu : LerayHopf ν a u G) (hs : 0 ≤ s)
    (L : Filter ℝ) (hwithin : ∀ t, s < t → L ≤ 𝓝[Icc 0 t] s)
    (htrace : Tendsto u L (𝓝 (u s)))
    (hstarts : ∀ t, s < t → ∃ᶠ q in L, q ≤ t ∧ EnergyStart ν u G q) :
    EnergyStart ν u G s := by
  intro t hst
  rcases hst.eq_or_lt with rfl | hst
  · simp
  have ht := hs.trans_lt hst
  let D := fun q => gradientEnergy (G q)
  have hc : ContinuousOn (fun q => ∫ r in t..q, D r) (Icc 0 t) := by
    simpa only [uIcc_of_le ht.le] using intervalIntegral.continuousOn_primitive_interval'
      (hu.energyProfile.gradientEnergy_intervalIntegrable ht) (a := t) right_mem_uIcc
  have hlim : Tendsto (fun q => ∫ r in q..t, D r) L (𝓝 (∫ r in s..t, D r)) := by
    have h := (hc s ⟨hs, hst.le⟩).tendsto.mono_left (hwithin t hst)
    simpa only [← intervalIntegral.integral_symm] using h.neg
  have he : Tendsto (fun q => velocityEnergy (u q)) L (𝓝 (velocityEnergy (u s))) :=
    htrace.norm.pow 2
  exact le_of_tendsto_of_tendsto_of_frequently
    (tendsto_const_nhds.add (hlim.const_mul (2 * ν))) he
    ((hstarts t hst).mono fun q hq => hq.2 t hq.1)

/-- For an actual whole-space weak trajectory a strong right trace suffices
for the energy inequality from that very time to every later time. -/
theorem LerayHopf.energyStart_of_strong_right_trace {ν s : ℝ} {a : SpatialL2}
    {u : Velocity} {G : WeakGradient} (hu : LerayHopf ν a u G) (hs : 0 ≤ s)
    (htrace : Tendsto u (𝓝[>] s) (𝓝 (u s))) : EnergyStart ν u G s := by
  apply energyStart_of_approaching_starts hu hs (𝓝[>] s) _ htrace
  · intro t hst
    exact (hu.frequently_energyStart hs hst).mono fun q hq => ⟨hq.1.2.le, hq.2⟩
  · intro t hst
    rw [← nhdsWithin_Ioc_eq_nhdsGT hst]
    exact nhdsWithin_mono _ (fun q hq => ⟨hs.trans hq.1.le, hq.2⟩)

/-- At a positive time where the original path is strongly continuous from
the left, the energy inequality holds from that time to every later time. -/
theorem LerayHopf.energyStart_of_strong_left_trace {ν s : ℝ} {a : SpatialL2}
    {u : Velocity} {G : WeakGradient} (hu : LerayHopf ν a u G) (hs : 0 < s)
    (htrace : Tendsto u (𝓝[<] s) (𝓝 (u s))) : EnergyStart ν u G s := by
  apply energyStart_of_approaching_starts hu hs.le (𝓝[<] s) _ htrace
  · intro t hst
    apply Filter.frequently_iff.mpr
    intro U hU
    obtain ⟨b, hb, hsub⟩ := (mem_nhdsLT_iff_exists_mem_Ico_Ioo_subset hs).mp hU
    have hn : volume (Ioo b s) ≠ 0 := by
      rw [Real.volume_Ioo]
      exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr hb.2)).ne'
    have ae := (hu.energy_starts s hs).filter_mono
      (ae_mono (Measure.restrict_mono_set volume (Ioo_subset_Ioo hb.1 le_rfl)))
    obtain ⟨q, hq, he⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hn ae
    exact ⟨q, hsub hq, hq.2.le.trans hst.le, he⟩
  · intro t hst
    rw [← nhdsWithin_Ico_eq_nhdsLT hs]
    exact nhdsWithin_mono _ (fun q hq => ⟨hq.1, hq.2.le.trans hst.le⟩)

/-- The translated original trajectory is a full Leray–Hopf future at exactly
its strong right trace times. This gives the membership clause at every such
time, including times outside the initially supplied full-measure set. -/
theorem LerayHopf.shift_iff_strong_right_trace {ν s : ℝ} {a : SpatialL2}
    {u : Velocity} {G : WeakGradient} (hu : LerayHopf ν a u G) (hν : 0 ≤ ν) (hs : 0 ≤ s) :
    LerayHopf ν (u s) (fun t => u (s + t)) (fun t => G (s + t)) ↔
      Tendsto u (𝓝[>] s) (𝓝 (u s)) := by
  constructor
  · intro shifted
    apply hu.strong_right_trace hν hs
    intro t ht
    have h := shifted.energy_initial (t-s) (sub_nonneg.mpr ht)
    simpa only [add_sub_cancel, add_sub_cancel_left, add_comm s (t-s), sub_add_cancel,
      add_comm s _, intervalIntegral.integral_comp_add_right (f := fun q => gradientEnergy (G q)) s,
      zero_add] using h
  · intro trace
    have h := hu.timeTranslate hs (hu.energyStart_of_strong_right_trace hs trace)
    change LerayHopf ν (u s) (fun t => u (t + s)) (fun t => G (t + s)) at h
    simpa only [add_comm s] using h

/-- At a zero velocity trace of any original path, the entire uniqueness
clause is equivalent to strong right continuity at that time. -/
theorem LerayHopf.uniqueFuture_iff_strong_right_trace_of_zero {ν s : ℝ} {a : SpatialL2}
    {u : Velocity} {G : WeakGradient} (hu : LerayHopf ν a u G) (hν : 0 < ν)
    (hs : 0 ≤ s) (hz : u s = 0) : PhysicalRoot.UniqueFuture ν u G s ↔
      Tendsto u (𝓝[>] s) (𝓝 (u s)) := by
  constructor
  · intro h
    exact (hu.shift_iff_strong_right_trace hν.le hs).mp h.1
  · intro ht
    have shifted := (hu.shift_iff_strong_right_trace hν.le hs).mpr ht
    refine ⟨shifted, ?_⟩
    intro v H hv t htime
    rw [hz] at shifted hv
    exact (ZeroDatum.zeroDatum_velocity_eq_zero shifted hν.le htime).trans
      (ZeroDatum.zeroDatum_velocity_eq_zero hv hν.le htime).symm

/-- The signed relative energy inequality for one finite whole-space
reference and the actual velocity and gradient of a competing weak path. -/
def RestartRelativeBalance {T : ℝ} (ν : ℝ) (x : PhysicalRestartPath T)
    (v : Velocity) (H : WeakGradient) : Prop :=
  let e := fun t => v t - (restartWindowState x t).val 0
  let D := fun t (j : Fin 3) => H t j - (restartWindowState x t).val j.succ
  ∀ t ∈ Ioc 0 T, velocityEnergy (e t) + 2 * ν * (∫ q in (0 : ℝ)..t, gradientEnergy (D q)) ≤
    -2 * ∫ q in (0 : ℝ)..t, restartTransportPairing x e q

/-- Finite comparison estimates with arbitrarily long horizons from one
exact restart trace suffice for the all-future clause. The reference may
change with the horizon and the competing path. -/
theorem LerayHopf.uniqueFuture_of_cofinal_relative_balance
    {ν s : ℝ} {a : SpatialL2} {u : Velocity} {G : WeakGradient}
    (hu : LerayHopf ν a u G) (hν : 0 < ν) (hs : 0 ≤ s)
    (htrace : Tendsto u (𝓝[>] s) (𝓝 (u s)))
    (windows : ∀ v H, LerayHopf ν (u s) v H → ∀ A : ℝ, 0 < A →
      ∃ (T : ℝ) (hT : 0 < T) (x : PhysicalRestartPath T), A ≤ T ∧
        (x.val.1 ⟨0, le_rfl, hT.le⟩).val 0 = u s ∧
        RestartRelativeBalance ν x (fun t => u (s + t)) (fun t => G (s + t)) ∧
        RestartRelativeBalance ν x v H) : PhysicalRoot.UniqueFuture ν u G s := by
  have shifted := (hu.shift_iff_strong_right_trace hν.le hs).mpr htrace
  refine ⟨shifted, ?_⟩
  intro v H hv t ht
  obtain ⟨T, hT, x, hcover, hi, h₁, h₂⟩ := windows v H hv (t+1) (by linarith only [ht])
  let q : Icc (0 : ℝ) T := ⟨t, ht, (lt_add_one t).le.trans hcover⟩
  exact (shifted.eq_restart_on_Icc_of_relative_balance hν hT x hi h₁ q).trans
    (hv.eq_restart_on_Icc_of_relative_balance hν hT x hi h₂ q).symm

end MethbokeAddon.QuasiFeffermanA

namespace AttackOnStokes.QFAEquivalence3

open Filter MeasureTheory Set MethbokeAddon.QuasiFeffermanA QFA.Representation
open scoped Interval

/-- At the calibrated restart the original weak path supplies the kinetic
budget. If its enstrophy has a continuous profile with integrated cubic growth
up to a finite time, a full original-trace restart issues a mild window across
that time. -/
theorem exists_mild_window_crossing_of_calibrated_growth
    {ν T : ℝ} {a : SpatialL2} {u : Velocity} {G : WeakGradient}
    (hν : 0 < ν) (hu : LerayHopf ν a u G) (r : SafeH1Restart restartParameter ν a u G)
    (hrT : r.time < T) {D : ℝ → ℝ} (htrace : D r.time = gradientEnergy (G r.time))
    (hc : ContinuousOn D (Ico r.time T)) (hn : ∀ t ∈ Ico r.time T, 0 ≤ D t)
    (hD : D =ᵐ[volume.restrict (Ioo r.time T)] fun t => gradientEnergy (G t))
    (hg : ∀ b ∈ Ico r.time T, D b ≤ D r.time +
      (27 / (32 * Real.pi ^ 4 * ν ^ 3)) * ∫ t in r.time..b, D t ^ 3) :
    ∃ q ∈ Ioo r.time T, EnergyStart ν u G q ∧
      LerayHopf ν (u q) (QFA.Endpoints.Restart.timeTranslate q u)
        (QFA.Endpoints.Restart.timeTranslate q G) ∧
      ∃ (d : PhysicalH1Sigma) (w : H1MildWindow hν d),
        d.val 0 = u q ∧ (∀ j : Fin 3, d.val j.succ = G q j) ∧ T < q + w.duration := by
  have budget (b : ℝ) (hb : b ∈ Ico r.time T) :
      2 * ν * (∫ t in r.time..b, D t) ≤ velocityEnergy (u r.time) := by
    have eqI : (∫ t in r.time..b, D t) = ∫ t in r.time..b, gradientEnergy (G t) := by
      apply intervalIntegral.integral_congr_ae_restrict
      rw [uIoc_of_le hb.1]
      exact ae_restrict_of_ae_restrict_of_subset
        (show Ioc r.time b ⊆ Ioo r.time T from fun t ht => ⟨ht.1, ht.2.trans_lt hb.2⟩) hD
    rw [eqI]
    linarith only [r.energy_start b hb.1, velocityEnergy_nonneg (u b)]
  obtain ⟨K, hK⟩ := calibrated_restart_enstrophy_bounded_of_integral hν r hrT htrace hc hn hg budget
  apply exists_mild_window_crossing_of_bounded_enstrophy hν hu r.time_pos.le hrT (K := K)
  filter_upwards [hD, ae_restrict_mem measurableSet_Ioo] with t he ht
  exact he ▸ hK t ⟨ht.1.le, ht.2⟩

end AttackOnStokes.QFAEquivalence3
