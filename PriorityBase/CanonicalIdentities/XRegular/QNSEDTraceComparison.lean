import XRegular.QNSEDPhysicalRestart

/-! Compare the whole-space paths issued from the same localized QFB slice. -/
namespace AttackOnStokes.QFAEquivalence3

open Filter MeasureTheory Set MethbokeAddon.QuasiFeffermanA
open scoped Interval Topology

namespace LocalizedMildWindow

variable {ν R : ℝ} {hν : 0 < ν} {v : SingularClosure.Field}
    (w : LocalizedMildWindow ν hν v R)

/-- Every physical Leray–Hopf path from the localized datum approaches the
bridged mild path in whole-space L² at the common initial time. -/
theorem weak_mild_error_tendsto {u : Velocity} {G : WeakGradient}
    (hu : LerayHopf ν (w.datum.value.toLp 2 volume) u G) :
    Tendsto (fun t : ℝ => ‖u t - (restartWindowState w.path t).val 0‖)
      (𝓝[>] 0) (𝓝 0) := by
  have hc : ContinuousOn (fun t => (restartWindowState w.path t).val 0)
      (Icc 0 w.duration) := by
    rw [continuousOn_iff_continuous_domRestrict]
    change Continuous (fun t : Icc (0 : ℝ) w.duration => (restartWindowState w.path t.val).val 0)
    simp only [restartWindowState, dif_pos (Subtype.prop _)]
    exact physicalH1Velocity.continuous.comp
      (physicalH1SigmaToH1LI.continuous.comp w.path.val.1.continuous)
  have h0 : (0 : ℝ) ∈ Icc 0 w.duration := ⟨le_rfl, w.duration_pos.le⟩
  have hlim : Tendsto (fun t => (restartWindowState w.path t).val 0) (𝓝[>] 0)
      (𝓝 ((restartWindowState w.path 0).val 0)) := by
    rw [← nhdsWithin_Ioc_eq_nhdsGT w.duration_pos]
    exact (hc 0 h0).tendsto.mono_left (nhdsWithin_mono _ Ioc_subset_Icc_self)
  have hinit : (restartWindowState w.path 0).val 0 = w.datum.value.toLp 2 volume := by
    simp only [restartWindowState, dif_pos h0, w.initial, schwartzToPhysicalH1Sigma_velocity]
  rw [hinit] at hlim
  simpa only [sub_self, norm_zero] using ((hu.strong_initial_trace hν.le).sub hlim).norm

/-- Relative energy on the localized mild window, evaluated against the
supplied physical path and its own weak gradient. -/
def RelativeBalance (u : Velocity) (G : WeakGradient) : Prop :=
  let e := fun t => u t - (restartWindowState w.path t).val 0
  let D := fun t (j : Fin 3) => G t j - (restartWindowState w.path t).val j.succ
  ∀ t ∈ Ioc 0 w.duration, QFA.Representation.velocityEnergy (e t) +
    2 * ν * (∫ s in (0 : ℝ)..t, QFA.Representation.gradientEnergy (D s)) ≤
    -2 * ∫ s in (0 : ℝ)..t, restartTransportPairing w.path e s

/-- At every native safe restart inside the comparison window, the exact H¹
datum of the supplied weak path equals the entire corresponding mild state. -/
theorem restart_datum_eq_of_relative_balance {S : ℝ} {u : Velocity} {G : WeakGradient}
    (hu : LerayHopf ν (w.datum.value.toLp 2 volume) u G)
    (r : SafeH1Restart S ν (w.datum.value.toLp 2 volume) u G) (hr : r.time ≤ w.duration)
    (hbalance : w.RelativeBalance u G) :
    r.datum = w.path.val.1 ⟨r.time, r.time_pos.le, hr⟩ := by
  apply physicalH1Sigma_velocity_injective
  exact r.datum_velocity.trans ((w.compare_weak_path hu hbalance).1 ⟨r.time, r.time_pos.le, hr⟩)

/-- For nonzero localized data, the native averaging selector can be placed
inside any prescribed positive horizon and the mild window simultaneously.
Its parameter is chosen for that horizon. Relative balance then identifies
the entire selected H¹ state at this strictly positive time. -/
theorem exists_overlapping_safe_restart {u : Velocity} {G : WeakGradient}
    (hu : LerayHopf ν (w.datum.value.toLp 2 volume) u G)
    (ha : w.datum.value.toLp 2 volume ≠ 0) {H : ℝ} (hH : 0 < H) :
    ∃ S > (0 : ℝ), ∃ r : SafeH1Restart S ν (w.datum.value.toLp 2 volume) u G,
      ∃ ht : r.time < min H w.duration, w.RelativeBalance u G →
        r.datum = w.path.val.1 ⟨r.time, r.time_pos.le, ht.le.trans (min_le_right _ _)⟩ := by
  let a := w.datum.value.toLp 2 volume
  have hc : Continuous (fun S : ℝ => safeCutoff S ‖a‖ ν) :=
    ((continuous_id.pow 6).mul continuous_const).div_const _
  have hlim : Tendsto (fun S : ℝ => safeCutoff S ‖a‖ ν) (𝓝[>] 0) (𝓝 0) := by
    simpa only [safeCutoff, zero_pow (by decide : 6 ≠ 0), zero_mul, zero_div] using
      ((hc.tendsto 0).mono_left nhdsWithin_le_nhds)
  have hsmall := hlim.eventually_lt_const (lt_min hH w.duration_pos)
  have hpos : ∀ᶠ S : ℝ in 𝓝[>] 0, 0 < S := self_mem_nhdsWithin
  obtain ⟨S, hS, hcut⟩ := (hpos.and hsmall).exists
  obtain ⟨r⟩ := hu.exists_safe_h1_restart hS hν ha
  have ht := r.time_lt_cutoff.trans hcut
  exact ⟨S, hS, r, ht, w.restart_datum_eq_of_relative_balance hu r
    (ht.le.trans (min_le_right _ _))⟩

end LocalizedMildWindow
end AttackOnStokes.QFAEquivalence3
