import XRegular.QFAFutureUniqueness

/-! Continuation of exact local weak–strong comparisons along a regular physical path. -/
namespace MethbokeAddon.QuasiFeffermanA

open Filter MeasureTheory Set QFA.Representation
open scoped Topology

/-- Weak continuity makes agreement on an entire initial interval a closed
condition on its right endpoint. -/
private theorem closed_prefix_agreement {ν : ℝ} {a : SpatialL2} {u v : Velocity}
    {G H : WeakGradient} (hu : LerayHopf ν a u G) (hv : LerayHopf ν a v H) :
    IsClosed {t : ℝ | ∀ q ∈ Icc 0 (max 0 t), u q = v q} := by
  let c (q : Ici (0 : ℝ)) (t : ℝ) := min q.val (max 0 t)
  have hc (q) : Continuous (c q) := continuous_const.min (continuous_const.max continuous_id)
  have hm (q : Ici (0 : ℝ)) (t : ℝ) : c q t ∈ Ici (0 : ℝ) := by
    exact le_min (show 0 ≤ q.val from q.property) (le_max_left (0:ℝ) t)
  have hrepr : {t : ℝ | ∀ q ∈ Icc 0 (max 0 t), u q = v q} =
      ⋂ (q : Ici (0 : ℝ)) (b : SpatialL2),
        {t | inner ℝ (u (c q t)) b = inner ℝ (v (c q t)) b} := by
    ext t
    simp only [mem_ofPred_eq, mem_iInter]
    constructor
    · intro h q b
      rw [h _ ⟨hm q t, min_le_right _ _⟩]
    · intro h q hq
      apply ext_inner_right ℝ
      intro b
      simpa only [c, min_eq_left hq.2] using h ⟨q,hq.1⟩ b
  rw [hrepr]
  exact isClosed_iInter fun q => isClosed_iInter fun b => isClosed_eq
    ((hu.weak_continuity b).comp_continuous (hc q) (hm q))
    ((hv.weak_continuity b).comp_continuous (hc q) (hm q))

/-- If the continuous original trajectory has local forward uniqueness from
each of its traces, every Leray–Hopf competitor from its initial datum agrees
for all future times. The competitor requires only its own weak energy laws. -/
theorem LerayHopf.eq_of_local_forward_uniqueness {ν : ℝ} {a : SpatialL2}
    {u v : Velocity} {G H : WeakGradient} (hu : LerayHopf ν a u G) (hv : LerayHopf ν a v H)
    (hc : ContinuousOn u (Ici (0 : ℝ)))
    (localUnique : ∀ s : ℝ, 0 ≤ s → ∀ w K, LerayHopf ν (u s) w K →
      ∃ ε : ℝ, 0 < ε ∧ ∀ t ∈ Icc 0 ε, u (s + t) = w t) :
    ∀ t : ℝ, 0 ≤ t → u t = v t := by
  intro T hT
  let S := {t : ℝ | ∀ q ∈ Icc 0 (max 0 t), u q = v q}
  have start : (0 : ℝ) ∈ S := by
    intro q hq
    have e : q = 0 := le_antisymm (by simpa using hq.2) hq.1
    rw [e, hu.initial, hv.initial]
  have finish : T ∈ S := by
    apply IsClosed.mem_of_ge_of_forall_exists_gt ((closed_prefix_agreement hu hv).inter isClosed_Icc)
      start hT
    intro s hs
    have spre : ∀ q ∈ Icc 0 s, u q = v q := by
      simpa only [S, mem_ofPred_eq, max_eq_right hs.2.1] using hs.1
    have hvs := spre s ⟨hs.2.1, le_rfl⟩
    have estart : EnergyStart ν v H s := by
      rcases eq_or_lt_of_le hs.2.1 with h0 | hp
      · subst s
        intro t ht
        rw [hv.initial]
        exact hv.energy_initial t ht
      · apply hv.energyStart_of_strong_left_trace hp
        rw [← hvs]
        have filt : 𝓝[<] s ≤ 𝓝[Ici 0] s := by
          rw [← nhdsWithin_Ico_eq_nhdsLT hp]
          exact nhdsWithin_mono _ fun _ h => h.1
        apply ((hc s hp.le).tendsto.mono_left filt).congr'
        rw [← nhdsWithin_Ico_eq_nhdsLT hp]
        filter_upwards [self_mem_nhdsWithin] with q hq
        exact spre q ⟨hq.1,hq.2.le⟩
    have shifted := hv.timeTranslate hs.2.1 estart
    rw [← hvs] at shifted
    obtain ⟨ε, hε, agree⟩ := localUnique s hs.2.1 _ _ shifted
    let b := min (s+ε) T
    have hsb : s < b := lt_min (lt_add_of_pos_right _ hε) hs.2.2
    refine ⟨b, ?_, hsb, min_le_right _ _⟩
    intro q hq
    rw [max_eq_right (hs.2.1.trans hsb.le)] at hq
    rcases le_or_gt q s with hqs | hqs
    · exact spre q ⟨hq.1,hqs⟩
    · have hqε := hq.2.trans (min_le_left (s+ε) T)
      simpa [QFA.Endpoints.Restart.timeTranslate, add_comm s (q-s)] using
        agree (q-s) ⟨sub_nonneg.mpr hqs.le, by linarith only [hqε]⟩
  exact finish T ⟨hT, le_max_right _ _⟩

/-- Post-cutoff global uniqueness follows from local comparison at each
trace of the strongly continuous tail. The local lifespan may shrink with
the time and with the competing weak solution. -/
theorem LerayHopf.uniqueFuture_of_local_forward_uniqueness {ν δ : ℝ} {a : SpatialL2}
    {u : Velocity} {G : WeakGradient} (hu : LerayHopf ν a u G) (hν : 0 ≤ ν) (hδ : 0 ≤ δ)
    (hc : ContinuousOn u (Ici δ))
    (localUnique : ∀ s : ℝ, δ ≤ s → ∀ w K, LerayHopf ν (u s) w K →
      ∃ ε : ℝ, 0 < ε ∧ ∀ t ∈ Icc 0 ε, u (s + t) = w t) :
    PhysicalRoot.UniqueFuture ν u G δ := by
  have trace := (hc δ (show δ ≤ δ from le_rfl)).mono (show Ioi δ ⊆ Ici δ from fun _ (h : δ < _) => h.le)
  have shifted := (hu.shift_iff_strong_right_trace hν hδ).mpr trace
  refine ⟨shifted, ?_⟩
  intro v H hv
  apply shifted.eq_of_local_forward_uniqueness hv
  · exact hc.comp (continuous_const.add continuous_id).continuousOn
      fun t ht => (show δ ≤ δ + t from le_add_of_nonneg_right ht)
  · intro s hs w K hw
    obtain ⟨ε, hε, hh⟩ := localUnique (δ+s) (le_add_of_nonneg_right hs) w K hw
    exact ⟨ε,hε,fun t ht => by simpa only [add_assoc] using hh t ht⟩

end MethbokeAddon.QuasiFeffermanA
