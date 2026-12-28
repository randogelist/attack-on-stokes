import MMSMPhysical.TotalAction.Spine.Integral
import MMSMPhysical.TotalAction.Spine.Weighted

/-!
BX15 used by the sharp BX26 cutoff. Derive a uniform action estimate
from differential identities on arbitrary compact active segments.
No integral is evaluated at a singular endpoint.
-/
noncomputable section
open MeasureTheory Set
open scoped ENNReal
set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace MMSMPhysical.TotalAction

/-- Rational active endpoints exhaust the active interval even when τ is
finite. The directed set integral argument needs no measurable q premise. -/
theorem bound_by_active {ν : ℝ} {τ B : ℝ≥0∞} {q : ℝ → ℝ≥0∞}
    (h : ∀ t : ℝ, ENNReal.ofReal t < τ → cost ν τ q t ≤ B) :
    total (series ν τ q) ≤ B := by
  classical
  let I := {r : ℚ // ENNReal.ofReal (r : ℝ) < τ}
  let S : I → Set ℝ := fun r => Ico 0 (r.val : ℝ)
  have hd : Directed (· ⊆ ·) S := by
    intro i j
    rcases le_total (i.val : ℝ) (j.val : ℝ) with hij | hji
    · exact ⟨j, fun _ hx => ⟨hx.1, hx.2.trans_le hij⟩, Set.Subset.rfl⟩
    · exact ⟨i, Set.Subset.rfl, fun _ hx => ⟨hx.1, hx.2.trans_le hji⟩⟩
  have he (r : I) : density τ q r.val = (S r).indicator q := by
    funext t
    unfold density
    by_cases ht : t ∈ S r
    · have hτ := (ENNReal.ofReal_le_ofReal ht.2.le).trans_lt r.property
      rw [if_pos (show 0 ≤ t ∧ t < (r.val : ℝ) ∧ ENNReal.ofReal t < τ from
        ⟨ht.1, ht.2, hτ⟩), Set.indicator_of_mem ht]
    · rw [if_neg (show ¬ (0 ≤ t ∧ t < (r.val : ℝ) ∧ ENNReal.ofReal t < τ) from
      fun x => ht ⟨x.1, x.2.1⟩), Set.indicator_of_notMem ht]
  have hb : ((ENNReal.ofReal ν) ^ 3)⁻¹ * (∫⁻ t in ⋃ r, S r, q t) ≤ B := by
    rw [setLIntegral_iUnion_of_directed q hd, ENNReal.mul_iSup]
    apply iSup_le
    intro r
    have hr := h r.val r.property
    rw [cost, he, lintegral_indicator (show MeasurableSet (S r) from
      measurableSet_Ico)] at hr
    exact hr
  refine iSup_le fun n => le_trans ?_ hb
  unfold series cost
  refine mul_le_mul_of_nonneg_left ?_ bot_le
  refine le_trans (lintegral_mono ?_) (lintegral_indicator_le q (⋃ r, S r))
  intro t
  change density τ q (horizon n) t ≤ (⋃ r, S r).indicator q t
  unfold density
  split_ifs with ht
  · obtain ⟨u, _, hu, hτ⟩ := ENNReal.lt_iff_exists_real_btwn.mp ht.2.2
    have htu : t < u := lt_of_not_ge fun h' => hu.not_ge (ENNReal.ofReal_le_ofReal h')
    obtain ⟨r, hr, hru⟩ := exists_rat_btwn htu
    have hm : t ∈ ⋃ r, S r :=
      Set.mem_iUnion.mpr ⟨⟨r, (ENNReal.ofReal_le_ofReal hru.le).trans_lt hτ⟩, ht.1, hr⟩
    rw [Set.indicator_of_mem hm]
  · exact bot_le

namespace Weighted

/-- Segment length L begins at the proposed entry time. C is the squared
critical norm. A is accumulated action from the original time zero.
F stands for the square of the native charge. -/
structure Segment (ν K L C₀ : ℝ) (start finish : ℝ≥0∞) where
  C : ℝ → ℝ
  A : ℝ → ℝ
  D : ℝ → ℝ
  F : ℝ → ℝ
  rate : ℝ → ℝ
  initial : C 0 = C₀
  atStart : ENNReal.ofReal (A 0) = start
  atEnd : ENNReal.ofReal (A L) = finish
  nonneg : 0 ≤ A 0
  conC : ContinuousOn C (Icc 0 L)
  conA : ContinuousOn A (Icc 0 L)
  derC : ∀ t ∈ Ioo 0 L, HasDerivAt C (rate t) t
  derA : ∀ t ∈ Ioo 0 L, HasDerivAt A (F t / ν ^ 3) t
  signs : ∀ t ∈ Ioo 0 L, 0 ≤ C t ∧ 0 ≤ D t
  interpolate : ∀ t ∈ Ioo 0 L, F t ≤ C t * D t
  estimate : ∀ t ∈ Ioo 0 L,
    rate t + 2 * ν * D t ≤ 2 * K * Real.sqrt (C t) * D t

variable {ν K L C₀ : ℝ} {start finish : ℝ≥0∞}

theorem Segment.budget (s : Segment ν K L C₀ start finish)
    (hv : 0 < ν) (hk : 0 < K) (hL : 0 < L)
    (hC : C₀ ≤ (ν / (2 * K)) ^ 2) :
    finish ≤ start + ENNReal.ofReal (C₀ ^ 2 / (2 * ν ^ 4)) := by
  have hroot {x y : ℝ} (hy : 0 ≤ y) (hx : x ≤ y ^ 2) :
      Real.sqrt x ≤ y := by
    exact (Real.sqrt_le_iff.mpr ⟨hy, hx⟩)
  have hstrict : s.C 0 < (ν / K) ^ 2 := by
    rw [s.initial]
    refine hC.trans_lt ?_
    have he : ν / (2 * K) = (ν / K) / 2 := by field_simp <;> ring
    rw [he]
    nlinarith [pow_pos (div_pos hv hk) 2]
  have hsmall (u : ℝ) (hu : u ∈ Ioo 0 L) : s.C u ≤ (ν / (2 * K)) ^ 2 := by
    have hsub : Icc (0 : ℝ) u ⊆ Icc 0 L := fun _ h => ⟨h.1, h.2.trans hu.2.le⟩
    have hsub' : Ioo (0 : ℝ) u ⊆ Ioo 0 L := fun _ h => ⟨h.1, h.2.trans hu.2⟩
    refine le_trans (first_crossing (dq := s.rate) hu.1.le (s.conC.mono hsub)
      (fun t ht => s.derC t (hsub' ht)) hstrict ?_) (s.initial.le.trans hC)
    intro t ht hb
    have hh := hsub' ht
    have ha := (le_div_iff₀ hk).mp (hroot (div_pos hv hk).le hb)
    nlinarith only [s.estimate t hh, mul_le_mul_of_nonneg_right ha (s.signs t hh).2]
  let P := fun t => s.C t ^ 2 + 2 * ν ^ 4 * s.A t
  let dP := fun t => 2 * s.C t * s.rate t + 2 * ν ^ 4 * (s.F t / ν ^ 3)
  have hc : ContinuousOn P (Icc 0 L) :=
    (s.conC.pow 2).add (continuousOn_const.mul s.conA)
  have hp (t : ℝ) (ht : t ∈ Ioo 0 L) : HasDerivAt P (dP t) t := by
    have hh := ((s.derC t ht).pow 2).add ((s.derA t ht).const_mul (2 * ν ^ 4))
    simpa [P, dP, mul_assoc] using! hh
  have hn (t : ℝ) (ht : t ∈ Ioo 0 L) : dP t ≤ 0 := by
    obtain ⟨hc0, hd0⟩ := s.signs t ht
    have ha := (le_div_iff₀ (by positivity : 0 < 2 * K)).mp
      (hroot (by positivity : 0 ≤ ν / (2 * K)) (hsmall t ht))
    have hr : s.rate t ≤ -(ν * s.D t) := by
      nlinarith only [s.estimate t ht, mul_le_mul_of_nonneg_right ha hd0]
    have he : 2 * ν ^ 4 * (s.F t / ν ^ 3) = 2 * ν * s.F t := by
      field_simp <;> ring
    unfold dP
    rw [he]
    nlinarith only [mul_le_mul_of_nonneg_left hr hc0,
      mul_le_mul_of_nonneg_left (s.interpolate t ht) hv.le]
  have hb : P L ≤ P 0 :=
    first_crossing hL.le hc hp (lt_add_one (P 0)) (fun t ht _ => hn t ht)
  unfold P at hb
  rw [s.initial] at hb
  have ha : s.A L ≤ s.A 0 + C₀ ^ 2 / (2 * ν ^ 4) := by
    have hh : s.A L - s.A 0 ≤ C₀ ^ 2 / (2 * ν ^ 4) := by
      apply (le_div_iff₀ (by positivity : 0 < 2 * ν ^ 4)).mpr
      nlinarith only [hb, sq_nonneg (s.C L)]
    linarith only [hh]
  have hbound := ENNReal.ofReal_le_ofReal ha
  rw [ENNReal.ofReal_add s.nonneg (by positivity : 0 ≤ C₀ ^ 2 / (2 * ν ^ 4)),
    s.atEnd, s.atStart] at hbound
  exact hbound

/-- Scalar input at each strictly active positive time. No survival,
infinite-horizon, or probability claim occurs among the fields. -/
structure Path (ν K c E : ℝ) (τ : ℝ≥0∞) (q : ℝ → ℝ≥0∞) where
  energy : 0 ≤ E
  C : ℝ → ℝ
  nonneg : ∀ t, 0 < t → ENNReal.ofReal t < τ → 0 ≤ C t
  compact : ∀ t, 0 < t → ENNReal.ofReal t < τ → cost ν τ q t < ⊤
  weighted : ∀ t, 0 < t → ENNReal.ofReal t < τ →
    Window ν K t (C t) (majorant ν c E t)
  segment : ∀ t u, 0 < t → t < u → ENNReal.ofReal u < τ →
    Segment ν K (u - t) (C t) (cost ν τ q t) (cost ν τ q u)

variable {c E : ℝ} {τ : ℝ≥0∞} {q : ℝ → ℝ≥0∞}

theorem Path.remaining (s : Path ν K c E τ q) (hv : 0 < ν)
    (hk : 0 < K) (hc : 1 < c) {T : ℝ} (ht : 0 < T)
    (hl : ENNReal.ofReal T < τ) (he : cutoff ν K c E ≤ T) :
    total (series ν τ q) ≤ cost ν τ q T +
      ENNReal.ofReal (majorant ν c E T ^ 2 / (2 * ν ^ 4)) := by
  have hb := (cutoff_iff hv hk hc s.energy ht).mp he
  have hC := (s.weighted T ht hl).entry hv hk ht hb
  apply bound_by_active
  intro u hu
  rcases le_or_gt u T with h | h
  · exact (cost_mono ν τ q h).trans (le_add_of_nonneg_right bot_le)
  · refine ((s.segment T u ht h hu).budget hv hk (sub_pos.mpr h) (hC.trans hb)).trans ?_
    exact add_le_add le_rfl (ENNReal.ofReal_le_ofReal
      (div_le_div_of_nonneg_right (pow_le_pow_left₀ (s.nonneg T ht hl) hC 2) (by positivity)))

theorem Path.enter (s : Path ν K c E τ q) (hv : 0 < ν)
    (hk : 0 < K) (hc : 1 < c) (hl : ENNReal.ofReal (cutoff ν K c E) < τ) :
    total (series ν τ q) < ⊤ := by
  obtain ⟨T, _, hT, ht⟩ := ENNReal.lt_iff_exists_real_btwn.mp hl
  have hpos := ENNReal.ofReal_pos.mp (lt_of_le_of_lt bot_le hT)
  have hle : cutoff ν K c E ≤ T :=
    le_of_not_gt fun h => hT.not_ge (ENNReal.ofReal_le_ofReal h.le)
  exact (s.remaining hv hk hc hpos ht hle).trans_lt
    (ENNReal.add_lt_top.mpr ⟨s.compact T hpos ht, ENNReal.ofReal_lt_top⟩)

theorem Path.one_index (s : Path ν K c E τ q) (hv : 0 < ν)
    (hk : 0 < K) (hc : 1 < c) (hcal : Cal τ (series ν τ q)) :
    (series ν τ q ⌊cutoff ν K c E⌋₊ ≠ ⊤ ↔ total (series ν τ q) < ⊤) ∧
    (total (series ν τ q) = ⊤ ↔ τ ≤ ENNReal.ofReal (cutoff ν K c E)) :=
  floor_window hcal (s.enter hv hk hc)

end Weighted
end MMSMPhysical.TotalAction
end
