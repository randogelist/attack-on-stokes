import Spine.SunNormalized
import Spine.SunCompact
import Spine.SunMomentLimit
import Spine.SunTraceSelect

/-! Compactness and maximization of the variance for the native polynomial
min-max. The sets in the minimizing sequence need not converge. -/

namespace SteklovOdd

open Set Filter Topology MeasureTheory OMA.S_disk_minimization_conjecture_odd_stecklov_neumann

structure SunTraceLimit (L : ℝ) (f : ℝ → ℝ) : Prop where
  measurable : Measurable f
  square : MemLp f 2 (volume.restrict (Ico (0 : ℝ) (2*Real.pi)))
  approx : ∃ p : ℕ → TrigPoly, Tendsto (fun n => dirichletEnergy (p n)) atTop (𝓝 L) ∧
    Tendsto (fun n => ∫ x in Ico (0 : ℝ) (2*Real.pi),
      ((trigEval (p n) x - (p n).1 0) - f x)^2) atTop (𝓝 0)

private theorem sun_limit_variance {p : ℕ → TrigPoly} {f : ℝ → ℝ} {m : ℝ}
    (hm : 0 < m) (hf : MemLp f 2 (volume.restrict (Ico (0 : ℝ) (2*Real.pi))))
    (ht : Tendsto (fun n => ∫ x in Ico (0 : ℝ) (2*Real.pi),
      ((trigEval (p n) x - (p n).1 0) - f x)^2) atTop (𝓝 0))
    (S : ℕ → Set ℝ) (hs : ∀ i, S i ⊆ Ico (0 : ℝ) (2*Real.pi))
    (hv : ∀ i, volume (S i) = ENNReal.ofReal m) :
    Tendsto (fun i => sunVariance (S i) (p i) - sunTraceVariance m (S i) f) atTop (𝓝 0) := by
  let F (i : ℕ) (x : ℝ) := trigEval (p i) x - (p i).1 0
  have hF (i : ℕ) : MemLp (F i) 2 (volume.restrict (Ico (0 : ℝ) (2*Real.pi))) := by
    have hc : Continuous (F i) := (analyticOnNhd_trigEval (p i)).continuous.sub continuous_const
    exact (memLp_two_iff_integrable_sq hc.aestronglyMeasurable).mpr
      ((hc.pow 2).integrableOn_Icc.mono_set Ico_subset_Icc_self)
  refine (sun_moment_limit m hf hF ht S hs).congr' (Eventually.of_forall fun i => ?_)
  exact congrArg (· - sunTraceVariance m (S i) f)
    (sun_trace_variance_shift (hs i) hm (hv i) (p i) ((p i).1 0))

theorem SunTraceLimit.bound {L m : ℝ} {f : ℝ → ℝ} (h : SunTraceLimit L f)
    (hm : 0 < m) {E : Set ℝ} (hs : E ⊆ Ico (0 : ℝ) (2*Real.pi))
    (he : MeasurableSet E) (hv : volume E = ENNReal.ofReal m) :
    steklovEig 1 E * sunTraceVariance m E f ≤ L := by
  obtain ⟨p, hp, ht⟩ := h.approx
  have hv' : 0 < volume E := by rw [hv]; exact ENNReal.ofReal_pos.mpr hm
  have hb := (first_lower_iff_variance hs he hv').mp le_rfl
  have hz := sun_limit_variance (p := p) hm h.square ht (fun _ => E) (fun _ => hs) (fun _ => hv)
  have hc : Tendsto (fun n => sunVariance E (p n)) atTop (𝓝 (sunTraceVariance m E f)) := by
    simpa only [sub_add_cancel, zero_add] using hz.add_const (sunTraceVariance m E f)
  exact le_of_tendsto_of_tendsto (hc.const_mul _) hp (Eventually.of_forall fun i => hb (p i))

theorem sun_limit_of_family {L m : ℝ} {P : Set ℝ → Prop}
    (hm : 0 < m) (hmass : ∀ Γ, P Γ → Γ ⊆ Ico (0 : ℝ) (2*Real.pi) ∧
      MeasurableSet Γ ∧ volume Γ = ENNReal.ofReal m)
    (hl : ∀ Γ, P Γ → L ≤ steklovEig 1 Γ)
    (hu : ∀ ε : ℝ, 0 < ε → ∃ Γ, P Γ ∧ steklovEig 1 Γ < L + ε) :
    ∃ f : ℝ → ℝ, SunTraceLimit L f ∧ ∃ S : ℕ → Set ℝ, (∀ n, P (S n)) ∧
      Tendsto (fun n => sunTraceVariance m (S n) f) atTop (𝓝 1) := by
  let ε (n : ℕ) := 1 / ((n : ℝ)+1)
  have hε (n : ℕ) : 0 < ε n := by unfold ε; positivity
  choose Γ hΓ hL using fun n => hu (ε n) (hε n)
  have hS (n : ℕ) := hmass (Γ n) (hΓ n)
  have hV (n : ℕ) : 0 < volume (Γ n) := by
    rw [(hS n).2.2]
    exact ENNReal.ofReal_pos.mpr hm
  choose p hnorm hupper using fun n =>
    sun_normalized_trial (hS n).1 (hS n).2.1 (hV n) (hL n)
  have hlower (n : ℕ) : L ≤ dirichletEnergy (p n) := by
    have h := (first_lower_iff_variance (hS n).1 (hS n).2.1 (hV n)).mp
      (hl (Γ n) (hΓ n)) (p n)
    rwa [hnorm n, mul_one] at h
  have hb (n : ℕ) : dirichletEnergy (p n) ≤ L + 1 :=
    (hupper n).le.trans (add_le_add le_rfl
      (div_le_self zero_le_one (le_add_of_nonneg_left (Nat.cast_nonneg _))))
  have he : Tendsto (fun n => dirichletEnergy (p n)) atTop (𝓝 L) := by
    have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_add L
    rw [add_zero] at h
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h hlower
      (fun i => (hupper i).le)
  obtain ⟨φ, hφ, f, hf, hi, ht⟩ := sun_compact hb
  refine ⟨f, ⟨hf, hi, p ∘ φ, he.comp hφ.tendsto_atTop, ht⟩,
    Γ ∘ φ, fun i => hΓ (φ i), ?_⟩
  have hz := sun_limit_variance (p := p ∘ φ) hm hi ht (Γ ∘ φ)
    (fun i => (hS (φ i)).1) (fun i => (hS (φ i)).2.2)
  simpa only [Function.comp_apply, hnorm, sub_sub_cancel, sub_zero] using hz.const_sub (1 : ℝ)

theorem sun_fixed_trace {m : ℝ} (hm : 0 < m) {E : Set ℝ}
    (hs : E ⊆ Ico (0 : ℝ) (2*Real.pi)) (he : MeasurableSet E)
    (hv : volume E = ENNReal.ofReal m) :
    ∃ f : ℝ → ℝ, SunTraceLimit (steklovEig 1 E) f ∧ sunTraceVariance m E f = 1 := by
  obtain ⟨f, hf, S, hS, ht⟩ := sun_limit_of_family (P := fun Γ => Γ = E)
    (L := steklovEig 1 E) hm (by rintro _ rfl; exact ⟨hs, he, hv⟩)
    (by rintro _ rfl; exact le_rfl) (fun _ h => ⟨E, rfl, lt_add_of_pos_right _ h⟩)
  have heq : S = fun _ => E := funext hS
  rw [heq] at ht
  exact ⟨f, hf, tendsto_nhds_unique tendsto_const_nhds ht⟩

theorem sun_trace_attainment {α : ℝ} (ha : α ∈ Ioo (0 : ℝ) 1) {L : ℝ}
    {P : Set ℝ → Prop}
    (hP : ∀ Γ, P Γ ↔ Γ ⊆ Ico (0 : ℝ) (2*Real.pi) ∧ MeasurableSet Γ ∧
      volume Γ = ENNReal.ofReal (2*Real.pi*α))
    (hl : ∀ Γ, P Γ → L ≤ steklovEig 1 Γ)
    (hu : ∀ ε : ℝ, 0 < ε → ∃ Γ, P Γ ∧ steklovEig 1 Γ < L + ε) :
    ∃ E, P E ∧ steklovEig 1 E ≤ L := by
  have hm := mul_pos Real.two_pi_pos ha.1
  obtain ⟨f, hf, S, hS, ht⟩ := sun_limit_of_family (P := P) hm
    (fun Γ => (hP Γ).mp) hl hu
  obtain ⟨E, hE, hmax⟩ := sun_trace_select ha hf.measurable
    (hf.square.integrable one_le_two) hf.square.integrable_sq
  have hv : 1 ≤ sunTraceVariance (2*Real.pi*α) E f :=
    le_of_tendsto ht (Eventually.of_forall fun i => hmax (S i) ((hP _).mp (hS i)))
  have hb := hf.bound hm hE.1 hE.2.1 hE.2.2
  have hn : 0 ≤ steklovEig 1 E :=
    (show (0:ℝ) ≤ 1/2 by norm_num).trans (sun_half_le_first hE.1 hE.2.1 hm hE.2.2)
  exact ⟨E, (hP E).mpr hE, (le_mul_of_one_le_right hn hv).trans hb⟩

#print axioms sun_limit_of_family
#print axioms sun_fixed_trace
#print axioms sun_trace_attainment

end SteklovOdd
