import Spine.SunAbelPair
import Spine.SunOddL1

/-! Positive kernels allow one-sided passage to the boundary. -/

namespace SteklovOdd

open Set Filter Topology MeasureTheory

private theorem sun_fatou_bound {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {F : ℕ → X → ℝ} {f : X → ℝ} {B : ℝ}
    (hi : ∀ i, Integrable (F i) μ) (hp : ∀ i, 0 ≤ᵐ[μ] F i)
    (hu : ∀ i, (∫ x, F i x ∂μ) ≤ B)
    (ht : ∀ᵐ x ∂μ, Tendsto (fun i => F i x) atTop (𝓝 (f x))) :
    Integrable f μ ∧ (∫ x, f x ∂μ) ≤ B := by
  have hn : 0 ≤ᵐ[μ] f := by
    filter_upwards [ht, ae_all_iff.mpr hp] with x hx h
    exact ge_of_tendsto hx (Eventually.of_forall h)
  have he : (∫⁻ x, ENNReal.ofReal (f x) ∂μ) ≤ ENNReal.ofReal B := by
    let G (i : ℕ) (x : X) := ENNReal.ofReal (F i x)
    have hm (i : ℕ) : AEMeasurable (G i) μ := (hi i).aemeasurable.ennreal_ofReal
    have hh : (fun x => ENNReal.ofReal (f x)) =ᵐ[μ]
        fun x => liminf (fun i => G i x) atTop := by
      filter_upwards [ht] with x hx
      exact (ENNReal.continuous_ofReal.continuousAt.tendsto.comp hx).liminf_eq.symm
    refine (lintegral_congr_ae hh).le.trans ((lintegral_liminf_le' hm).trans ?_)
    refine liminf_le_of_frequently_le' (Frequently.of_forall ?_)
    intro i
    exact (ofReal_integral_eq_lintegral_ofReal (hi i) (hp i)).ge.trans
      (ENNReal.ofReal_le_ofReal (hu i))
  have hif : Integrable f μ :=
    ⟨aestronglyMeasurable_of_tendsto_ae _ (fun i => (hi i).aestronglyMeasurable) ht,
     (hasFiniteIntegral_iff_ofReal hn).mpr (he.trans_lt ENNReal.ofReal_lt_top)⟩
  have hB := (integral_nonneg_of_ae (hp 0)).trans (hu 0)
  exact ⟨hif, (ENNReal.ofReal_le_ofReal_iff hB).mp
    ((ofReal_integral_eq_lintegral_ofReal hif hn).le.trans he)⟩

private theorem sun_abel_radii :
    ∃ r : ℕ → ℝ, (∀ n, r n ∈ Ioo (0 : ℝ) 1) ∧ Tendsto r atTop (𝓝[<] (1 : ℝ)) := by
  let r (n : ℕ) := 1 - (1 / ((n : ℝ) + 1)) / 2
  have hr (n : ℕ) : r n ∈ Ioo (0 : ℝ) 1 := by
    have h : 0 < 1 / ((n : ℝ) + 1) := by positivity
    have hu : 1 / ((n : ℝ) + 1) ≤ 1 :=
      div_le_self zero_le_one (le_add_of_nonneg_left (Nat.cast_nonneg _))
    unfold r
    constructor <;> linarith
  refine ⟨r, hr, tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun i => (hr i).2⟩⟩
  have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).div_const (2 : ℝ)
  simpa only [zero_div, sub_zero, r] using h.const_sub (1 : ℝ)

theorem sun_sine_exhaustion {d a : ℝ} {w : ℝ → ℝ}
    (hd : 0 ≤ d) (ha : d ≤ a) (hπ : a ≤ Real.pi)
    (hw : ∀ x, 0 ≤ w x) (hi : SunOddIntegrable d a w) :
    SunSineExhaustion d a w := by
  have hw' := sun_odd_L1 hd ha hw hi
  refine ⟨hw', ?_⟩
  intro B hB
  by_contra! h
  obtain ⟨r, hr, ht⟩ := sun_abel_radii
  let μ := sunGapMeasure d a
  have : SFinite μ := by unfold μ sunGapMeasure; infer_instance
  let F (i : ℕ) (p : ℝ × ℝ) := w p.1 * (sunAbelD (r i) p.1 p.2 * w p.2)
  let f (p : ℝ × ℝ) := w p.1 * (sunD p.1 p.2 * w p.2)
  have hmem : ∀ᵐ x ∂μ, x ∈ Ioo (0 : ℝ) Real.pi := by
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioo (a := d) (b := a))]
      with x hx using ⟨hd.trans_lt hx.1, hx.2.trans_le hπ⟩
  have hx : ∀ᵐ p ∂μ.prod μ, p.1 ∈ Ioo (0 : ℝ) Real.pi :=
    Measure.quasiMeasurePreserving_fst.ae hmem
  have hy : ∀ᵐ p ∂μ.prod μ, p.2 ∈ Ioo (0 : ℝ) Real.pi :=
    Measure.quasiMeasurePreserving_snd.ae hmem
  have hne : ∀ᵐ p ∂μ.prod μ, p.1 ≠ p.2 := by
    refine (Measure.ae_prod_iff_ae_ae (p := fun p : ℝ × ℝ => p.1 ≠ p.2)
      (measurableSet_eq_fun measurable_fst measurable_snd).compl).mpr ?_
    exact Eventually.of_forall fun x =>
      ae_restrict_of_ae ((Measure.ae_ne volume x).mono fun _ hy' => Ne.symm hy')
  have hp (i : ℕ) : 0 ≤ᵐ[μ.prod μ] F i := by
    filter_upwards [hx, hy] with p h₁ h₂
    exact mul_nonneg (hw _) (mul_nonneg (sunAbelD_nonneg (hr i) h₁ h₂) (hw _))
  have hl : ∀ᵐ p ∂μ.prod μ, Tendsto (fun i => F i p) atTop (𝓝 (f p)) := by
    filter_upwards [hx, hy, hne] with p h₁ h₂ h₃
    exact (((sunAbelD_tendsto h₁ h₂ h₃).comp ht).mul_const (w p.2)).const_mul (w p.1)
  have hh (i : ℕ) := sunAbel_pair_bound hd ha (hr i) hw' h
  have hu (i : ℕ) : (∫ p, F i p ∂μ.prod μ) ≤ B/2 := by
    rw [le_div_iff₀ zero_lt_two, mul_comm]
    exact (hh i).2
  obtain ⟨hf, hb⟩ := sun_fatou_bound (fun i => (hh i).1) hp hu hl
  rw [integral_prod f hf] at hb
  simp only [f, integral_const_mul] at hb
  unfold sunLogEnergy at hB
  rw [sunOddTest_quadratic hd ha hπ hi] at hB
  exact (not_lt_of_ge ((le_div_iff₀ zero_lt_two).mp hb)) (by rw [mul_comm]; exact hB)

#print axioms sun_sine_exhaustion

end SteklovOdd
