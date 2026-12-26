import Spine.SymVolume
import Spine.TrialExistence

/-! A scalar equality criterion for rotation of a boundary set.
The missing spectral input is attainment of this moment at equality.
The deduction from moment saturation to both null differences is geometric. -/

namespace SteklovOdd

open Filter MeasureTheory OMA.S_disk_minimization_conjecture_odd_stecklov_neumann

noncomputable def phaseScore (α : ℝ) (m : ℕ) (ϕ x : ℝ) : ℝ :=
  Real.cos ((m : ℝ) * (x - ϕ)) - Real.cos (Real.pi * α)

/-- At the prescribed mass, the cutoff subtracts the same constant from
the competitor and the optimizer. This condition only tests one frequency. -/
def FourierSaturation (Γ : Set ℝ) (α : ℝ) (m : ℕ) : Prop :=
  ∃ ϕ : ℝ, (∫ x in Set.Ico (0 : ℝ) (2 * Real.pi), max (phaseScore α m ϕ x) 0) ≤
    ∫ x in Γ, phaseScore α m ϕ x

private theorem arcWindow_iff_cosine {α : ℝ} (ha : α ∈ Set.Ioo (0 : ℝ) 1) (u : ℝ) :
    u ∈ arcWindow α ↔ Real.cos (Real.pi * α) ≤ Real.cos u := by
  have hp : Real.pi * α < Real.pi := by
    simpa only [mul_one] using mul_lt_mul_of_pos_left ha.2 Real.pi_pos
  constructor
  · rintro ⟨j, hj⟩
    have hc := Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) hp.le hj
    rw [Real.cos_abs, mul_comm (2 * Real.pi) (j : ℝ), Real.cos_sub_int_mul_two_pi] at hc
    exact hc
  · intro hc
    let j := toIocDiv Real.two_pi_pos (-Real.pi) u
    have hy : u - (j : ℝ) * (2 * Real.pi) ∈ Set.Ioc (-Real.pi) Real.pi := by
      simpa only [toIocMod, j, zsmul_eq_mul, show -Real.pi + 2 * Real.pi = Real.pi by ring]
        using toIocMod_mem_Ioc Real.two_pi_pos (-Real.pi) u
    refine ⟨j, ?_⟩
    rw [mul_comm (2 * Real.pi) (j : ℝ)]
    by_contra! h
    have ht := Real.cos_lt_cos_of_nonneg_of_le_pi (mul_pos Real.pi_pos ha.1).le
      (abs_le.mpr ⟨hy.1.le, hy.2⟩) h
    rw [Real.cos_abs, Real.cos_sub_int_mul_two_pi] at ht
    exact (not_lt_of_ge hc) ht

theorem mem_rotSet_iff_phaseScore {α ϕ x : ℝ} {m : ℕ}
    (ha : α ∈ Set.Ioo (0 : ℝ) 1) (hm : 0 < m)
    (hx : x ∈ Set.Ico (0 : ℝ) (2 * Real.pi)) :
    x ∈ rotSet ϕ (symArcs α m) ↔ 0 ≤ phaseScore α m ϕ x := by
  have shift (n : ℤ) (hn : x - ϕ + 2 * Real.pi * (n : ℝ) ∈ Set.Ico (0 : ℝ) (2 * Real.pi)) :
      x - ϕ + 2 * Real.pi * (n : ℝ) ∈ symArcs α m ↔ 0 ≤ phaseScore α m ϕ x := by
    rw [mem_symArcs_iff_window α hm hn, arcWindow_iff_cosine ha,
      show (m : ℝ) * (x - ϕ + 2 * Real.pi * (n : ℝ)) =
        (m : ℝ) * (x - ϕ) + (((m : ℤ) * n : ℤ) : ℝ) * (2 * Real.pi) by
          rw [Int.cast_mul, Int.cast_natCast]; ring,
      Real.cos_add_int_mul_two_pi, phaseScore, sub_nonneg]
  constructor
  · rintro ⟨_, n, hn⟩
    exact (shift n hn.1).mp hn
  · intro hs
    let j := toIcoDiv Real.two_pi_pos 0 (x - ϕ)
    have h : x - ϕ + 2 * Real.pi * ((-j : ℤ) : ℝ) ∈ Set.Ico (0 : ℝ) (2 * Real.pi) := by
      rw [Int.cast_neg, mul_neg, ← sub_eq_add_neg, mul_comm (2 * Real.pi) (j : ℝ)]
      simpa only [toIcoMod, j, zsmul_eq_mul, zero_add] using
        toIcoMod_mem_Ico Real.two_pi_pos 0 (x - ϕ)
    exact ⟨hx, -j, (shift (-j) h).mpr hs⟩

private theorem phaseScore_ae_ne {α : ℝ} (ha : α ∈ Set.Ioo (0 : ℝ) 1) (m : ℕ) (ϕ : ℝ) :
    ∀ᵐ x ∂volume, x ∈ Set.Ico (0 : ℝ) (2 * Real.pi) → phaseScore α m ϕ x ≠ 0 := by
  let f := phaseScore α m ϕ
  have hf : AnalyticOnNhd ℝ f Set.univ := by
    intro x _
    have hl : AnalyticAt ℝ (fun y : ℝ => (m : ℝ) * (y - ϕ)) x :=
      (analyticAt_const (v := (m : ℝ))).mul (analyticAt_id.sub (analyticAt_const (v := ϕ)))
    exact (Real.analyticAt_cos.comp hl).sub (analyticAt_const (v := Real.cos (Real.pi * α)))
  have hp : Real.pi * α < Real.pi := by
    simpa only [mul_one] using mul_lt_mul_of_pos_left ha.2 Real.pi_pos
  have hg : 0 < f ϕ := by
    have h := Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl hp.le (mul_pos Real.pi_pos ha.1)
    simpa only [f, phaseScore, sub_self, mul_zero, sub_pos] using h
  have hz : (Set.Icc (0 : ℝ) (2 * Real.pi) \ Function.support f).Finite := by
    rcases hf.eqOn_zero_or_eventually_ne_zero_of_preconnected isPreconnected_univ with he | hn
    · exact (hg.ne' (he (Set.mem_univ ϕ))).elim
    · apply isCompact_Icc.finite_sdiff_of_mem_codiscreteWithin
      exact hn.filter_mono (Filter.codiscreteWithin_mono (Set.subset_univ _))
  apply ae_iff.mpr
  refine measure_mono_null ?_ (hz.measure_zero volume)
  intro x hx
  by_cases h : x ∈ Set.Ico (0 : ℝ) (2 * Real.pi)
  · exact ⟨Set.Ico_subset_Icc_self h, fun hne => hx (fun _ => hne)⟩
  · exact (hx (fun hi => (h hi).elim)).elim

theorem rotation_of_fourierSaturation {Γ : Set ℝ} {α : ℝ} {m : ℕ}
    (hΓ : Γ ⊆ Set.Ico (0 : ℝ) (2 * Real.pi)) (hMeas : MeasurableSet Γ)
    (ha : α ∈ Set.Ioo (0 : ℝ) 1) (hm : 0 < m) (hs : FourierSaturation Γ α m) :
    ∃ ϕ : ℝ, volume (Γ \ rotSet ϕ (symArcs α m)) = 0 ∧
      volume (rotSet ϕ (symArcs α m) \ Γ) = 0 := by
  obtain ⟨ϕ, hϕ⟩ := hs
  let D := Set.Ico (0 : ℝ) (2 * Real.pi)
  let f := phaseScore α m ϕ
  let g (x : ℝ) := max (f x) 0
  let d (x : ℝ) := g x - Γ.indicator f x
  have hc : Continuous f :=
    (Real.continuous_cos.comp (continuous_const.mul (continuous_id.sub continuous_const))).sub
      continuous_const
  have hi : IntegrableOn g D volume :=
    (hc.max continuous_const).integrableOn_Icc.mono_set Set.Ico_subset_Icc_self
  have hj : IntegrableOn (Γ.indicator f) D volume :=
    (show IntegrableOn f D volume from
      hc.integrableOn_Icc.mono_set Set.Ico_subset_Icc_self).indicator hMeas
  have hd : 0 ≤ d := by
    intro x
    change 0 ≤ g x - Γ.indicator f x
    apply sub_nonneg.mpr
    by_cases h : x ∈ Γ
    · rw [Set.indicator_of_mem h]; exact le_max_left _ _
    · rw [Set.indicator_of_notMem h]; exact le_max_right _ _
  have hz : (∫ x in D, d x) = 0 := by
    refine le_antisymm ?_ (integral_nonneg hd)
    unfold d
    rw [integral_sub hi hj, setIntegral_indicator hMeas, Set.inter_eq_self_of_subset_right hΓ]
    exact sub_nonpos.mpr hϕ
  have he : ∀ᵐ x ∂volume, x ∈ D → d x = 0 :=
    (ae_restrict_iff' measurableSet_Ico).mp
      ((integral_eq_zero_iff_of_nonneg hd (hi.sub hj)).mp hz)
  have heq : ∀ᵐ x ∂volume, x ∈ Γ ↔ x ∈ rotSet ϕ (symArcs α m) := by
    filter_upwards [he, phaseScore_ae_ne ha m ϕ] with x hx hne
    by_cases hxD : x ∈ D
    · rw [mem_rotSet_iff_phaseScore ha hm hxD]
      have h : g x = Γ.indicator f x := sub_eq_zero.mp (hx hxD)
      by_cases hmem : x ∈ Γ
      · rw [Set.indicator_of_mem hmem] at h
        exact iff_of_true hmem (show 0 ≤ f x from (le_max_right _ _).trans h.le)
      · rw [Set.indicator_of_notMem hmem] at h
        exact iff_of_false hmem (fun hp =>
          hne hxD (le_antisymm ((le_max_left _ _).trans h.le) hp))
    · exact iff_of_false (fun h => hxD (hΓ h)) (fun h => hxD h.1)
  refine ⟨ϕ, ?_, ?_⟩
  · refine measure_mono_null ?_ (ae_iff.mp heq)
    intro x hx
    exact fun h => hx.2 (h.mp hx.1)
  · refine measure_mono_null ?_ (ae_iff.mp heq)
    intro x hx
    exact fun h => hx.2 (h.mpr hx.1)

#print axioms rotation_of_fourierSaturation

end SteklovOdd
