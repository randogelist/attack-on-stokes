import Ramanujanse.T3Liouville.Converse.Spine.Occupation

/-! A record-band criterion for the normalized production F = g'/g².
A lower derivative bound is used only while crossing a single compact
positive band on the record set. There is no second derivative assumption. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
open Set Filter

namespace T3Liouville.Converse

variable {T : ℝ} {g F : ℝ → ℝ}

/-- The whole interval consists of records above H. -/
def Descent (g F : ℝ → ℝ) (a b H s t : ℝ) : Prop :=
  s < t ∧ F s = b ∧ F t = a ∧
    ∀ x ∈ Icc s t, IsRecord g x ∧ H ≤ g x ∧ F x ∈ Icc a b

theorem late_descent (P : RecordCore T g F) (hn : ¬ PositiveTail T F)
    {a b : ℝ} (ha : 0 < a) (hab : a < b) (H : ℝ) {v : ℝ} (hv : v ∈ Ico (0 : ℝ) T) :
    ∃ s t : ℝ, v < s ∧ t < T ∧ Descent g F a b H s t := by
  obtain ⟨z, hz, hH, hr, hfast⟩ := fast_record P hv (ha.trans hab) H
  have hz0 : 0 < z := hv.1.trans_lt hz.1
  have hex : ∃ r ∈ Ico z T, F r < a := by
    by_contra h
    exact hn ⟨a, ha, z, ⟨hz0.le, hz.2⟩,
      fun r hr' => le_of_not_gt (fun hl => h ⟨r, hr', hl⟩)⟩
  obtain ⟨r, hr', hlo⟩ := hex
  obtain ⟨t, ht, _, _, hta, hpos⟩ :=
    first_record_drop P ⟨hz0, hz.2⟩ hr ha (hab.trans hfast) hr'.1 hr'.2 hlo.le
  have htT := ht.2.trans_lt hr'.2
  have hsub : Icc z t ⊆ Ico (0 : ℝ) T := fun _ h => ⟨hz0.le.trans h.1, h.2.trans_lt htT⟩
  have hm : MonotoneOn g (Icc z t) := by
    apply increasing_on_segment (P.g_cont.mono hsub)
    intro x hx
    have hg : a ≤ F x := hta.symm.trans_le (hpos x hx)
    exact ⟨_, P.g_deriv x ⟨hz0.trans hx.1, hx.2.trans htT⟩,
      mul_nonneg (ha.le.trans hg) (sq_nonneg _)⟩
  let S := Icc z t ∩ F ⁻¹' ({b} : Set ℝ)
  have hc : IsClosed S :=
    (P.F_cont.mono hsub).preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton
  have hcompact : IsCompact S :=
    isCompact_Icc.of_isClosed_subset hc (show S ⊆ Icc z t from fun _ h => h.1)
  obtain ⟨w, hw, hwb⟩ := intermediate_value_Icc' ht.1.le (P.F_cont.mono hsub)
    (show b ∈ Icc (F t) (F z) from ⟨hta.trans_le hab.le, hfast.le⟩)
  obtain ⟨s, hs, hlast⟩ := hcompact.exists_isMaxOn ⟨w, hw, hwb⟩ continuousOn_id
  have hsb : F s = b := hs.2
  have hst : s < t := lt_of_le_of_ne hs.1.2 (fun he =>
    hab.ne (hta.symm.trans ((congrArg F he.symm).trans hsb)))
  refine ⟨s, t, hz.1.trans_le hs.1.1, htT, hst, hsb, hta, ?_⟩
  intro x hx
  have hzx : z ≤ x := hs.1.1.trans hx.1
  have hx' : x ∈ Icc z t := ⟨hzx, hx.2⟩
  have hinc := hm (left_mem_Icc.mpr ht.1.le) hx' hzx
  refine ⟨?_, hH.trans hinc, ?_, ?_⟩
  · intro y hy
    rcases le_total y z with h | h
    · exact (hr y ⟨hy.1, h⟩).trans hinc
    · exact hm ⟨h, hy.2.trans hx.2⟩ hx' hy.2
  · rcases hzx.eq_or_lt with he | h
    · rw [← he]
      exact hab.le.trans hfast.le
    rcases hx.2.eq_or_lt with he | hl
    · rw [he, hta]
    exact hta.symm.trans_le (hpos x ⟨h, hl⟩)
  · apply le_of_not_gt
    intro hhigh
    have hsub' : Icc x t ⊆ Ico (0 : ℝ) T := fun _ h => hsub ⟨hzx.trans h.1, h.2⟩
    obtain ⟨y, hy, hyb⟩ := intermediate_value_Icc' hx.2 (P.F_cont.mono hsub')
      (show b ∈ Icc (F t) (F x) from ⟨hta.trans_le hab.le, hhigh.le⟩)
    have hys : y ≤ s := hlast (show y ∈ S from ⟨⟨hzx.trans hy.1, hy.2⟩, hyb⟩)
    exact hhigh.ne (hsb.symm.trans (congrArg F (le_antisymm hx.1 (hy.1.trans hys))))

/-- A slope bound only at high records in one positive band. -/
def BandSlope (T : ℝ) (g F : ℝ → ℝ) : Prop :=
  ∃ a b H C : ℝ, 0 < a ∧ a < b ∧ 0 < C ∧
    ∀ x ∈ Ioo (0 : ℝ) T, IsRecord g x → H ≤ g x → F x ∈ Icc a b →
      ∃ d : ℝ, HasDerivAt F d x ∧ -(C * g x) ≤ d

private def Majorant (g J : ℝ → ℝ) (u : ℝ) : Prop :=
  ContinuousOn J (Icc 0 u) ∧
  ∀ x ∈ Ioc (0 : ℝ) u, ∃ d : ℝ, HasDerivAt J d x ∧ g x ≤ d

private theorem majorant_mono (P : RecordCore T g F) {J : ℝ → ℝ} {u : ℝ}
    (hu : u < T) (hJ : Majorant g J u) : MonotoneOn J (Icc 0 u) := by
  apply increasing_on_segment hJ.1
  intro x hx
  obtain ⟨d, hd, he⟩ := hJ.2 x ⟨hx.1, hx.2.le⟩
  exact ⟨d, hd, zero_le_one.trans ((P.g_one x ⟨hx.1.le, hx.2.trans hu⟩).trans he)⟩

/-- Each complete fall consumes at least b-a units of C times the
majorant increment, for any common prefix that includes it. -/
theorem positiveTail_iff_bandSlope (P : RecordCore T g F) :
    PositiveTail T F ↔ BandSlope T g F := by
  constructor
  · rintro ⟨m, hm, v, hv, htail⟩
    have hsub : Icc (0 : ℝ) v ⊆ Ico 0 T := fun _ h => ⟨h.1, h.2.trans_lt hv.2⟩
    obtain ⟨z, _, hmax⟩ := isCompact_Icc.exists_isMaxOn
      (nonempty_Icc.mpr hv.1) (P.g_cont.mono hsub)
    refine ⟨m / 2 / 2, m / 2, g z + 1, 1, half_pos (half_pos hm),
      half_lt_self (half_pos hm), one_pos, ?_⟩
    intro x hx _ hh hf
    rcases le_total x v with h | h
    · have hsmall : g x ≤ g z := hmax ⟨hx.1.le, h⟩
      linarith only [hsmall, hh]
    · exact ((half_lt_self hm).not_ge ((htail x ⟨h, hx.2⟩).trans hf.2)).elim
  · rintro ⟨a, b, H, C, ha, hab, hC, hbound⟩
    by_contra hn
    obtain ⟨B, hbudget⟩ := P.budget
    have hstack : ∀ n : ℕ, ∃ v ∈ Ico (0 : ℝ) T, ∀ u ∈ Ico v T, ∀ J : ℝ → ℝ,
        Majorant g J u → (n : ℝ) * (b - a) ≤ C * (J v - J 0) := by
      intro n
      induction n with
      | zero =>
        refine ⟨0, ⟨le_rfl, P.time_pos⟩, ?_⟩
        intro u hu J hJ
        simp
      | succ n ih =>
        obtain ⟨v, hv, hprev⟩ := ih
        obtain ⟨s, t, hvs, ht, hst, hsb, hta, hband⟩ := late_descent P hn ha hab H hv
        have hs := hv.1.trans_lt hvs
        refine ⟨t, ⟨(hs.trans hst).le, ht⟩, ?_⟩
        intro u hu J hJ
        have hpre := hprev u ⟨(hvs.trans hst).le.trans hu.1, hu.2⟩ J hJ
        have hle : J v ≤ J s := majorant_mono P hu.2 hJ
          ⟨hv.1, (hvs.trans hst).le.trans hu.1⟩ ⟨hs.le, hst.le.trans hu.1⟩ hvs.le
        have hsub : Icc s t ⊆ Ico (0 : ℝ) T :=
          fun _ hx => ⟨hs.le.trans hx.1, hx.2.trans_lt ht⟩
        have hsubJ : Icc s t ⊆ Icc (0 : ℝ) u :=
          fun _ hx => ⟨hs.le.trans hx.1, hx.2.trans hu.1⟩
        have hm : MonotoneOn (fun x => F x + C * J x) (Icc s t) := by
          apply increasing_on_segment ((P.F_cont.mono hsub).add
            (continuousOn_const.mul (hJ.1.mono hsubJ)))
          intro x hx
          obtain ⟨hr, hh, hf⟩ := hband x ⟨hx.1.le, hx.2.le⟩
          obtain ⟨d, hd, hlo⟩ := hbound x ⟨hs.trans hx.1, hx.2.trans ht⟩ hr hh hf
          obtain ⟨e, he, hj⟩ := hJ.2 x ⟨hs.trans hx.1, hx.2.le.trans hu.1⟩
          refine ⟨_, hd.add (he.const_mul C), ?_⟩
          linarith only [hlo, mul_le_mul_of_nonneg_left hj hC.le]
        have hcharge : F s + C * J s ≤ F t + C * J t :=
          hm (left_mem_Icc.mpr hst.le) (right_mem_Icc.mpr hst.le) hst.le
        rw [hsb, hta] at hcharge
        rw [Nat.cast_succ]
        linarith only [hpre, hcharge, mul_le_mul_of_nonneg_left hle hC.le]
    obtain ⟨n, hn'⟩ := exists_nat_gt (C * B / (b - a))
    obtain ⟨v, hv, hv'⟩ := hstack n
    obtain ⟨J, hc, hd, hj⟩ := hbudget v hv
    have hl := hv' v ⟨le_rfl, hv.2⟩ J ⟨hc, hd⟩
    have hu : J v - J 0 ≤ B := (sub_le_self _ (hj 0 (left_mem_Icc.mpr hv.1)).1).trans
      (hj v (right_mem_Icc.mpr hv.1)).2
    exact (not_le_of_gt ((div_lt_iff₀ (sub_pos.mpr hab)).mp hn'))
      (hl.trans (mul_le_mul_of_nonneg_left hu hC.le))

end T3Liouville.Converse
end
