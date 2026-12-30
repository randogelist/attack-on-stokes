import CollatzDeltaOne.Spine.LogCross
import CollatzDeltaOne.Spine.Squeeze

/-! The proportion of positive inputs reaching 1 through an inclusive cutoff. -/
namespace CollatzDeltaOne
open Filter Topology Real Inverse
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000

def profile (x : ℝ) : ℝ := ((hits ⌊exp x⌋₊).card : ℝ) / exp x

theorem hits_count (X : ℕ) : (hits X).card = DensityCounts.count hit (X+1) := by
  classical
  have he : hits X = (DensityCounts.members hit (X+1)).toFinset := by
    ext n
    rw [mem_hits, List.mem_toFinset, DensityCounts.mem_members, Nat.lt_succ_iff]
  rw [he]
  exact List.toFinset_card_of_nodup (DensityCounts.members_nodup _ _)

theorem hits_bound (X : ℕ) : (hits X).card ≤ X := by
  classical
  have hs : hits X ⊆ Finset.Icc 1 X := Finset.filter_subset _ _
  have := Finset.card_le_card hs
  rw [Nat.card_Icc] at this
  omega

theorem profile_bounds (x : ℝ) : 0 ≤ profile x ∧ profile x ≤ 1 := by
  unfold profile
  refine ⟨by positivity, (div_le_one (exp_pos x)).mpr ?_⟩
  exact (Nat.cast_le.mpr (hits_bound ⌊exp x⌋₊)).trans (Nat.floor_le (exp_pos x).le)

theorem profile_nat (X : ℕ) (hx : 0 < X) : profile (log X) = share X := by
  have hp : (0 : ℝ) < X := Nat.cast_pos.mpr hx
  simp only [profile, exp_log hp, Nat.floor_natCast, hits_count, share]

theorem share_limit {δ : ℝ} (h : Tendsto profile atTop (𝓝 δ)) :
    Tendsto share atTop (𝓝 δ) := by
  have ht : Tendsto (fun X : ℕ => log (X : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  apply (h.comp ht).congr'
  filter_upwards [eventually_gt_atTop 0] with X hx
  exact profile_nat X hx

theorem window (x h : ℝ) (hh : 0 < h) :
    exp (-h) * (Hlog x - Hlog (x-h)) ≤ profile x - exp (-h)*profile (x-h) ∧
    profile x - exp (-h)*profile (x-h) ≤ Hlog x - Hlog (x-h) := by
  let B := hits ⌊exp x⌋₊
  let A := hits ⌊exp (x-h)⌋₊
  let W := B \ A
  have sub : A ⊆ B := by
    intro n hn
    obtain ⟨hl,hu⟩ := (mem_hits _ _).mp hn
    exact (mem_hits _ _).mpr ⟨hl.trans (Nat.floor_mono
      (exp_le_exp.mpr (by linarith : x-h ≤ x))),hu⟩
  have hw (n : ℕ) (hn : n ∈ W) :
      exp (-h) * (n:ℝ)⁻¹ ≤ (exp x)⁻¹ ∧ (exp x)⁻¹ ≤ (n:ℝ)⁻¹ := by
    obtain ⟨hb,ha⟩ := Finset.mem_sdiff.mp hn
    obtain ⟨hle,hitn⟩ := (mem_hits _ _).mp hb
    have hu := (Nat.cast_le.mpr hle : (n:ℝ) ≤ ⌊exp x⌋₊).trans
      (Nat.floor_le (exp_pos x).le)
    have hl : exp (x-h) < (n:ℝ) := by
      by_contra! h
      exact ha ((mem_hits _ _).mpr ⟨Nat.le_floor h,hitn⟩)
    have hpos := (exp_pos _).trans hl
    constructor
    · rw [← div_eq_mul_inv, ← one_div (exp x), div_le_div_iff₀ hpos (exp_pos _)]
      rw [mul_comm, ← exp_add, one_mul, ← sub_eq_add_neg]
      exact hl.le
    · simpa only [one_div] using one_div_le_one_div_of_le hpos hu
  have hmass : Hlog x - Hlog (x-h) = ∑ n ∈ W, (n:ℝ)⁻¹ := by
    symm
    rw [eq_sub_iff_add_eq]
    exact Finset.sum_sdiff sub
  have hcard : (W.card:ℝ) + (A.card:ℝ) = (B.card:ℝ) := by
    exact_mod_cast Finset.card_sdiff_add_card_eq_card sub
  have hnum : profile x - exp (-h)*profile (x-h) = ∑ _n ∈ W, (exp x)⁻¹ := by
    rw [Finset.sum_const, nsmul_eq_mul, ← div_eq_mul_inv]
    change (B.card:ℝ) / exp x - exp (-h) * ((A.card:ℝ) / exp (x-h)) =
      (W.card:ℝ) / exp x
    rw [← hcard, sub_eq_add_neg x h, exp_add]
    have hx := (exp_pos x).ne'
    have hh' := (exp_pos (-h)).ne'
    field_simp
    <;> ring
  rw [hmass, hnum, Finset.mul_sum]
  exact ⟨Finset.sum_le_sum (fun n hn => (hw n hn).1),
    Finset.sum_le_sum (fun n hn => (hw n hn).2)⟩

private theorem inc_bound (x h : ℝ) (hh : 0 ≤ h) (hu : h ≤ 1) :
    0 ≤ Hlog (x+h) - Hlog x ∧ Hlog (x+h) - Hlog x ≤ 3 := by
  rcases hh.eq_or_lt with he | hp
  · subst h
    simp
  have hl := window (x+h) h hp
  rw [add_sub_cancel_right] at hl
  have hm := profile_bounds (x+h)
  have hn := profile_bounds x
  have hpos : 0 ≤ Hlog (x+h) - Hlog x := by
    have hs : hits ⌊exp x⌋₊ ⊆ hits ⌊exp (x+h)⌋₊ := by
      intro n hn'
      obtain ⟨hn₁,hn₂⟩ := (mem_hits _ _).mp hn'
      exact (mem_hits _ _).mpr ⟨hn₁.trans (Nat.floor_mono
        (exp_le_exp.mpr (by linarith : x ≤ x+h))),hn₂⟩
    apply sub_nonneg.mpr
    unfold Hlog reciprocal
    exact Finset.sum_le_sum_of_subset_of_nonneg hs
      (fun i _ _ => inv_nonneg.mpr (Nat.cast_nonneg i))
  refine ⟨hpos, ?_⟩
  have hm' : exp (-h) * (Hlog (x+h) - Hlog x) ≤ 1 := by
    linarith only [hl.1, hm.2, mul_nonneg (exp_pos (-h)).le hn.1]
  have hr := mul_le_mul_of_nonneg_left hm' (exp_pos h).le
  rw [← mul_assoc, ← exp_add, add_neg_cancel, exp_zero, one_mul, mul_one] at hr
  exact hr.trans ((exp_le_exp.mpr hu).trans Real.exp_one_lt_three.le)

theorem centered_bound (d : ℝ) :
    ∃ C : ℝ, ∀ x h : ℝ, |h| ≤ 1 → |centered d (x+h) - centered d x| ≤ C := by
  refine ⟨3 + |d|, ?_⟩
  intro x h hh
  obtain ⟨hl,hu⟩ := abs_le.mp hh
  have ht : |Hlog (x+h) - Hlog x| ≤ 3 := by
    rcases le_total 0 h with hp | hm
    · obtain ⟨ha,hb⟩ := inc_bound x h hp hu
      exact abs_le.mpr ⟨by linarith,hb⟩
    · obtain ⟨ha,hb⟩ := inc_bound (x+h) (-h) (by linarith) (by linarith)
      rw [add_neg_cancel_right] at ha hb
      exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hv : |max (x+h) 0 - max x 0| ≤ 1 := by
    simp only [max_def]
    split_ifs <;> apply abs_le.mpr <;> constructor <;> linarith
  unfold centered
  rw [show Hlog (x+h) - d * max (x+h) 0 - (Hlog x - d * max x 0) =
    (Hlog (x+h) - Hlog x) - d * (max (x+h) 0 - max x 0) by ring]
  rw [sub_eq_add_neg (Hlog (x+h) - Hlog x) (d * (max (x+h) 0 - max x 0))]
  apply (abs_add_le _ _).trans
  rw [abs_neg]
  rw [abs_mul]
  exact add_le_add ht (mul_le_of_le_one_right (abs_nonneg _) hv)

end
end CollatzDeltaOne
