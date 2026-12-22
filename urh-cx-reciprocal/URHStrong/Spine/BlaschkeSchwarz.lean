import URHStrong.Spine.Analytics

/-!
A Schwarz factor at a real zero in a half-plane. Transport to the unit disk
and apply the Schwarz lemma to the divided slope. The divided slope retains
the value of the quotient at the removed zero.
-/
set_option autoImplicit false
noncomputable section

namespace URHStrong
open Metric Set

namespace SchwarzFactor

def toDisk (a u : ℝ) (z : ℂ) : ℂ :=
  (z - (u : ℂ)) / (z + (u : ℂ) - 2 * (a : ℂ))

def fromDisk (a u : ℝ) (w : ℂ) : ℂ :=
  (a : ℂ) + ((u - a : ℝ) : ℂ) * ((1+w)/(1-w))

theorem gap (a u : ℝ) (z : ℂ) :
    ‖z + (u : ℂ) - 2 * (a : ℂ)‖^2 - ‖z - (u : ℂ)‖^2 =
      4 * (z.re - a) * (u - a) := by
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.re_ofNat, Complex.im_ofNat]
  ring

theorem denom_ne {a u : ℝ} (hu : a < u) {z : ℂ} (hz : a < z.re) :
    z + (u : ℂ) - 2 * (a : ℂ) ≠ 0 := by
  intro h
  have ha := gap a u z
  rw [h, norm_zero] at ha
  have hp : 0 < 4 * (z.re - a) * (u - a) :=
    mul_pos (mul_pos (by norm_num) (sub_pos.mpr hz)) (sub_pos.mpr hu)
  linarith only [ha, hp, sq_nonneg ‖z - (u : ℂ)‖]

theorem toDisk_mem {a u : ℝ} (hu : a < u) {z : ℂ} (hz : a < z.re) :
    toDisk a u z ∈ ball (0 : ℂ) 1 := by
  rw [mem_ball, dist_zero_right, toDisk, norm_div, div_lt_iff₀ (norm_pos_iff.mpr (denom_ne hu hz)), one_mul]
  have hp : 0 < 4 * (z.re - a) * (u - a) :=
    mul_pos (mul_pos (by norm_num) (sub_pos.mpr hz)) (sub_pos.mpr hu)
  by_contra! h
  have hsq := pow_le_pow_left₀ (norm_nonneg _) h 2
  linarith only [gap a u z, hp, hsq]

private theorem disk_ne {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) : 1 - w ≠ 0 := by
  intro h
  have he : w = 1 := (sub_eq_zero.mp h).symm
  simpa [he, mem_ball] using hw

theorem fromDisk_mem {a u : ℝ} (hu : a < u) {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) :
    a < (fromDisk a u w).re := by
  have hn : ‖w‖ < 1 := by simpa [mem_ball] using hw
  have hs : Complex.normSq w < 1 :=
    lt_of_not_ge (fun h => (not_le_of_gt hn) (Complex.one_le_normSq_iff.mp h))
  have hr : 0 < ((1+w)/(1-w)).re := by
    rw [Complex.div_re, ← add_div]
    refine div_pos ?_ (Complex.normSq_pos.mpr (disk_ne hw))
    simp only [Complex.add_re, Complex.sub_re, Complex.add_im, Complex.sub_im,
      Complex.one_re, Complex.one_im]
    rw [Complex.normSq_apply] at hs
    linarith only [hs]
  unfold fromDisk
  rw [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero]
  exact lt_add_of_pos_right _ (mul_pos (sub_pos.mpr hu) hr)

theorem fromDisk_toDisk {a u : ℝ} (hu : a < u) {z : ℂ} (hz : a < z.re) :
    fromDisk a u (toDisk a u z) = z := by
  have hd := denom_ne hu hz
  have hn := disk_ne (toDisk_mem hu hz)
  have he : (1 + toDisk a u z) * ((u : ℂ) - (a : ℂ)) =
      (z - (a : ℂ)) * (1 - toDisk a u z) := by
    unfold toDisk
    field_simp <;> ring
  unfold fromDisk
  rw [Complex.ofReal_sub, mul_comm, div_mul_eq_mul_div₀, he, mul_div_cancel_right₀ _ hn]
  ring

theorem toDisk_diff {a u : ℝ} (hu : a < u) :
    DifferentiableOn ℂ (toDisk a u) {z : ℂ | a < z.re} := by
  have hn : DifferentiableOn ℂ (fun z : ℂ => z - (u : ℂ)) {z : ℂ | a < z.re} := by
    fun_prop
  have hd : DifferentiableOn ℂ (fun z : ℂ => z + (u : ℂ) - 2 * (a : ℂ))
      {z : ℂ | a < z.re} := by fun_prop
  exact hn.div hd (fun _ hz => denom_ne hu hz)

theorem fromDisk_diff (a u : ℝ) :
    DifferentiableOn ℂ (fromDisk a u) (ball (0 : ℂ) 1) := by
  have hn : DifferentiableOn ℂ (fun w : ℂ => 1+w) (ball (0 : ℂ) 1) := by fun_prop
  have hd : DifferentiableOn ℂ (fun w : ℂ => 1-w) (ball (0 : ℂ) 1) := by fun_prop
  have ha : DifferentiableOn ℂ (fun _ : ℂ => (a : ℂ)) (ball (0 : ℂ) 1) := by fun_prop
  have hu : DifferentiableOn ℂ (fun _ : ℂ => ((u-a : ℝ) : ℂ)) (ball (0 : ℂ) 1) := by fun_prop
  exact ha.add (hu.mul (hn.div hd (fun _ hw => disk_ne hw)))

end SchwarzFactor

open SchwarzFactor

theorem half_schwarz (a u : ℝ) (hu : a < u) (f : ℂ → ℂ) (M : ℝ)
    (hd : DifferentiableOn ℂ f {z : ℂ | a < z.re})
    (hb : ∀ z : ℂ, a < z.re → ‖f z‖ ≤ M) (h0 : f (u : ℂ) = 0) :
    ∃ g : ℂ → ℂ, DifferentiableOn ℂ g {z : ℂ | a < z.re} ∧
      (∀ z : ℂ, a < z.re → ‖g z‖ ≤ M) ∧
      ∀ z : ℂ, a < z.re →
        f z = (z - (u : ℂ))/(z + (u : ℂ) - 2 * (a : ℂ)) * g z := by
  let F := f ∘ fromDisk a u
  have hf : DifferentiableOn ℂ F (ball (0 : ℂ) 1) :=
    hd.comp (fromDisk_diff a u) (fun _ hw => fromDisk_mem hu hw)
  have hF0 : F 0 = 0 := by
    have hu0 : fromDisk a u 0 = (u : ℂ) := by simp [fromDisk] <;> ring
    exact (congrArg f hu0).trans h0
  have hmaps : MapsTo F (ball (0 : ℂ) 1) (closedBall (F 0) M) := by
    intro w hw
    rw [mem_closedBall, hF0, dist_zero_right]
    exact hb _ (fromDisk_mem hu hw)
  have hs : DifferentiableOn ℂ (dslope F 0) (ball (0 : ℂ) 1) :=
    (Complex.differentiableOn_dslope (ball_mem_nhds _ zero_lt_one)).mpr hf
  refine ⟨dslope F 0 ∘ toDisk a u, hs.comp (toDisk_diff hu) (fun _ hz => toDisk_mem hu hz), ?_, ?_⟩
  · intro z hz
    have h := Complex.norm_dslope_le_div_of_mapsTo_ball hf hmaps (toDisk_mem hu hz)
    rw [div_one] at h
    exact h
  · intro z hz
    have hh := sub_smul_dslope_of_zero hF0 (toDisk a u z)
    rw [sub_zero, smul_eq_mul] at hh
    have he : F (toDisk a u z) = f z := congrArg f (fromDisk_toDisk hu hz)
    exact (hh.trans he).symm

end URHStrong
end
