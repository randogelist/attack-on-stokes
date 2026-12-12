import BKQRH_ODD_ZETA_IRRATIONALITY.Spine.Core

/-!
A fixed point for the additive mixture, conditional on explicit local estimates.
The reflection argument locates the initial zero using the functional equation.
All parameters use the same contraction after a real translation.
-/

noncomputable section

namespace BKQ

open ComplexConjugate
open scoped NNReal

def diskDen (s : ℂ) : ℂ := riemannZeta s - riemannZeta (s - 1)

def diskH (s : ℂ) : ℂ := riemannZeta s / diskDen s

/-- Subtract the affine approximation to H, centering the parameter at 1/8. -/
def diskResidual (s : ℂ) : ℂ := s - center - (4 / 3 : ℂ) * (diskH s - 1 / 8)

/-- The three estimates still required from the analytic disk certificate.
The table gives |P₀ - 1/8| < .007. The desired bound for the residual follows
from (4/3)(.007 + .042 · .22 + .017 + .00005) < .045. For its Lipschitz
constant, the derivative estimate gives (4/3) · .195 = .26. -/
structure DiskBounds : Prop where
  den_ne : ∀ s : ℂ, InDisk s → diskDen s ≠ 0
  size : ∀ s : ℂ, InDisk s → ‖diskResidual s‖ ≤ 9 / 200
  variation : ∀ s t : ℂ, InDisk s → InDisk t →
    ‖diskResidual s - diskResidual t‖ ≤ (13 / 50 : ℝ) * ‖s - t‖

private def diskShift (u : ℝ) : ℝ := (4 / 3) * (u - 1 / 8)

private def diskStep (u : ℝ) (s : ℂ) : ℂ :=
  center + diskResidual s + (diskShift u : ℂ)

private theorem step_fixed_iff (u : ℝ) (s : ℂ) :
    diskStep u s = s ↔ diskH s = (u : ℂ) := by
  constructor
  · intro hf
    apply sub_eq_zero.mp
    calc
      diskH s - (u : ℂ) = -(3 / 4 : ℂ) * (diskStep u s - s) := by
        unfold diskStep diskResidual diskShift
        push_cast
        ring
      _ = 0 := by rw [hf, sub_self, mul_zero]
  · intro hu
    unfold diskStep diskResidual diskShift
    push_cast
    rw [hu]
    ring

private theorem fixed_blend_zero (h : DiskBounds) {u : ℝ} {s : ℂ} (hs : InDisk s)
    (hf : diskStep u s = s) : blend u s = 0 := by
  have hh := (step_fixed_iff u s).mp hf
  unfold diskH at hh
  have he := (div_eq_iff (h.den_ne s hs)).mp hh
  calc
    blend u s = riemannZeta s - (u : ℂ) * diskDen s := by
      unfold blend diskDen
      ring
    _ = 0 := sub_eq_zero.mpr he

private theorem step_mem (h : DiskBounds) {u : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ 1 / 4)
    {s : ℂ} (hs : InDisk s) : InDisk (diskStep u s) := by
  have hshift : |diskShift u| ≤ 1 / 6 := by
    unfold diskShift
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have he : diskStep u s - center = diskResidual s + (diskShift u : ℂ) := by
    unfold diskStep
    ring
  unfold InDisk
  rw [he]
  refine (norm_add_le _ _).trans ?_
  rw [Complex.norm_real, Real.norm_eq_abs]
  linarith [h.size s hs]

private theorem step_sub (u : ℝ) (s t : ℂ) :
    diskStep u s - diskStep u t = diskResidual s - diskResidual t := by
  unfold diskStep
  ring

private theorem step_exists (h : DiskBounds) {u : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ 1 / 4) :
    ∃ s : ℂ, InDisk s ∧ diskStep u s = s := by
  let B : Set ℂ := {s | InDisk s}
  have hclosed : IsClosed B := by
    change IsClosed {s : ℂ | ‖s - center‖ ≤ (22 / 100 : ℝ)}
    exact isClosed_le (continuous_id.sub continuous_const).norm continuous_const
  have hc : center ∈ B := by
    change ‖center - center‖ ≤ (22 / 100 : ℝ)
    norm_num
  have hmap : Set.MapsTo (diskStep u) B B := fun _ hs => step_mem h h0 h1 hs
  have hcon : ContractingWith (⟨13 / 50, by norm_num⟩ : ℝ≥0)
      (hmap.restrict (diskStep u) B B) := by
    constructor
    · change (13 / 50 : ℝ) < 1
      norm_num
    · apply LipschitzWith.of_dist_le_mul
      intro x y
      change dist (diskStep u x.val) (diskStep u y.val) ≤
        (13 / 50 : ℝ) * dist x.val y.val
      rw [dist_eq_norm, dist_eq_norm, step_sub]
      exact h.variation x.val y.val x.property y.property
  obtain ⟨s, hs, hf, _⟩ := ContractingWith.exists_fixedPoint'
    hclosed.isComplete hmap hcon hc (edist_ne_top _ _)
  exact ⟨s, hs, hf.eq⟩

private theorem fixed_unique (h : DiskBounds) {u : ℝ} {s t : ℂ}
    (hs : InDisk s) (ht : InDisk t) (hf : diskStep u s = s)
    (hg : diskStep u t = t) : s = t := by
  have hv := h.variation s t hs ht
  rw [← step_sub u s t, hf, hg] at hv
  exact sub_eq_zero.mp (norm_eq_zero.mp (by linarith [norm_nonneg (s - t)]))

/-- The anchor at u = 0 lies close enough to the line that its reflection
remains in the same disk. The margin is 22/100 - 13/75 - 9/200 = 1/600. -/
private theorem reflected_mem (h : DiskBounds) {s : ℂ} (hs : InDisk s)
    (hf : diskStep 0 s = s) : InDisk (1 - conj s) := by
  have he : 1 - conj s - center =
      ((-(13 / 75) : ℝ) : ℂ) - conj (diskResidual s) := by
    calc
      _ = 1 - conj (diskStep 0 s) - center := by rw [hf]
      _ = _ := by
        unfold diskStep diskShift center
        simp only [map_add, map_mul, map_div₀, Complex.conj_ofNat,
          Complex.conj_ofReal, Complex.conj_I]
        push_cast
        ring
  unfold InDisk
  rw [he]
  refine (norm_sub_le _ _).trans ?_
  rw [Complex.norm_real, Real.norm_eq_abs, Complex.norm_conj]
  have hc : |(-(13 / 75) : ℝ)| = 13 / 75 := by norm_num
  rw [hc]
  linarith [h.size s hs]

private theorem reflected_zeta_zero {s : ℂ} (hs : InDisk s) (hz : riemannZeta s = 0) :
    riemannZeta (1 - conj s) = 0 := by
  have him : 0 < s.im := by
    have hl := (abs_le.mp ((Complex.abs_im_le_norm (s - center)).trans hs)).1
    have hc : center.im = 1415 / 100 := by norm_num [center]
    rw [Complex.sub_im, hc] at hl
    linarith
  have hn : ∀ n : ℕ, conj s ≠ -(n : ℂ) := by
    intro n he
    have hi := congrArg Complex.im he
    rw [Complex.conj_im, Complex.neg_im, Complex.natCast_im] at hi
    linarith
  have hone : conj s ≠ 1 := by
    intro he
    have hi := congrArg Complex.im he
    rw [Complex.conj_im, Complex.one_im] at hi
    linarith
  rw [riemannZeta_one_sub hn hone, riemannZeta_conj, hz, map_zero, mul_zero]

private theorem anchor_on_line (h : DiskBounds) {s : ℂ} (hs : InDisk s)
    (hf : diskStep 0 s = s) : s.re = 1 / 2 := by
  have hz : riemannZeta s = 0 := by
    simpa [blend] using fixed_blend_zero h hs hf
  have hmem := reflected_mem h hs hf
  have hfix : diskStep 0 (1 - conj s) = 1 - conj s := by
    apply (step_fixed_iff _ _).mpr
    rw [diskH, reflected_zeta_zero hs hz, zero_div, Complex.ofReal_zero]
  have he := congrArg Complex.re (fixed_unique h hs hmem hf hfix)
  rw [Complex.sub_re, Complex.one_re, Complex.conj_re] at he
  linarith

/-- Real translations have the same imaginary part. On any vertical chord
the residual contraction therefore rules out two distinct solutions. -/
private theorem fixed_same_re (h : DiskBounds) {u v : ℝ} {s t : ℂ}
    (hs : InDisk s) (ht : InDisk t) (hf : diskStep u s = s)
    (hg : diskStep v t = t) (hr : s.re = t.re) : s = t := by
  have him : (s - t).im = (diskResidual s - diskResidual t).im := by
    calc
      _ = (diskStep u s - diskStep v t).im := by rw [hf, hg]
      _ = _ := by
        simp only [diskStep, Complex.sub_im, Complex.add_im, Complex.ofReal_im]
        ring
  have habs : |(s - t).im| = ‖s - t‖ :=
    Complex.abs_im_eq_norm.mpr (by rw [Complex.sub_re, hr, sub_self])
  have hv := (Complex.abs_im_le_norm _).trans (h.variation s t hs ht)
  rw [← him, habs] at hv
  exact sub_eq_zero.mp (norm_eq_zero.mp (by linarith [norm_nonneg (s - t)]))

private theorem blend_fixed (h : DiskBounds) {u : ℝ} {s : ℂ} (hs : InDisk s)
    (hz : blend u s = 0) : diskStep u s = s := by
  apply (step_fixed_iff u s).mpr
  apply (div_eq_iff (h.den_ne s hs)).mpr
  unfold diskDen
  unfold blend at hz
  linear_combination hz

/-- For an existing zero the line criterion needs no bound on u. -/
theorem disk_zero_iff (h : DiskBounds) {u : ℝ} {s : ℂ} (hs : InDisk s)
    (hz : blend u s = 0) : s.re = 1 / 2 ↔ u = 0 := by
  have hf := blend_fixed h hs hz
  have hr : u = 0 → s.re = 1 / 2 := by
    intro hu
    subst u
    exact anchor_on_line h hs hf
  refine ⟨?_, hr⟩
  intro hline
  obtain ⟨t, ht, hg⟩ := step_exists h (u := 0) le_rfl (by norm_num)
  have he := fixed_same_re h hs ht hf hg (hline.trans (anchor_on_line h ht hg).symm)
  have hh := (step_fixed_iff u s).mp hf
  rw [he, (step_fixed_iff 0 t).mp hg, Complex.ofReal_zero] at hh
  exact Complex.ofReal_eq_zero.mp hh.symm

/-- Existence uses the closed parameter interval. -/
theorem disk_witness (h : DiskBounds) (u : ℝ) (h0 : 0 ≤ u) (h1 : u ≤ 1 / 4) :
    ∃! s : ℂ, InDisk s ∧ blend u s = 0 := by
  obtain ⟨s, hs, hf⟩ := step_exists h h0 h1
  refine ⟨s, ⟨hs, fixed_blend_zero h hs hf⟩, ?_⟩
  intro t ht
  exact fixed_unique h ht.1 hs (blend_fixed h ht.1 ht.2) hf

end BKQ

end
