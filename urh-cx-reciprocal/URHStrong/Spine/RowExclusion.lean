import URHStrong.main
import URHStrong.Spine.ZeroFactor
import URHStrong.Spine.Approximation
import URHStrong.Spine.Blaschke
import URHStrong.Spine.Three

/-!
The center has the same imaginary part as the proposed zero. The outer
disk fits in the right half-plane and the unit disk fits in the region of
bounded logarithmic derivative. The constants are fixed before the choice
of the positive block.
-/
set_option autoImplicit false
noncomputable section
namespace URHStrong
open Metric

namespace Exclusion

private theorem left_edge {c z : ℂ} {R : ℝ} (hc : c.re = 6)
    (hz : z ∈ closedBall c R) : 6 - R ≤ z.re := by
  have hd : ‖z-c‖ ≤ R := by simpa only [mem_closedBall, dist_eq_norm] using hz
  have ht := (abs_le.mp ((Complex.abs_re_le_norm (z-c)).trans hd)).1
  rw [Complex.sub_re, hc] at ht
  linarith only [ht]

theorem disks {w : ℂ} (hw : w ∈ rightDomain) (hl : w.re < 4) :
    ∃ (c : ℂ) (R δ : ℝ), c.re = 6 ∧ 1 < dist w c ∧ dist w c < R ∧
      0 < δ ∧ δ ≤ 7 ∧ closedBall c R ⊆ rightDomain ∧
      ∀ z ∈ closedBall c R, δ ≤ 2*z.re-1 := by
  let c : ℂ := w + ((6-w.re : ℝ) : ℂ)
  have hc : c.re = 6 := by simp only [c, Complex.add_re, Complex.ofReal_re]; ring
  have hdist : dist w c = 6-w.re := by
    rw [dist_comm, dist_eq_norm]
    unfold c
    rw [add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith : 0 < 6-w.re)]
  change (1:ℝ)/2 < w.re at hw
  let R : ℝ := (dist w c + 11/2)/2
  have hR : dist w c < R := by unfold R; linarith only [hw, hdist]
  have hR' : R < 11/2 := by unfold R; linarith only [hw, hdist]
  refine ⟨c, R, 11-2*R, hc, by linarith, hR, by linarith, by linarith, ?_, ?_⟩
  · intro z hz
    change (1:ℝ)/2 < z.re
    linarith only [left_edge hc hz, hR']
  · intro z hz
    linarith only [left_edge hc hz]

theorem disk_bounds {c : ℂ} {R : ℝ} (hs : closedBall c R ⊆ rightDomain)
    {A B : ℂ → ℂ} (hA : DifferentiableOn ℂ A rightDomain)
    (hB : DifferentiableOn ℂ B rightDomain) :
    ∃ P : ℝ, 0 < P ∧ ∀ z ∈ closedBall c R, ‖A z‖ ≤ P ∧ ‖B z‖ ≤ P := by
  have hc := isCompact_closedBall c R
  obtain ⟨a, ha⟩ := hc.exists_bound_of_continuousOn (hA.continuousOn.mono hs)
  obtain ⟨b, hb⟩ := hc.exists_bound_of_continuousOn (hB.continuousOn.mono hs)
  refine ⟨1 + |a| + |b|, by positivity, ?_⟩
  intro z hz
  constructor
  · linarith only [ha z hz, le_abs_self a, abs_nonneg b]
  · linarith only [hb z hz, le_abs_self b, abs_nonneg a]

end Exclusion

open Exclusion

theorem rowExclusion : RowExclusion := by
  intro r hr blocks w hw hzero
  have hl : w.re < 4 := by
    obtain ⟨_, _, h⟩ := hr.2
    exact lt_of_not_ge (fun hge => (h w hge).1 hzero)
  obtain ⟨c, R, δ, hc, hwc, hR, hδ, hδ7, hsub, hedge⟩ := disks hw hl
  obtain ⟨A, B, hA, hB, hAw, hBw, hAB⟩ := zero_factor hr hw hzero
  obtain ⟨P, hP, hbound⟩ := disk_bounds hsub hA hB
  obtain ⟨M, hM, happrox⟩ := approximation hr δ hδ hδ7
  obtain ⟨K, hK, hdecay⟩ := zeros_decay c hc
  let T := P + P*M + P*K*M
  have hT : 0 < T := by unfold T; positivity
  obtain ⟨k, N, hk, hprop⟩ :=
    propagate c w R hwc hR T hT ‖A w‖ (norm_pos_iff.mpr hAw)
  obtain ⟨d, b, hd, hb, hp⟩ := blocks k N hk
  obtain ⟨U, D, hU, hUb, hD, hDb, hDn, hDU⟩ := happrox d b (by omega) hp
  let E : ℂ → ℂ := fun z => A z + B z * U z
  have hE : DifferentiableOn ℂ E rightDomain := hA.add (hB.mul hU)
  have houter (z : ℂ) (hz : z ∈ closedBall c R) : ‖E z‖ ≤ T*(1+(b:ℝ)) := by
    obtain ⟨ha, hb'⟩ := hbound z hz
    refine (norm_add_le (A z) (B z * U z)).trans ?_
    rw [norm_mul]
    calc
      _ ≤ P*(1+(b:ℝ)) + P*(M*(1+(b:ℝ))) :=
        add_le_add (ha.trans (le_mul_of_one_le_right hP.le
          (le_add_of_nonneg_right (Nat.cast_nonneg b))))
          (mul_le_mul hb' (hUb z (hsub hz) (hedge z hz)) (norm_nonneg _) hP.le)
      _ = (P+P*M)*(1+(b:ℝ)) := by ring
      _ ≤ _ := by unfold T; exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (by positivity)
  have hinner (z : ℂ) (hz : z ∈ closedBall c 1) :
      (d:ℝ)*‖E z‖ ≤ T*(1+(b:ℝ)) := by
    have hf : z ∈ far := by
      change 4 < z.re
      linarith only [Exclusion.left_edge hc hz]
    have hzR : z ∈ closedBall c R := closedBall_subset_closedBall (hwc.trans hR).le hz
    have he : E z = B z * D z := by
      unfold E
      rw [hAB z hf, hDU z hf, mul_add]
    have hsmall := hdecay D d (M*(1+(b:ℝ))) (by positivity) hD hDb hDn z hz
    rw [he, norm_mul, mul_left_comm (d:ℝ)]
    calc
      _ ≤ P*(K*(M*(1+(b:ℝ)))) :=
        mul_le_mul (hbound z hzR).2 hsmall (by positivity) hP.le
      _ = P*K*M*(1+(b:ℝ)) := by ring
      _ ≤ _ := by unfold T; exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) (by positivity)
  have hlt := hprop d b (by omega) hb E (hE.mono hsub) houter hinner
  have hew : E w = A w := by simp [E, hBw]
  rw [hew] at hlt
  exact (lt_irrefl _ hlt)

end URHStrong
end
