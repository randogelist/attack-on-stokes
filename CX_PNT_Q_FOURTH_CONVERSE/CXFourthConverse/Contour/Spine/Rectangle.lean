import CXFourthConverse.Contour.Spine.Local
import CXFourthConverse.Contour.Spine.Location

/-!
The rectangle has vertical sides at left k and 2. Its interior contains
the first k trivial zeros and the open strip box, together with 1, 0 and -1.
-/

set_option autoImplicit false
noncomputable section

namespace Secondgen.Admission.OddURH.PrincipalFourth.Converse.Sharp.Contour

open RHRed.Box

private theorem rectangle_triv_re (j : ℕ) :
    (triv j).re = -2 * ((j : ℝ) + 1) := by
  simp [triv]

private theorem rectangle_interior (k : ℕ) (hk : 1 ≤ k) (T : ℝ) (hT : 2 ≤ T) :
    ∀ p ∈ poles k T hT, left k < p.re ∧ p.re < 2 ∧ -T < p.im ∧ p.im < T := by
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hw : left k < -1 := by unfold left; linarith
  intro p hp
  simp only [poles, Finset.mem_insert, Finset.mem_union] at hp
  rcases hp with rfl | rfl | rfl | hs | hj
  · refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num <;> linarith
  · refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num <;> linarith
  · refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num <;> linarith
  · obtain ⟨hpos, hlt, him, _⟩ := (zeros_finite hT).mem_toFinset.mp hs
    exact ⟨by linarith, by linarith, (abs_lt.mp him).1, (abs_lt.mp him).2⟩
  · unfold trivialSet at hj
    obtain ⟨j, hjRange, rfl⟩ := Finset.mem_image.mp hj
    have hjk : (j : ℝ) + 1 ≤ k := by
      exact_mod_cast Nat.succ_le_of_lt (Finset.mem_range.mp hjRange)
    have him : (triv j).im = 0 := by simp [triv]
    rw [rectangle_triv_re, him, left]
    exact ⟨by linarith, by linarith [Nat.cast_nonneg (α := ℝ) j],
      by linarith, by linarith⟩

private theorem rectangle_zeta_ne {k : ℕ} {T : ℝ} {hT : 2 ≤ T} (hf : sideFree T)
    {s : ℂ} (hw : left k ≤ s.re) (hv : |s.im| ≤ T) (hs : s ∉ poles k T hT) :
    riemannZeta s ≠ 0 := by
  intro hz
  by_cases h0 : s.re ≤ 0
  · obtain ⟨j, rfl⟩ := trivial_of_nonpos s h0 hz
    have hj : j < k := by
      apply lt_of_not_ge
      intro hkj
      have hkj' : (k : ℝ) ≤ j := by exact_mod_cast hkj
      rw [left, rectangle_triv_re] at hw
      linarith
    have hmem : triv j ∈ trivialSet k :=
      Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr hj, rfl⟩
    exact hs (by simp [poles, hmem])
  · have hpos := lt_of_not_ge h0
    have hlt : s.re < 1 := lt_of_not_ge fun h => riemannZeta_ne_zero_of_one_le_re h hz
    have him : |s.im| < T := lt_of_le_of_ne hv fun he =>
      hf s (by linarith) (by linarith) he hz
    have hmem : s ∈ strip T hT := by
      apply (zeros_finite hT).mem_toFinset.mpr
      exact ⟨hpos, hlt, him, by rw [principal_eq]; exact hz⟩
    exact hs (by simp [poles, hmem])

private theorem rectangle_analytic (n : ℕ) (hn : 1 ≤ n) {s : ℂ}
    (h1 : s ≠ 1) (h0 : s ≠ 0) (hm : s ≠ -1) (hz : riemannZeta s ≠ 0) :
    AnalyticAt ℂ (integrand n) s := by
  have hζ : AnalyticAt ℂ riemannZeta s := analyticOn_riemannZeta s h1
  have hd : AnalyticAt ℂ zD s := hζ.deriv.div hζ hz
  have hconst : AnalyticAt ℂ (fun _ : ℂ => (1 : ℂ)) s := analyticAt_const
  have hshift : AnalyticAt ℂ (fun z : ℂ => z + 1) s := analyticAt_id.add hconst
  have hbase : (n : ℂ) ∈ Complex.slitPlane :=
    Complex.natCast_mem_slitPlane.mpr (Nat.one_le_iff_ne_zero.mp hn)
  have hpow : AnalyticAt ℂ (fun z : ℂ => (n : ℂ) ^ (z+1)) s :=
    analyticAt_const.cpow hshift hbase
  have hs : s + 1 ≠ 0 := by simpa only [sub_neg_eq_add] using sub_ne_zero.mpr hm
  exact ((hd.neg.mul hpow).div analyticAt_id h0).div hshift hs

theorem rectangle (n k : ℕ) (hn : 1 ≤ n) (hk : 1 ≤ k) (T : ℝ) (hT : 2 ≤ T)
    (hf : sideFree T) :
    hor n k (-T) - hor n k T + Complex.I * ver n 2 T - Complex.I * ver n (left k) T =
      2 * Real.pi * Complex.I * ∑ p ∈ poles k T hT, residue n p := by
  have hleft : left k < 2 := by unfold left; linarith [Nat.cast_nonneg (α := ℝ) k]
  refine GlobalTheory.ResRect.residue_rectangle (integrand n) ⟨left k, -T⟩ ⟨2, T⟩
    (poles k T hT) (residue n) hleft (show -T < T by linarith)
    (rectangle_interior k hk T hT) ?_ (local_expansion n k hn T hT)
  intro s hs
  obtain ⟨hbox, hout⟩ := hs
  rw [Complex.mem_reProdIm] at hbox
  change s ∉ poles k T hT at hout
  have hw : left k ≤ s.re := hbox.1.1
  have hv : |s.im| ≤ T := abs_le.mpr hbox.2
  have h1 : s ≠ 1 := fun h => hout (by simp [poles, h])
  have h0 : s ≠ 0 := fun h => hout (by simp [poles, h])
  have hm : s ≠ -1 := fun h => hout (by simp [poles, h])
  exact (rectangle_analytic n hn h1 h0 hm
    (rectangle_zeta_ne hf hw hv hout)).differentiableAt.differentiableWithinAt

end Secondgen.Admission.OddURH.PrincipalFourth.Converse.Sharp.Contour

end
