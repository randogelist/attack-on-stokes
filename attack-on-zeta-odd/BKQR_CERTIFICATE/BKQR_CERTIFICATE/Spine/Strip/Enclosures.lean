import BKQR_CERTIFICATE.main
import BKQR_CERTIFICATE.Spine.Strip.DiskReduction

/-! The two zeta enclosures are the remaining analytic input.
The division and all inner-disk estimates are downstream of these bounds. -/

noncomputable section
namespace BKQ.Certificate.Strip

structure ZetaEnclosures : Prop where
  zeta : ∀ z : ℂ, ‖z‖ ≤ 1 / 4 →
    ‖riemannZeta (center + z) - diskA z‖ ≤ 1 / 50000
  difference : ∀ z : ℂ, ‖z‖ ≤ 1 / 4 →
    ‖diskDen (center + z) - diskJ z‖ ≤ 1 / 50000

theorem diskDen_lower (h : ZetaEnclosures) (z : ℂ) (hz : ‖z‖ ≤ 1 / 4) :
    79 / 100 ≤ ‖diskDen (center + z)‖ := by
  have he := (Complex.abs_re_le_norm _).trans (h.difference z hz)
  rw [Complex.sub_re, abs_le] at he
  exact le_trans (by linarith only [he.1, diskJ_lower z hz])
    (Complex.re_le_norm (diskDen (center + z)))

private theorem disk_numerator (h : ZetaEnclosures) (z : ℂ) (hz : ‖z‖ ≤ 1 / 4) :
    ‖riemannZeta (center + z) - diskPoly z * diskDen (center + z)‖ ≤ 1 / 30000 := by
  have ha := h.zeta z hz
  have hb := disk_residual_outer z hz
  have hc : ‖diskPoly z * (diskDen (center + z) - diskJ z)‖ ≤
      (1 / 3 : ℝ) * (1 / 50000) := by
    rw [norm_mul]
    exact mul_le_mul (diskPoly_outer z hz) (h.difference z hz) (norm_nonneg _) (by norm_num)
  rw [show riemannZeta (center + z) - diskPoly z * diskDen (center + z) =
    ((riemannZeta (center + z) - diskA z) + (diskA z - diskPoly z * diskJ z)) -
      diskPoly z * (diskDen (center + z) - diskJ z) by ring]
  refine (norm_sub_le _ _).trans ?_
  exact (add_le_add ((norm_add_le _ _).trans (add_le_add ha hb)) hc).trans (by norm_num)

theorem outer_of_enclosures (h : ZetaEnclosures) : OuterEstimates := by
  have hpos (z : ℂ) (hz : ‖z‖ ≤ 1 / 4) : 0 < ‖diskDen (center + z)‖ :=
    lt_of_lt_of_le (by norm_num) (diskDen_lower h z hz)
  refine ⟨fun z hz => norm_pos_iff.mp (hpos z hz), ?_⟩
  intro z hz
  have hn := norm_pos_iff.mp (hpos z hz)
  unfold diskH
  have hid : riemannZeta (center + z) / diskDen (center + z) - diskPoly z =
      (riemannZeta (center + z) - diskPoly z * diskDen (center + z)) / diskDen (center + z) := by
    rw [sub_div, mul_div_cancel_right₀ _ hn]
  rw [hid, norm_div]
  apply (div_le_iff₀ (hpos z hz)).mpr
  exact (disk_numerator h z hz).trans (by linarith only [diskDen_lower h z hz])

theorem diskBounds_of_enclosures (h : ZetaEnclosures) : DiskBounds :=
  diskBounds_of_outer (outer_of_enclosures h)

/-- Enclosures of two explicit quartics suffice. No hypothesis about the
position of a particular zero occurs in either enclosure. -/
theorem certificate_of_enclosures (hp : PrimeLimitEvaluation) (ha : AperyAtThree)
    (hz : ZetaEnclosures) (cx : CX_BKQRH) :
    (Irrational (riemannZeta 5).re ∧ Irrational (riemannZeta 7).re) ∧ CofinalChecks :=
  bkqrh_certificate hp ha (diskBounds_of_outer (outer_of_enclosures hz)) cx

end BKQ.Certificate.Strip
end
