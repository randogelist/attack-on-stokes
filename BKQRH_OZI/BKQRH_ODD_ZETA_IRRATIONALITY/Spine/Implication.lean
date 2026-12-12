import BKQRH_ODD_ZETA_IRRATIONALITY.Spine.Continuation
import BKQRH_ODD_ZETA_IRRATIONALITY.Spine.Disk

/-! The local zero argument and the two directions of the full-strip statement. -/

namespace BKQ

variable {B : ℂ → ℂ}

theorem disk_link (hp : PrimeLimitEvaluation) (hb : FromPrimePairs B) {s : ℂ}
    (hs : InDisk s) : B s = 0 ↔ blend parameter s = 0 := by
  rw [continuation_formula hp hb (disk_in_strip hs)]
  norm_num [div_eq_zero_iff]

/-- BX-05, existence and uniqueness in the disk. -/
theorem one_disk_zero (hp : PrimeLimitEvaluation) (ha : AperyAtThree)
    (hd : DiskBounds) (hb : FromPrimePairs B) : ∃! s : ℂ, InDisk s ∧ B s = 0 := by
  obtain ⟨s, ⟨hs, hz⟩, huniq⟩ :=
    disk_witness hd parameter parameter_nonneg (parameter_upper ha)
  refine ⟨s, ⟨hs, (disk_link hp hb hs).mpr hz⟩, ?_⟩
  intro t ht
  exact huniq t ⟨ht.1, (disk_link hp hb ht.1).mp ht.2⟩

/-- BX-05, the single-zero criterion. Apéry is only needed for existence. -/
theorem one_zero_iff (hp : PrimeLimitEvaluation) (hd : DiskBounds)
    (hb : FromPrimePairs B) {s : ℂ} (hs : InDisk s) (hz : B s = 0) :
    s.re = 1 / 2 ↔ AllOddIrrational :=
  (disk_zero_iff hd hs ((disk_link hp hb hs).mp hz)).trans parameter_zero_iff

/-- Only one application of the critical-line hypothesis occurs here. -/
theorem odd_of_strip (hp : PrimeLimitEvaluation) (ha : AperyAtThree)
    (hd : DiskBounds) (hb : FromPrimePairs B) (h : BKQRH B) : AllOddIrrational := by
  obtain ⟨s, ⟨hs, hz⟩, _⟩ := one_disk_zero hp ha hd hb
  exact (one_zero_iff hp hd hb hs hz).mp (h s (disk_in_strip hs) hz)

theorem zeta_zero_iff (hp : PrimeLimitEvaluation) (hb : FromPrimePairs B)
    (ho : AllOddIrrational) {s : ℂ} (hs : InStrip s) :
    B s = 0 ↔ riemannZeta s = 0 := by
  rw [continuation_formula hp hb hs, parameter_zero_iff.mpr ho, blend_zero]
  norm_num [div_eq_zero_iff]

/-- The extra RH factor enters only after all exceptions have disappeared. -/
theorem rh_of_odd (hp : PrimeLimitEvaluation) (hb : FromPrimePairs B)
    (ho : AllOddIrrational) (h : BKQRH B) : StripRH := by
  intro s hs hz
  exact h s hs ((zeta_zero_iff hp hb ho hs).mpr hz)

theorem strip_of_rh_and_odd (hp : PrimeLimitEvaluation) (hb : FromPrimePairs B)
    (hr : StripRH) (ho : AllOddIrrational) : BKQRH B := by
  intro s hs hz
  exact hr s hs ((zeta_zero_iff hp hb ho hs).mp hz)

theorem strip_iff (hp : PrimeLimitEvaluation) (ha : AperyAtThree)
    (hd : DiskBounds) (hb : FromPrimePairs B) :
    BKQRH B ↔ StripRH ∧ AllOddIrrational := by
  constructor
  · intro h
    have ho := odd_of_strip hp ha hd hb h
    exact ⟨rh_of_odd hp hb ho h, ho⟩
  · rintro ⟨hr, ho⟩
    exact strip_of_rh_and_odd hp hb hr ho

end BKQ
