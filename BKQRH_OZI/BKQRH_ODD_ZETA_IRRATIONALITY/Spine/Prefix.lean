import BKQRH_ODD_ZETA_IRRATIONALITY.Spine.PrefixMass
import BKQRH_ODD_ZETA_IRRATIONALITY.Spine.Motion
import BKQRH_ODD_ZETA_IRRATIONALITY.Spine.Implication

/-!
The certificate uses an enclosure of the real part of an actual zero
of the prime continuation. A generic enclosure of the analytic functions
on the disk alone does not furnish such a measurement.
-/

namespace BKQ

/-- Two disjoint ranges for the real part, with a gap at 2 · 4^(-K). -/
theorem prefix_gap (K : ℕ) {s : ℂ} (hd : DiskBounds)
    (hs : InDisk s) (hz : blend parameter s = 0) :
    (OddPrefix K → s.re - 1 / 2 ≤ 200 / 111 * (1 / 4 : ℝ)^K) ∧
    (¬ OddPrefix K → 400 / 189 * (1 / 4 : ℝ)^K ≤ s.re - 1 / 2) := by
  obtain ⟨hl, hu⟩ := disk_offset hd parameter_nonneg hs hz
  constructor
  · intro h
    linarith only [hu, prefix_parameter_le h]
  · intro h
    linarith only [hl, missing_parameter_ge h]

/-- At absolute error at most 4^(-K)/9, equality with the threshold is
impossible. Either strict comparison decides the corresponding alternative. -/
theorem measured_prefix (K : ℕ) {s : ℂ} (hd : DiskBounds)
    (hs : InDisk s) (hz : blend parameter s = 0)
    {r : ℝ} (hr : |r - s.re| ≤ (1 / 4 : ℝ)^K / 9) :
    (OddPrefix K ↔ r - 1 / 2 < 2 * (1 / 4 : ℝ)^K) ∧
    (¬ OddPrefix K ↔ 2 * (1 / 4 : ℝ)^K < r - 1 / 2) := by
  obtain ⟨hl, hu⟩ := abs_le.mp hr
  obtain ⟨hyes, hno⟩ := prefix_gap K hd hs hz
  have hp : 0 < (1 / 4 : ℝ)^K := by positivity
  have hy : OddPrefix K → r - 1 / 2 < 2 * (1 / 4 : ℝ)^K := by
    intro h
    linarith only [hp, hu, hyes h]
  have hn : ¬ OddPrefix K → 2 * (1 / 4 : ℝ)^K < r - 1 / 2 := by
    intro h
    linarith only [hp, hl, hno h]
  refine ⟨⟨hy, ?_⟩, ⟨hn, ?_⟩⟩
  · intro ht
    by_contra h
    exact (not_lt.mpr (hn h).le) ht
  · intro ht h
    exact (not_lt.mpr (hy h).le) ht

end BKQ
