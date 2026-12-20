import Mathlib

namespace OZDI
open Filter
open scoped Topology

theorem finite_certification (a : ℝ) (u e : ℕ → ℝ)
    (hu : Tendsto u atTop (𝓝 a))
    (he : Tendsto e atTop (𝓝 0))
    (herr : ∀ n, |u n - a| ≤ e n) :
    a ≠ 0 ↔ ∃ n, e n < |u n| := by
  constructor
  · intro ha
    have hpos : 0 < |a| := abs_pos.mpr ha
    have hv : Tendsto (fun n => |u n| - e n) atTop (𝓝 (|a| - 0)) :=
      hu.abs.sub he
    have hev : ∀ᶠ n in atTop, 0 < |u n| - e n :=
      hv.eventually (Ioi_mem_nhds (by simpa using hpos))
    obtain ⟨n, hn⟩ := hev.exists
    exact ⟨n, sub_pos.mp hn⟩
  · rintro ⟨n, hn⟩ hzero
    have h := herr n
    rw [hzero, sub_zero] at h
    exact (not_lt_of_ge h) hn

end OZDI
