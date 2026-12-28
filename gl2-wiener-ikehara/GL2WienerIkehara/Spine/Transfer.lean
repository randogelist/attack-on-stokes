import GL2WienerIkehara.Spine.Cutoff
import GL2WienerIkehara.Spine.Extension

/-! BX04b. Use the version of Wiener–Ikehara that proves its own Chebyshev bound. -/

set_option autoImplicit false

namespace GL2WienerIkehara
open GL2Improvement.Boundary Filter
open scoped Topology

/-- Continuity of the remainder suffices. The residue can be any real number. -/
theorem of_continuous_remainder {c : ℕ → ℝ} {H G : ℂ → ℂ} {m : ℝ}
    (hc : ∀ n, 0 ≤ c n) (hexp : Expansion c H)
    (hG : ContinuousOn G {s : ℂ | 1 ≤ s.re})
    (heq : Set.EqOn G (fun s => H s - (m : ℂ) / (s - 1)) {s : ℂ | 1 < s.re}) :
    Tendsto (partialMean c) atTop (𝓝 m) := by
  have he : Set.EqOn G (fun s => LSeries (coeff c) s - (m : ℂ) / (s - 1))
      {s : ℂ | 1 < s.re} := by
    intro s hs
    change G s = LSeries (coeff c) s - (m : ℂ) / (s - 1)
    rw [(hasSum_shifted hexp (s := s) hs).LSeries_eq]
    exact heq hs
  apply transfer
  exact WienerIkeharaTheorem'' (f := shifted c) (A := m) (G := G)
    (shifted_nonneg hc) (summable_nterm hexp) hG he

/-- The proof uses the right-hand germs. The assigned edge values of H are free. -/
theorem of_pole_germs {c : ℕ → ℝ} {H : ℂ → ℂ} {m : ℝ}
    (hc : ∀ n, 0 ≤ c n) (hexp : Expansion c H) (h0 : PoleAt H 0 m)
    (ht : ∀ t : ℝ, t ≠ 0 → PoleAt H t 0) :
    Tendsto (partialMean c) atTop (𝓝 m) := by
  obtain ⟨G, hG, heq⟩ := extend_remainder (continuous_expansion hexp) h0 ht
  exact of_continuous_remainder hc hexp hG heq

end GL2WienerIkehara
