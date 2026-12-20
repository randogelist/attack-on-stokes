import OZDI.Spine.Certification

namespace OZDI
open Filter
open scoped Topology

/-- Uniformly indexed certification; the index may encode rational polynomials. -/
theorem family_certification {I : Type*} (a : I → ℝ)
    (u e : I → ℕ → ℝ)
    (hu : ∀ i, Tendsto (u i) atTop (𝓝 (a i)))
    (he : ∀ i, Tendsto (e i) atTop (𝓝 0))
    (herr : ∀ i n, |u i n - a i| ≤ e i n) :
    (∀ i, a i ≠ 0) ↔ (∀ i, ∃ n, e i n < |u i n|) := by
  constructor
  · intro h i
    exact (finite_certification (a i) (u i) (e i) (hu i) (he i) (herr i)).mp (h i)
  · intro h i
    exact (finite_certification (a i) (u i) (e i) (hu i) (he i) (herr i)).mpr (h i)

/-- Explicit obstruction to a certificate if the limiting relation vanishes. -/
theorem no_certificate_of_zero (a : ℝ) (u e : ℕ → ℝ)
    (herr : ∀ n, |u n - a| ≤ e n) (ha : a = 0) :
    ∀ n, |u n| ≤ e n := by
  intro n
  simpa [ha] using herr n

end OZDI
