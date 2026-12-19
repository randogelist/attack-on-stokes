import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.Spine.Covers
import OZDI_asym.LogarithmicDensity.Hoffman
import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.Spine.Limits

/-!
For j ≥ 1 the centered value is ζ(2j + 3) − 1. The height obstruction and
finite count are unconditional. The cover criterion is an equivalence for the
actual odd zeta values. The last two theorems take the Hoffman independence
statement as an explicit input on Lean 4.33.
-/

noncomputable section

namespace Secondgen.Admission

open Filter OZDIAsym.OddDensity
open scoped Topology

/-- No degree restriction. The real exponent also treats the empty root set. -/
theorem ODD_ZETA_HEIGHT_OBSTRUCTION (P : Polynomial ℤ) (hp : P ≠ 0) (J : Finset ℕ)
    (hj : ∀ j ∈ J, 1 ≤ j) (hr : ∀ j ∈ J, P.eval₂ (Int.castRingHom ℝ) (centered j) = 0) :
    (2 : ℝ) ^ ((J.card : ℝ) ^ 2 + 4 * (J.card : ℝ) - 1) < height P := by
  rw [power_ratio]
  exact height_lower P hp J hj hr

/-- The finite inequality counts all rational sites missed by the given polynomial. -/
theorem ODD_ZETA_IRRATIONALITY_FINITE (P : Polynomial ℤ) (hp : P ≠ 0) (N : ℕ) :
    (N : ℝ) + 2 < (irrCount N : ℝ) + (missed P N : ℝ) + Real.sqrt (logHeight P + 5) :=
  finite_count P hp N

/-- Lower natural density for a cover with finite real upper limit of normalized log height. -/
theorem ODD_ZETA_IRRATIONALITY_DENSITY (P : ℕ → Polynomial ℤ) (hp : ∀ n, P n ≠ 0)
    (hE : Tendsto (fun n => (missed (P n) n : ℝ) / n) atTop (𝓝 0))
    (hB : IsBoundedUnder (· ≤ ·) atTop (fun n => logHeight (P n) / (n : ℝ) ^ 2)) :
    1 - Real.sqrt (limsup (fun n => logHeight (P n) / (n : ℝ) ^ 2) atTop) ≤
      liminf (fun n => (irrCount n : ℝ) / n) atTop :=
  density_transfer (fun n => logHeight (P n)) irrCount (fun n => missed (P n) n)
    irrCount_le hE (prefix_bound P hp) hB

/-- Subquadratic logarithmic height and sublinear misses imply natural density one. -/
theorem ODD_ZETA_IRRATIONALITY_DENSITY_ONE (P : ℕ → Polynomial ℤ) (hp : ∀ n, P n ≠ 0)
    (hE : Tendsto (fun n => (missed (P n) n : ℝ) / n) atTop (𝓝 0))
    (hB : Tendsto (fun n => logHeight (P n) / (n : ℝ) ^ 2) atTop (𝓝 0)) :
    Tendsto (fun n => (irrCount n : ℝ) / n) atTop (𝓝 1) :=
  density_one (fun n => logHeight (P n)) irrCount (fun n => missed (P n) n)
    irrCount_le hE (prefix_bound P hp) hB

/-- The arithmetic cover hypothesis has precisely the strength of the requested limit. -/
theorem ODD_ZETA_IRRATIONALITY_DENSITY_ONE_IFF_COVERS :
    Tendsto (fun n => (oddIrrCount n : ℝ) / n) atTop (𝓝 1) ↔ HasSmallCovers := by
  simp only [odd_count_eq]
  constructor
  · exact covers_of_density_one
  · rintro ⟨P, hp, hE, hB⟩
    exact ODD_ZETA_IRRATIONALITY_DENSITY_ONE P hp hE hB

/-- The hypothesis here is the precise type of the upstream independence theorem. -/
theorem ODD_ZETA_IRRATIONALITY_COUNT_of_hoffman
    (h : OZDIAsym.HoffmanDensity.PiOddIndependent) (N : ℕ) :
    oddIrrCount N = N :=
  count_full (OZDIAsym.HoffmanDensity.site h) N

theorem ODD_ZETA_IRRATIONALITY_DENSITY_ONE_of_hoffman
    (h : OZDIAsym.HoffmanDensity.PiOddIndependent) :
    Tendsto (fun N => (oddIrrCount N : ℝ) / N) atTop (𝓝 1) :=
  density_of_count_full (ODD_ZETA_IRRATIONALITY_COUNT_of_hoffman h)

#print axioms OZDIAsym.OddDensity.centered_eq
#print axioms ODD_ZETA_HEIGHT_OBSTRUCTION
#print axioms ODD_ZETA_IRRATIONALITY_FINITE
#print axioms ODD_ZETA_IRRATIONALITY_DENSITY
#print axioms ODD_ZETA_IRRATIONALITY_DENSITY_ONE
#print axioms OZDIAsym.OddDensity.odd_count_eq
#print axioms ODD_ZETA_IRRATIONALITY_DENSITY_ONE_IFF_COVERS
#print axioms ODD_ZETA_IRRATIONALITY_COUNT_of_hoffman
#print axioms ODD_ZETA_IRRATIONALITY_DENSITY_ONE_of_hoffman

end Secondgen.Admission

end
