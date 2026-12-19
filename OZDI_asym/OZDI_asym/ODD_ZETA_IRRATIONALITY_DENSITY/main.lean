import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.Spine.Counting
import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.Spine.Limits

/-!
For j ≥ 1 the centered value is ζ(2j + 3) − 1. The height obstruction and
finite count are unconditional. Both limit statements require a sequence of
nonzero integer polynomials missing only o(N) of the rational sites.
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

#print axioms OZDIAsym.OddDensity.centered_eq
#print axioms ODD_ZETA_HEIGHT_OBSTRUCTION
#print axioms ODD_ZETA_IRRATIONALITY_FINITE
#print axioms ODD_ZETA_IRRATIONALITY_DENSITY
#print axioms ODD_ZETA_IRRATIONALITY_DENSITY_ONE

end Secondgen.Admission

end
