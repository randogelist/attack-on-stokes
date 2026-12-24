import PCD.Q3Convergence
import PCD.Q12Convergence
import PCD.Q12Methodology

namespace PCD

noncomputable section

open Filter Convergence
open scoped Topology

/-- Unified integer-q interface. Certified domain: q=1,2,3 and d=3,...,11. -/
def pSquareFamily (d q : ℕ) : ℝ :=
  if q = 3 then pSquare d else pSquare12 d q

/-- Matching lower sequence on each certified q branch. -/
def q123TaylorLower (d q : ℕ) : ℕ → ℝ :=
  if q = 3 then q3TaylorLower d else q12TaylorLower d q

/-- Matching upper sequence on each certified q branch. -/
def q123TaylorUpper (d q : ℕ) : ℕ → ℝ :=
  if q = 3 then q3TaylorUpper d else q12TaylorUpper d q

theorem pSquareFamily_q1 (d : ℕ) :
    pSquareFamily d 1 = pSquare12 d 1 := by
  simp [pSquareFamily]

theorem pSquareFamily_q2 (d : ℕ) :
    pSquareFamily d 2 = pSquare12 d 2 := by
  simp [pSquareFamily]

/-- The original q=3 analytic object is preserved exactly. -/
theorem pSquareFamily_q3 (d : ℕ) :
    pSquareFamily d 3 = pSquare d := by
  simp [pSquareFamily]

/-- All three branches have enclosing Taylor sequences converging to their model. -/
theorem Q123_MODEL_CONVERGENT_ENCLOSURES
    (d q : ℕ) (hd3 : 3 ≤ d) (hd11 : d ≤ 11)
    (hq1 : 1 ≤ q) (hq3 : q ≤ 3) :
    (∀ n, q123TaylorLower d q n ≤ pSquareFamily d q ∧
      pSquareFamily d q ≤ q123TaylorUpper d q n) ∧
    Tendsto (q123TaylorLower d q) atTop (𝓝 (pSquareFamily d q)) ∧
    Tendsto (q123TaylorUpper d q) atTop (𝓝 (pSquareFamily d q)) ∧
    Tendsto (fun n => q123TaylorUpper d q n - q123TaylorLower d q n)
      atTop (𝓝 0) := by
  by_cases hq : q = 3
  · subst q
    simpa [pSquareFamily, q123TaylorLower, q123TaylorUpper] using
      Q3_MODEL_CONVERGENT_ENCLOSURES d hd3 hd11
  · have hq2 : q ≤ 2 := by omega
    simpa [pSquareFamily, q123TaylorLower, q123TaylorUpper, hq] using
      Q12_MODEL_CONVERGENT_ENCLOSURES d q hd3 hd11 hq1 hq2

end
end PCD
