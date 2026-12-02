import Mathlib.NumberTheory.DirichletCharacter.Basic
import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma

noncomputable section

namespace AHVR.PrimeReconstruction

def completionCorrection {q : ℕ} (χ : DirichletCharacter ℂ q) (s : ℂ) : ℂ := by
  classical
  let parity : ℂ := if χ.Even then 0 else 1
  exact (if q = 1 then s⁻¹ else 0) +
    (Real.log ((q : ℝ) / Real.pi) : ℂ) / 2 +
    Complex.digamma ((s + parity) / 2) / 2

end AHVR.PrimeReconstruction
