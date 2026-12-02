import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.NumberTheory.DirichletCharacter.Basic

/-! The twisted von Mangoldt coefficient is supported on prime powers. -/

noncomputable section
namespace AHVR.PrimeReconstruction

def twistCoeff {q : ℕ} (χ : DirichletCharacter ℂ q) (n : ℕ) : ℂ :=
  χ (n : ZMod q) * (ArithmeticFunction.vonMangoldt n : ℂ)

theorem twistCoeff_zero {q : ℕ} (χ : DirichletCharacter ℂ q) :
    twistCoeff χ 0 = 0 := by simp [twistCoeff]

theorem twistCoeff_eq_zero_of_not_isPrimePow {q n : ℕ} (χ : DirichletCharacter ℂ q)
    (hn : ¬ IsPrimePow n) : twistCoeff χ n = 0 := by
  simp [twistCoeff, ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hn]

end AHVR.PrimeReconstruction
