-- QQRH excerpt with scoped dependencies and only the supporting results used here.
module

public import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
public import Mathlib.NumberTheory.LSeries.DirichletContinuation

@[expose] public section

namespace Formalism.MainNotions.GlobalTheoryTheory

open Classical in
/-- The twisted Chebyshev sum up to a real cutoff, centered at the
principal character's main term. -/
noncomputable def psi0 {N : ℕ} (χ : DirichletCharacter ℂ N) (x : ℝ) : ℂ :=
  (∑ k ∈ Finset.Icc 1 ⌊x⌋₊,
    (ArithmeticFunction.vonMangoldt k : ℂ) * χ (k : ZMod N)) -
      (if χ = 1 then (x : ℂ) else 0)

end Formalism.MainNotions.GlobalTheoryTheory
