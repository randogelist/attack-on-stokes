import Statements
import Lib.General.NumberTheory.ZeroSymmetry

/-!
The strip zero set is unchanged by induction of a Dirichlet character.
This comparison does not import the prime-root estimate or any GRH proof.
-/

set_option autoImplicit false

namespace RHRedPrimeRoot.FullDirichlet.Spine

/-- At a strip point the additional Euler factors are nonzero.
The case of a principal inducing character is included since s is not 1. -/
theorem changeLevel_zero_iff {M N : ℕ} [NeZero M] [NeZero N]
    (f : M ∣ N) (ψ : DirichletCharacter ℂ M)
    (s : ℂ) (h0 : 0 < s.re) (h1 : s.re < 1) :
    DirichletCharacter.LFunction (DirichletCharacter.changeLevel f ψ) s = 0 ↔
      DirichletCharacter.LFunction ψ s = 0 := by
  have hs : s ≠ 1 := by
    intro he
    rw [he, Complex.one_re] at h1
    exact lt_irrefl _ h1
  rw [DirichletCharacter.LFunction_changeLevel f ψ (Or.inr hs)]
  constructor
  · intro hz
    exact (mul_eq_zero.mp hz).resolve_right
      (prod_euler_factor_ne_zero (M := N) (s := s) ψ (ne_of_gt h0))
  · intro hz
    rw [hz, zero_mul]

/-- Every character has a primitive inducer of positive conductor. -/
theorem full_of_primitive (h : PrimitiveDirichletLZerosOnLine) :
    DirichletLZerosOnLine := by
  intro N _ χ s h0 h1 hz
  obtain ⟨M, f, ψ, hM, hp, he⟩ := exists_isPrimitive_changeLevel_eq χ
  letI : NeZero M := hM
  rw [← he] at hz
  exact h M ψ hp s h0 h1 ((changeLevel_zero_iff f ψ s h0 h1).mp hz)

theorem primitive_of_full (h : DirichletLZerosOnLine) :
    PrimitiveDirichletLZerosOnLine := by
  intro N _ χ _
  exact h N χ

end RHRedPrimeRoot.FullDirichlet.Spine
