import TheEndOfRH.GL2AdjointMismatch.Spine.Hecke

/-!
# Disagreement of absolute GL₂ Hecke eigenvalues

Companion to Ramanujans_package/GL2_Adjoint_Mismatch_2_9_B-TIER.txt.

The input consists of the normalized Rankin–Selberg diagonal laws for
two inequivalent cuspidal GL₃ adjoints and two cuspidal normalized GL₅
fourth powers. The analytic identification and those laws remain explicit
obligations. There is no GrandRH hypothesis or temperedness bound.
-/

set_option autoImplicit false

namespace GL2Mismatch

open Filter
open scoped Topology

universe u

/-- The degree-one harmonic window bound and the lower Dirichlet density
bound for all good places, for the same two cuspidal Hecke systems. -/
theorem GL2_ADJOINT_MISMATCH_TWO_NINTHS
    {K : Type u} [Field K] [NumberField K] (D : Pair K)
    (rs : D.RankinSelbergInputs) :
    (2 : ℝ) / 9 ≤ liminf D.windowMass atTop ∧
    (2 : ℝ) / 9 ≤ liminf D.dirichletMass (𝓝[>] (1 : ℝ)) :=
  ⟨D.window_bound rs.windows, D.dirichlet_bound rs.dirichlet⟩

end GL2Mismatch
