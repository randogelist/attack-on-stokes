import LanglandsAssembly.AHVRPNTSharpCutoffClosure

set_option autoImplicit false
noncomputable section

namespace LanglandsAssembly
namespace AHVRPNTOnlyGRHCore

open AHVRPNTSharpCutoff
open PoissonLelong

/--
The analytic core needed to pass from literal AHVRPNT reconstruction to
right-half-plane zero exclusion.  No PLSI harness is stored here.
-/
structure GRHAnalyticClosure where
  duality :
    ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
      χ.IsPrimitive →
      ∀ T : ℝ, 0 < T → LocalDualityProvider χ T
  movingAbel :
    ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
      χ.IsPrimitive → MovingAbelControl χ
  fixedTail :
    ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
      χ.IsPrimitive → FixedAbscissaTailControl χ
  harmonicLift :
    ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
      χ.IsPrimitive → HarmonicAnalyticLift χ
  anchor :
    ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
      χ.IsPrimitive → completion χ 2 ≠ 0

/--
The standard completed-L interface needed after right-zero exclusion.
This is intentionally much smaller than a Poisson--Lelong Dirichlet harness.
-/
structure PrimitiveCompletionBridge : Prop where
  zero_readout :
    ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
      χ.IsPrimitive →
      ∀ ρ : ℂ, 0 < ρ.re → ρ.re < 1 →
        DirichletCharacter.LFunction χ ρ = 0 →
        completion χ ρ = 0
  reflected_zero :
    ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
      χ.IsPrimitive →
      ∀ ρ : ℂ, completion χ ρ = 0 →
        completion χ⁻¹ (1 - ρ) = 0

/--
Character-level AHVRPNT to right-half-plane zero exclusion.
No PLSI normalization or spectral-conservation object occurs in this theorem.
-/
theorem AHVRPNT_CHARACTER_TO_RIGHT_ZERO_EXCLUSION
    {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive)
    (A : GRHAnalyticClosure)
    (h : SharpReconstruction χ) :
    ∀ s : ℂ, (1 / 2 : ℝ) < s.re → completion χ s ≠ 0 := by
  have hL1 := AHVRPNT_TO_LOCAL_L1_BOUNDEDNESS χ h (A.duality q χ hχ)
  have hsub :=
    MOVING_ABSCISSA_CANCELLATION_TRANSFER χ (A.movingAbel q χ hχ) hL1
  have hCauchy :=
    SUBPOLYNOMIAL_SUM_TO_FIXED_ABSCISSA_CAUCHY
      χ (A.fixedTail q χ hχ) hsub
  obtain ⟨H⟩ := (A.harmonicLift q χ hχ) hCauchy
  exact
    HARMONIC_EXTENSION_TO_ZERO_EXCLUSION
      (completion χ) H.extension
      (completion_differentiable χ)
      (A.anchor q χ hχ)
      H.analytic H.euler_identity

/-- Family-wide right-half-plane zero exclusion from the sole AHVRPNT axiom. -/
theorem AHVRPNT_AXIOM_TO_RIGHT_ZERO_EXCLUSION
    (A : GRHAnalyticClosure) :
    ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
      χ.IsPrimitive →
      ∀ s : ℂ, (1 / 2 : ℝ) < s.re → completion χ s ≠ 0 := by
  intro q _ χ hχ
  exact AHVRPNT_CHARACTER_TO_RIGHT_ZERO_EXCLUSION
    χ hχ A (ahvrpntUnconditional q χ hχ)

/--
Right-half-plane exclusion for every primitive character plus the standard
completion zero readout/reflection gives primitive Dirichlet GRH.
-/
theorem RIGHT_ZERO_EXCLUSION_TO_PRIMITIVE_DIRICHLET_GRH
    (B : PrimitiveCompletionBridge)
    (hR :
      ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
        χ.IsPrimitive →
        ∀ s : ℂ, (1 / 2 : ℝ) < s.re → completion χ s ≠ 0) :
    PrimitiveDirichletGRH := by
  intro q _ χ hχ ρ h0 h1 hz
  have hc := B.zero_readout q χ hχ ρ h0 h1 hz
  rcases lt_trichotomy ρ.re (1 / 2 : ℝ) with hleft | hline | hright
  · have href := B.reflected_zero q χ hχ ρ hc
    have hInv : (χ⁻¹).IsPrimitive := by
      rw [DirichletCharacter.isPrimitive_def, DirichletCharacter.conductor_inv]
      exact (DirichletCharacter.isPrimitive_def χ).mp hχ
    have hre : (1 / 2 : ℝ) < (1 - ρ).re := by
      simp only [Complex.sub_re, Complex.one_re]
      linarith
    exact False.elim (hR q χ⁻¹ hInv (1 - ρ) hre href)
  · exact hline
  · exact False.elim (hR q χ hχ ρ hright hc)

/--
The reduced AHVRPNT-only GRH target.  Its only nonstandard arithmetic root is
`ahvrpntUnconditional`; the remaining inputs are construction targets.
-/
theorem AHVRPNT_AXIOM_TO_PRIMITIVE_DIRICHLET_GRH_CORE
    (A : GRHAnalyticClosure)
    (B : PrimitiveCompletionBridge) :
    PrimitiveDirichletGRH :=
  RIGHT_ZERO_EXCLUSION_TO_PRIMITIVE_DIRICHLET_GRH B
    (AHVRPNT_AXIOM_TO_RIGHT_ZERO_EXCLUSION A)

#print axioms AHVRPNT_CHARACTER_TO_RIGHT_ZERO_EXCLUSION
#print axioms AHVRPNT_AXIOM_TO_RIGHT_ZERO_EXCLUSION
#print axioms RIGHT_ZERO_EXCLUSION_TO_PRIMITIVE_DIRICHLET_GRH
#print axioms AHVRPNT_AXIOM_TO_PRIMITIVE_DIRICHLET_GRH_CORE

end AHVRPNTOnlyGRHCore
end LanglandsAssembly
