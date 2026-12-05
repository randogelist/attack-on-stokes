import LanglandsAssembly.AHVRPNTFixedTailBoundaryL1

set_option autoImplicit false
noncomputable section

open MeasureTheory Set

namespace LanglandsAssembly
namespace AHVRPNTFixedTailBoundaryL1Audit

open AHVRPNTSharpCutoff
open AHVRPNTFixedTailBoundaryL1

/-!
# Compact-height L1 boundary audit

The critical corrected boundary sequence is realized as an actual L1 sequence
on every compact height interval. The construction is finite-cutoff analytic
bookkeeping only; no AHVRPNT reconstruction, RH, GRH, or tail estimate is used.

The norm identity exposes exactly the localL1 quantity that occurs in
scaledBoundaryNorm, allowing the abstract Banach-Abel lemmas to receive the
arithmetic boundary sequence directly.
-/

example :
    Continuous criticalPoint :=
  criticalPoint_continuous

example (t : ℝ) :
    0 < (criticalPoint t).re :=
  criticalPoint_re_pos t

example {q : ℕ} (χ : DirichletCharacter ℂ q)
    (X : ℕ) (hX : 1 ≤ X) :
    Continuous (boundarySum χ X) :=
  BOUNDARY_SUM_CONTINUOUS χ X hX

example {q : ℕ} (χ : DirichletCharacter ℂ q)
    (T : ℝ) (X : ℕ) (hX : 1 ≤ X) :
    IntegrableOn (boundarySum χ X) (Icc (-T) T) :=
  boundarySum_integrableOn_Icc χ T X hX

example {q : ℕ} (χ : DirichletCharacter ℂ q)
    (T : ℝ) (n : ℕ) :
    ℝ →₁[volume.restrict (Icc (-T) T)] ℝ :=
  boundaryL1 χ T n

example {q : ℕ} (χ : DirichletCharacter ℂ q)
    (T : ℝ) (n : ℕ) :
    ‖boundaryL1 χ T n‖ =
      localL1 (boundarySum χ (n + 1)) T :=
  norm_boundaryL1 χ T n

example {q : ℕ} (χ : DirichletCharacter ℂ q)
    (T ε C : ℝ)
    (hscaled :
      ∀ X : ℕ, scaledBoundaryNorm χ T ε X ≤ C)
    (n : ℕ) :
    ‖boundaryL1 χ T n‖ ≤
      C * Real.rpow ((n + 2 : ℕ) : ℝ) ε :=
  boundaryL1_norm_le_of_scaled χ T ε C hscaled n

#print axioms LanglandsAssembly.AHVRPNTFixedTailBoundaryL1.criticalPoint_continuous
#print axioms LanglandsAssembly.AHVRPNTFixedTailBoundaryL1.BOUNDARY_SUM_CONTINUOUS
#print axioms LanglandsAssembly.AHVRPNTFixedTailBoundaryL1.boundarySum_integrableOn_Icc
#print axioms LanglandsAssembly.AHVRPNTFixedTailBoundaryL1.boundaryIntegrable
#print axioms LanglandsAssembly.AHVRPNTFixedTailBoundaryL1.boundaryL1
#print axioms LanglandsAssembly.AHVRPNTFixedTailBoundaryL1.norm_boundaryL1
#print axioms LanglandsAssembly.AHVRPNTFixedTailBoundaryL1.boundaryL1_norm_le_of_scaled

end AHVRPNTFixedTailBoundaryL1Audit
end LanglandsAssembly
