import OddZetaConditional.Donors.SharpAHVRPNT

/-!
Stage 1 native edge cut for the ζ(3) denominator branch.

The arithmetic definitions below are copied from AHVRPrimeMellin and
AHVRPrimeBoundary at AHVRPNT@03d04eadf1a3f54943ee2020a54492f552deaab7.
The existing literal sharp donor supplies the identical twistCoeff definition.

The single axiom is the principal specialization of the historical
full-AHVR-to-RawCharacterEstimate endpoint, under the user-selected standing
full AHVR input. It is an explicit native project input, not a consequence
claimed here from weak sharp AHVRPNT. No LCM or irrationality bridge is admitted.

Status: prepared source. No native compiler result for this module.
-/

set_option autoImplicit false
noncomputable section
open scoped BigOperators

namespace AttackOnZeta.Zeta3Framework.NativeArithmetic

def principalIndicator (q : ℕ) : ℂ := if q = 1 then 1 else 0

def psiSum {q : ℕ} (χ : DirichletCharacter ℂ q) (t : ℝ) : ℂ :=
  ∑ n ∈ Finset.Icc 0 ⌊t⌋₊,
    LanglandsAssembly.AHVRPNTSharpCutoff.twistCoeff χ n

def psiError {q : ℕ} (χ : DirichletCharacter ℂ q) (t : ℝ) : ℂ :=
  psiSum χ t - principalIndicator q * (t : ℂ)

def RawCharacterEstimate {q : ℕ}
    (χ : DirichletCharacter ℂ q) : Prop :=
  ∃ L C : ℝ, 0 ≤ L ∧ 0 ≤ C ∧
    ∀ t ∈ Set.Ioi (1 : ℝ),
      ‖psiError χ t‖ ≤
        C * (L + Real.log t)^2 * t^(1 / 2 : ℝ)

/-- Authorized native-provider cut: principal raw arithmetic output of the
full AHVR framework. Its arithmetic receiving bridges are proved separately. -/
axiom principalRawCharacterEstimate :
  RawCharacterEstimate (1 : DirichletCharacter ℂ 1)

end AttackOnZeta.Zeta3Framework.NativeArithmetic
