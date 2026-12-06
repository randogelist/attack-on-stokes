import OddZetaConditional.Zeta3Native.ATier

/-!
# Stable native import link for zeta three

This is the package-level Lean equivalent of a symbolic link. Downstream code
imports `OddZetaConditional.NativeImports.Zeta3` and depends only on stable
provider and theorem names, not on the internal Beukers/AHVR proof-spine layout.

Every theorem below delegates directly to the strict parameterized A-Tier root.
No closed soft-A endpoint or standing project axiom is selected here.
-/

set_option autoImplicit false
noncomputable section

namespace NumberTheory.NativeImports

abbrev Zeta3Value : ℝ :=
  Zeta3Native.zetaThree

abbrev Zeta3RawProvider : Prop :=
  Zeta3Native.ATier.RawProvider

abbrev Zeta3SharpProvider : Prop :=
  Zeta3Native.ATier.SharpProvider

abbrev Zeta3Provider : Type :=
  Zeta3Native.ATier.Provider

/-- Stable type-level interface for theorem-backed provider links. -/
abbrev ZETA3_INTERFACE : Type :=
  Zeta3Provider

/-- Stable package specification; the provider remains an explicit argument. -/
abbrev ZETA3_SPEC : Prop :=
  ∀ provider : ZETA3_INTERFACE, Irrational Zeta3Value

/-- Stable project link from a proved raw provider. -/
def ZETA3_PROVIDER_FROM_RAW (proof : Zeta3RawProvider) : Zeta3Provider :=
  Zeta3Native.ATier.providerOfRaw proof

/-- Stable project link from a proved sharp provider. -/
def ZETA3_PROVIDER_FROM_SHARP (proof : Zeta3SharpProvider) : Zeta3Provider :=
  Zeta3Native.ATier.providerOfSharp proof

/-- Direct stable raw-route endpoint. -/
theorem ZETA3_FROM_RAW (proof : Zeta3RawProvider) :
    Irrational Zeta3Value :=
  Zeta3Native.ATier.irrational_of_rawProvider proof

/-- Direct stable sharp-route endpoint. -/
theorem ZETA3_FROM_SHARP (proof : Zeta3SharpProvider) :
    Irrational Zeta3Value :=
  Zeta3Native.ATier.irrational_of_sharpProvider proof

/-- Stable strict A-Tier package root. -/
theorem ZETA3 (provider : Zeta3Provider) :
    Irrational Zeta3Value :=
  Zeta3Native.ATier.ZETA3_IRRATIONAL provider

/-- Stable proof object for the complete parameterized package specification. -/
theorem ZETA3_EVIDENCE : ZETA3_SPEC :=
  ZETA3

/-- Stable strict endpoint for the real part of `riemannZeta 3`. -/
theorem ZETA3_RIEMANN_REALPART (provider : Zeta3Provider) :
    Irrational (riemannZeta (3 : ℂ)).re :=
  Zeta3Native.ATier.ZETA3_RIEMANN_REALPART provider

/-- Stable strict endpoint excluding rational embeddings into the complex value. -/
theorem ZETA3_RIEMANN_NO_RATIONAL (provider : Zeta3Provider) :
    ¬ ∃ q : ℚ, (q : ℂ) = riemannZeta (3 : ℂ) :=
  Zeta3Native.ATier.ZETA3_RIEMANN_NO_RATIONAL provider

end NumberTheory.NativeImports
