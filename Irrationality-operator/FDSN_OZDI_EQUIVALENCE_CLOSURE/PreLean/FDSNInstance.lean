import FDSN_ARITHMETICS.Spine.RelativeRank
import FDSN_OZDI_EQUIVALENCE_CLOSURE.PreLean.Condition

/-!
# Exact FDSP2 instance and specialization audit

The full FDSP2 Jet index contains h : ℂ, t : ℝ, m : ℕ, l : ℕ.
The natural OZDI-shaped slice is:
  h = 2*k+3, m = derivative order, l = 0,
with one fixed positive t.

This is only an index-compatible slice. Its germ is still a
deformed Dirichlet series with coefficients
  coeff(b,c,n) * (t/n^2)^TaylorOrder,
not the ordinary Riemann zeta derivative. The remaining
faithful-specialization condition must account for this deformation.
-/

noncomputable section

namespace FDSNOZDIFaithfulSpecialization

open NumberTheory.Frontdoor
open NumberTheory.FrontdoorSpecialisation2.Hyper
open NumberTheory.FrontdoorSpecialisation2.FDSNArithmetics

abbrev OZDIIndex := ℕ × ℕ

/-- Natural odd-zeta indexing: k selects the odd argument 2k+3,
and m selects the zeta derivative order. -/
def ozdiJetSlice (t₀ : ℝ) (ht₀ : 0 < t₀) :
    OZDIIndex → Jet
  | (k,m) => ⟨(2 * (k : ℕ) + 3 : ℕ), t₀, ht₀, m, 0⟩

theorem ozdiJetSlice_injective (t₀ : ℝ) (ht₀ : 0 < t₀) :
    Function.Injective (ozdiJetSlice t₀ ht₀) := by
  intro i j hij
  apply Prod.ext
  · have hh := congrArg Jet.h hij
    exact_mod_cast (by
      simpa [ozdiJetSlice] using hh)
  · exact congrArg Jet.m hij

/-- The selected FDSP2 family in the ambient fraction field. -/
def fdsnOZDIJetSlice
    (ω : Twist) (b : ℕ) (c : ℕ → ℕ)
    (t₀ : ℝ) (ht₀ : 0 < t₀) :
    OZDIIndex → Ambient ω b c :=
  fun i => jetInField ω b c (ozdiJetSlice t₀ ht₀ i)

/-- The existing full FDSN relative-independence theorem restricts
to this countable odd-shift / derivative-order slice. -/
theorem fdsnOZDIJetSlice_independent
    (ω : Twist) (b : ℕ) (σ : ℝ) (c : FrontdoorCode b σ)
    (hb : 2 ≤ b) (t₀ : ℝ) (ht₀ : 0 < t₀) :
    letI : IsDomain (Generated ω b c.val) :=
      generated_domain ω hb c.property
    AlgebraicIndependent (coefficientField ω b c.val)
      (fdsnOZDIJetSlice ω b c.val t₀ ht₀) := by
  letI : IsDomain (Generated ω b c.val) :=
    generated_domain ω hb c.property
  have hfull := FDSN_ARITHMETICS ω b σ c hb
  exact hfull.comp (ozdiJetSlice t₀ ht₀)
    (ozdiJetSlice_injective t₀ ht₀)

/-- Exact specialization condition for this actual FDSN slice.
It includes relation reflection against the canonical numerical
odd-zeta tuple. The condition is not established by FDSP2's
germ-independence theorem alone. -/
def actualFDSN_OZDI_FAITHFUL_SPECIALIZATION
    (ω : Twist) (b : ℕ) (σ : ℝ) (c : FrontdoorCode b σ)
    (hb : 2 ≤ b) (t₀ : ℝ) (ht₀ : 0 < t₀) : Prop :=
  FDSN_OZDI_FAITHFUL_SPECIALIZATION
    (Ambient ω b c.val)
    (coefficientField ω b c.val)
    (fdsnOZDIJetSlice ω b c.val t₀ ht₀)
    OZDI.jet

/-- Under the explicit faithful-specialization CX, the actual
FDSN relative endpoint on this slice is equivalent to numerical OZDI. -/
theorem actualFDSN_iff_OZDI
    (ω : Twist) (b : ℕ) (σ : ℝ) (c : FrontdoorCode b σ)
    (hb : 2 ≤ b) (t₀ : ℝ) (ht₀ : 0 < t₀)
    (hCX : actualFDSN_OZDI_FAITHFUL_SPECIALIZATION
      ω b σ c hb t₀ ht₀) :
    letI : IsDomain (Generated ω b c.val) :=
      generated_domain ω hb c.property
    AlgebraicIndependent (coefficientField ω b c.val)
      (fdsnOZDIJetSlice ω b c.val t₀ ht₀)
      ↔ OZDI.Statement := by
  letI : IsDomain (Generated ω b c.val) :=
    generated_domain ω hb c.property
  exact fdsnEndpoint_iff_OZDI
    (Ambient ω b c.val)
    (coefficientField ω b c.val)
    (fdsnOZDIJetSlice ω b c.val t₀ ht₀)
    OZDI.jet hCX

end FDSNOZDIFaithfulSpecialization
