import FDSN_ARITHMETICS.Spine.RelativeRank
import FDSN_OZDI_EQUIVALENCE_CLOSURE.PreLean.Condition

/-!
# Exact FDSN instance for the OZDI conditional-equivalence contract

The full FDSP2 Jet index is uncountable (it contains h : ℂ and
t : ℝ). It must NOT be identified bijectively with ℕ × ℕ.

Instead select a countable two-parameter slice by fixing h and t
and using the two natural derivative labels (m,l). The FDSN
relative-independence theorem restricts to this slice by
AlgebraicIndependent.comp.

The remaining CX is the substantive assertion that this selected
germ slice has exactly the rational polynomial relations of the
canonical numerical odd-zeta jet.
-/

noncomputable section

namespace FDSNOZDIFaithfulSpecialization

open NumberTheory.Frontdoor
open NumberTheory.FrontdoorSpecialisation2.Hyper
open NumberTheory.FrontdoorSpecialisation2.FDSNArithmetics

abbrev OZDIIndex := ℕ × ℕ

/-- Countable two-parameter slice of the full FDSP2 Jet family:
the shift h and scale t are fixed, while derivative labels vary. -/
def ozdiJetSlice (h₀ : ℂ) (t₀ : ℝ) (ht₀ : 0 < t₀) :
    OZDIIndex → Jet
  | (k,m) => ⟨h₀, t₀, ht₀, m, k⟩

theorem ozdiJetSlice_injective (h₀ : ℂ) (t₀ : ℝ) (ht₀ : 0 < t₀) :
    Function.Injective (ozdiJetSlice h₀ t₀ ht₀) := by
  intro i j hij
  apply Prod.ext
  · exact congrArg Jet.l hij
  · exact congrArg Jet.m hij

/-- The selected FDSN arithmetic/germ family on the countable
OZDI-indexed slice. -/
def fdsnOZDIJetSlice
    (ω : Twist) (b : ℕ) (c : ℕ → ℕ)
    (h₀ : ℂ) (t₀ : ℝ) (ht₀ : 0 < t₀) :
    OZDIIndex → Ambient ω b c :=
  fun i => jetInField ω b c (ozdiJetSlice h₀ t₀ ht₀ i)

/-- The existing full FDSN relative-independence theorem restricts
to every fixed-parameter countable Jet slice. -/
theorem fdsnOZDIJetSlice_independent
    (ω : Twist) (b : ℕ) (σ : ℝ) (c : FrontdoorCode b σ)
    (hb : 2 ≤ b) (h₀ : ℂ) (t₀ : ℝ) (ht₀ : 0 < t₀) :
    letI : IsDomain (Generated ω b c.val) :=
      generated_domain ω hb c.property
    AlgebraicIndependent (coefficientField ω b c.val)
      (fdsnOZDIJetSlice ω b c.val h₀ t₀ ht₀) := by
  letI : IsDomain (Generated ω b c.val) :=
    generated_domain ω hb c.property
  have hfull := FDSN_ARITHMETICS ω b σ c hb
  exact hfull.comp (ozdiJetSlice h₀ t₀ ht₀)
    (ozdiJetSlice_injective h₀ t₀ ht₀)

/-- Exact specialization condition for the actual FDSN endpoint,
restricted to the countable two-parameter Jet slice. -/
def actualFDSN_OZDI_FAITHFUL_SPECIALIZATION
    (ω : Twist) (b : ℕ) (σ : ℝ) (c : FrontdoorCode b σ)
    (hb : 2 ≤ b) (h₀ : ℂ) (t₀ : ℝ) (ht₀ : 0 < t₀) : Prop :=
  FDSN_OZDI_FAITHFUL_SPECIALIZATION
    (Ambient ω b c.val)
    (coefficientField ω b c.val)
    (fdsnOZDIJetSlice ω b c.val h₀ t₀ ht₀)
    OZDI.jet

/-- The requested conditional equivalence instantiated at the
actual FDSN relative-independence endpoint and a countable Jet slice. -/
theorem actualFDSN_iff_OZDI
    (ω : Twist) (b : ℕ) (σ : ℝ) (c : FrontdoorCode b σ)
    (hb : 2 ≤ b) (h₀ : ℂ) (t₀ : ℝ) (ht₀ : 0 < t₀)
    (hCX : actualFDSN_OZDI_FAITHFUL_SPECIALIZATION
      ω b σ c hb h₀ t₀ ht₀) :
    letI : IsDomain (Generated ω b c.val) :=
      generated_domain ω hb c.property
    AlgebraicIndependent (coefficientField ω b c.val)
      (fdsnOZDIJetSlice ω b c.val h₀ t₀ ht₀)
      ↔ OZDI.Statement := by
  letI : IsDomain (Generated ω b c.val) :=
    generated_domain ω hb c.property
  exact fdsnEndpoint_iff_OZDI
    (Ambient ω b c.val)
    (coefficientField ω b c.val)
    (fdsnOZDIJetSlice ω b c.val h₀ t₀ ht₀)
    OZDI.jet hCX

end FDSNOZDIFaithfulSpecialization
