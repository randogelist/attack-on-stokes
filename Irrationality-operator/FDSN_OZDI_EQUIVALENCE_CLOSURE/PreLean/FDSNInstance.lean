import FDSN_ARITHMETICS.Spine.RelativeRank
import FDSN_OZDI_EQUIVALENCE_CLOSURE.PreLean.Condition

/-!
# Exact FDSP2 germ instance for the OZDI-shaped slice

The full FDSP2 Jet index contains h : ℂ, t : ℝ, m : ℕ, l : ℕ.
The natural OZDI-shaped slice is:
  h = 2*k+3, m = derivative order, l = 0,
with one fixed positive t.

This is an index-compatible slice, not an equality with zeta.
Its Dirichlet coefficients retain the deformation factor
A(t/n^2). The point-specialization CX must remove or faithfully
control that deformation and the exceptional-zero problem.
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
  have hk : 2 * i.1 + 3 = 2 * j.1 + 3 := by
    exact_mod_cast congrArg Jet.h hij
  apply Prod.ext
  · omega
  · exact congrArg Jet.m hij

/-- The selected FDSP2 family as right-half-plane analytic germs. -/
def fdsnOZDIJetSlice
    (ω : Twist) (b : ℕ) (c : ℕ → ℕ)
    (t₀ : ℝ) (ht₀ : 0 < t₀) :
    OZDIIndex → RightGerm :=
  fun i => jetGerm ω b c (ozdiJetSlice t₀ ht₀ i)

/-- FDSP2/FDSN proves complex algebraic independence of the full
germ family. Restricting its index to the odd-shift slice preserves
algebraic independence. -/
theorem fdsnOZDIJetSlice_independent_complex
    (ω : Twist) (b : ℕ) (σ : ℝ) (c : FrontdoorCode b σ)
    (hb : 2 ≤ b) (t₀ : ℝ) (ht₀ : 0 < t₀) :
    AlgebraicIndependent ℂ (fdsnOZDIJetSlice ω b c.val t₀ ht₀) := by
  have hfull : AlgebraicIndependent ℂ (family ω b c.val) :=
    FDSN_ARITHMETICS_GERMS ω b σ c hb
  have hinj : Function.Injective
      (fun i : OZDIIndex => Sum.inl (ozdiJetSlice t₀ ht₀ i)) := by
    intro i j hij
    exact ozdiJetSlice_injective t₀ ht₀ (Sum.inl.inj hij)
  have hs := hfull.comp
    (fun i : OZDIIndex => Sum.inl (ozdiJetSlice t₀ ht₀ i)) hinj
  simpa [fdsnOZDIJetSlice, family] using hs

/-- The actual FDSP2 slice is therefore algebraically independent
over ℚ as a family of germs. -/
theorem fdsnOZDIJetSlice_independent_rational
    (ω : Twist) (b : ℕ) (σ : ℝ) (c : FrontdoorCode b σ)
    (hb : 2 ≤ b) (t₀ : ℝ) (ht₀ : 0 < t₀) :
    AlgebraicIndependent ℚ (fdsnOZDIJetSlice ω b c.val t₀ ht₀) := by
  exact AlgebraicIndependent.restrictScalars
    (RingHom.injective (algebraMap ℚ ℂ))
    (fdsnOZDIJetSlice_independent_complex ω b σ c hb t₀ ht₀)

/-- Exact point-specialization condition for the actual FDSP2 germ
slice. This is not implied by germ independence alone. -/
def actualFDSN_OZDI_FAITHFUL_SPECIALIZATION
    (ω : Twist) (b : ℕ) (σ : ℝ) (c : FrontdoorCode b σ)
    (hb : 2 ≤ b) (t₀ : ℝ) (ht₀ : 0 < t₀) : Prop :=
  FDSN_OZDI_FAITHFUL_SPECIALIZATION
    RightGerm
    (fdsnOZDIJetSlice ω b c.val t₀ ht₀)
    OZDI.jet

/-- Under the explicit faithful-specialization CX, the actual
FDSP2 germ endpoint is equivalent to numerical OZDI. -/
theorem actualFDSN_iff_OZDI
    (ω : Twist) (b : ℕ) (σ : ℝ) (c : FrontdoorCode b σ)
    (hb : 2 ≤ b) (t₀ : ℝ) (ht₀ : 0 < t₀)
    (hCX : actualFDSN_OZDI_FAITHFUL_SPECIALIZATION
      ω b σ c hb t₀ ht₀) :
    FDSNGermEndpoint RightGerm
      (fdsnOZDIJetSlice ω b c.val t₀ ht₀)
      ↔ OZDI.Statement :=
  fdsnGerm_iff_OZDI
    RightGerm
    (fdsnOZDIJetSlice ω b c.val t₀ ht₀)
    OZDI.jet hCX

end FDSNOZDIFaithfulSpecialization
