import FRONTDOOR_SPECIALISATION_2.Endpoint_uncompiled
import FDSN_ARITHMETICS.Spine.RelativeRank
import FDSN_OZDI_EQUIVALENCE_CLOSURE.PreLean.Condition

/-!
# Exact FDSP2 germ instance for the OZDI-shaped slice

The full FDSP2 Jet index contains h : ℂ, t : ℝ, m : ℕ, l : ℕ.
The countable slice fixes t=t₀>0 and l=0, and sets h=2k+3
while m ranges over logarithmic derivative orders.

The selected object is explicitly a RightGerm. This is the correct
domain for FDSP2's faithful arithmetic-to-germ realization and
germ algebraic-independence theorem.

It is not the numerical zeta tuple: its coefficients retain
A(t₀/n²). The finite-point value identity below records this
deformation exactly.
-/

set_option maxHeartbeats 1000000

noncomputable section

namespace FDSNOZDIFaithfulSpecialization

open NumberTheory.Frontdoor
open NumberTheory.FrontdoorSpecialisation2
open NumberTheory.FrontdoorSpecialisation2.Hyper
open NumberTheory.FrontdoorSpecialisation2.FDSNArithmetics
open scoped NumberTheory.FrontdoorSpecialisation2.Hyper

local instance : Algebra ℚ RightGerm :=
  Algebra.compHom RightGerm (algebraMap ℚ ℂ)

abbrev OZDIIndex := ℕ × ℕ

/-- Countable deformed-zeta slice:
h=2k+3, m=derivative order, t=t₀>0, l=0. -/
def fdsnOddJetSlice (t₀ : ℝ) (ht₀ : 0 < t₀) :
    OZDIIndex → Jet
  | (k,m) => ⟨((2*k+3 : ℕ) : ℂ), t₀, ht₀, m, 0⟩

theorem fdsnOddJetSlice_injective (t₀ : ℝ) (ht₀ : 0 < t₀) :
    Function.Injective (fdsnOddJetSlice t₀ ht₀) := by
  intro i j hij
  apply Prod.ext
  · have hh := congrArg Jet.h hij
    have hnat : 2 * i.1 + 3 = 2 * j.1 + 3 := by
      exact_mod_cast hh
    omega
  · exact congrArg Jet.m hij

/-- The selected FDSP2 family in the actual right-half-plane
analytic-germ ring. -/
def fdsnOddJetFamily
    (ω : Twist) (b : ℕ) (c : ℕ → ℕ)
    (t₀ : ℝ) (ht₀ : 0 < t₀) :
    OZDIIndex → RightGerm :=
  fun i => jetGerm ω b c (fdsnOddJetSlice t₀ ht₀ i)

/-- The existing FDSP2 germ-independence theorem restricts to the
countable odd-shift slice. -/
theorem fdsnOddJetFamily_independent_complex
    (ω : Twist) (b : ℕ) (σ : ℝ) (c : FrontdoorCode b σ)
    (hb : 2 ≤ b) (t₀ : ℝ) (ht₀ : 0 < t₀) :
    AlgebraicIndependent ℂ (fdsnOddJetFamily ω b c.val t₀ ht₀) := by
  have hfull : AlgebraicIndependent ℂ (family ω b c.val) :=
    FDSN_ARITHMETICS_GERMS ω b σ c hb
  have hinj : Function.Injective
      (fun i : OZDIIndex => Sum.inl (fdsnOddJetSlice t₀ ht₀ i)) := by
    intro i j hij
    exact fdsnOddJetSlice_injective t₀ ht₀ (Sum.inl.inj hij)
  have hs := hfull.comp
    (fun i : OZDIIndex => Sum.inl (fdsnOddJetSlice t₀ ht₀ i)) hinj
  simpa [fdsnOddJetFamily, family] using hs

/-- FDSP2's complex germ independence implies rational germ
independence by restriction of scalars. -/
/-- Numerical specialization condition for this exact deformed
right-half germ family. -/
def actualFDSN_OZDI_FAITHFUL_SPECIALIZATION
    (ω : Twist) (b : ℕ) (σ : ℝ) (c : FrontdoorCode b σ)
    (hb : 2 ≤ b) (t₀ : ℝ) (ht₀ : 0 < t₀) : Prop :=
  FDSN_OZDI_FAITHFUL_SPECIALIZATION
    RightGerm
    (fdsnOddJetFamily ω b c.val t₀ ht₀)
    OZDI.jet

/-- Under faithful point-specialization, rational independence of
the actual FDSP2 germ slice is equivalent to numerical OZDI. -/
theorem actualFDSN_rationalShadow_iff_OZDI
    (ω : Twist) (b : ℕ) (σ : ℝ) (c : FrontdoorCode b σ)
    (hb : 2 ≤ b) (t₀ : ℝ) (ht₀ : 0 < t₀)
    (hCX : actualFDSN_OZDI_FAITHFUL_SPECIALIZATION
      ω b σ c hb t₀ ht₀) :
    AlgebraicIndependent ℚ (fdsnOddJetFamily ω b c.val t₀ ht₀)
      ↔ OZDI.Statement :=
  rationalGerm_iff_OZDI
    RightGerm
    (fdsnOddJetFamily ω b c.val t₀ ht₀)
    OZDI.jet hCX

/-- Exact finite-point value of the selected untwisted FDSP2 jet
as a weighted Dirichlet series. The weight A(t/n²) is retained. -/
theorem fdsnOddJet_value_eq_weighted_LSeries
    (b : ℕ) (σ : ℝ) (c : FrontdoorCode b σ)
    (hb : 2 ≤ b) (t₀ : ℝ) (ht₀ : 0 < t₀)
    (k m : ℕ) :
    jetValue untwisted (weightFunction b c.val)
      (fdsnOddJetSlice t₀ ht₀ (k,m)) 0 =
      LSeries
        (twistedCoeff untwisted (weightFunction b c.val)
          ((2*k+3 : ℕ) : ℂ) (t₀ : ℂ) m 0) 0 := by
  have hnat : 1 < 2*k+3 := by omega
  have hs : 1 < ((0 : ℂ) + ((2*k+3 : ℕ) : ℂ)).re := by
    exact_mod_cast hnat
  simpa [jetValue, fdsnOddJetSlice] using
    (mixed_eval untwisted (weight_entire hb c.property)
      ((2*k+3 : ℕ) : ℂ) (t₀ : ℂ) m 0 (s := 0) hs)

end FDSNOZDIFaithfulSpecialization
