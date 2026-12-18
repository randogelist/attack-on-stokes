import FRONTDOOR_SPECIALISATION_2.Endpoint_uncompiled
import FDSN_ARITHMETICS.Spine.RelativeRank
import FDSN_OZDI_EQUIVALENCE_CLOSURE.PreLean.Condition

/-!
# Exact FDSP2 germ instance for the OZDI-shaped slice

The full FDSP2 Jet index contains h : ℂ, t : ℝ, m : ℕ, l : ℕ.
The countable slice fixes t=t₀>0 and l=0, and sets h=2k+3.
The selected objects are right-half-plane germs, not numerical values.
-/ 

set_option maxHeartbeats 1000000

noncomputable section

namespace FDSNOZDIFaithfulSpecialization

open NumberTheory.Frontdoor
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
    change (((2 * i.1 + 3 : ℕ) : ℂ)) =
      (((2 * j.1 + 3 : ℕ) : ℂ)) at hh
    have hnat : 2 * i.1 + 3 = 2 * j.1 + 3 := by
      exact_mod_cast hh
    omega
  · exact congrArg Jet.m hij

/-- The selected FDSP2 family in the actual right-half-plane germ ring. -/
def fdsnOddJetFamily
    (ω : Twist) (b : ℕ) (c : ℕ → ℕ)
    (t₀ : ℝ) (ht₀ : 0 < t₀) :
    OZDIIndex → RightGerm :=
  fun i => jetGerm ω b c (fdsnOddJetSlice t₀ ht₀ i)

/-- The existing FDSP2 germ-independence theorem restricts to the
countable odd-shift slice. -/
theorem fdsnOddJetFamily_independent_complex
    (ω : Twist) (b : ℕ) (σ : ℝ)
    (c : NumberTheory.FrontdoorSpecialisation2.FrontdoorCode b σ)
    (hb : 2 ≤ b) (t₀ : ℝ) (ht₀ : 0 < t₀) :
    AlgebraicIndependent ℂ (fdsnOddJetFamily ω b c.val t₀ ht₀) := by
  have hfull : AlgebraicIndependent ℂ (family ω b c.val) :=
    FDSN_ARITHMETICS_GERMS ω b σ c hb
  let e : OZDIIndex → Generator ω b c.val :=
    fun i => Sum.inl (fdsnOddJetSlice t₀ ht₀ i)
  have he : Function.Injective e := by
    intro i j hij
    exact fdsnOddJetSlice_injective t₀ ht₀ (Sum.inl.inj hij)
  have hs := hfull.comp e he
  change AlgebraicIndependent ℂ
    (fun i => family ω b c.val (Sum.inl (fdsnOddJetSlice t₀ ht₀ i))) at hs
  simpa [e, family, fdsnOddJetFamily] using hs

/-- Numerical specialization condition for this exact deformed
right-half germ family. -/
def actualFDSN_OZDI_FAITHFUL_SPECIALIZATION
    (ω : Twist) (b : ℕ) (σ : ℝ)
    (c : NumberTheory.FrontdoorSpecialisation2.FrontdoorCode b σ)
    (hb : 2 ≤ b) (t₀ : ℝ) (ht₀ : 0 < t₀) : Prop :=
  FDSN_OZDI_FAITHFUL_SPECIALIZATION
    RightGerm
    (fdsnOddJetFamily ω b c.val t₀ ht₀)
    OZDI.jet

/-- Under faithful point-specialization, rational independence of
the actual FDSP2 germ slice is equivalent to numerical OZDI. -/
theorem actualFDSN_rationalShadow_iff_OZDI
    (ω : Twist) (b : ℕ) (σ : ℝ)
    (c : NumberTheory.FrontdoorSpecialisation2.FrontdoorCode b σ)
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
    (b : ℕ) (σ : ℝ)
    (c : NumberTheory.FrontdoorSpecialisation2.FrontdoorCode b σ)
    (hb : 2 ≤ b) (t₀ : ℝ) (ht₀ : 0 < t₀)
    (k m : ℕ) :
    jetValue untwisted (weightFunction b c.val)
      (fdsnOddJetSlice t₀ ht₀ (k,m)) 0 =
      LSeries
        (twistedCoeff untwisted (weightFunction b c.val)
          ((2*k+3 : ℕ) : ℂ) (t₀ : ℂ) m 0) 0 := by
  have hnat : 1 < 2*k+3 := by omega
  have hs : 1 < ((0 : ℂ) + ((2*k+3 : ℕ) : ℂ)).re := by
    norm_num [Complex.add_re]
    exact_mod_cast hnat
  simpa [jetValue, fdsnOddJetSlice] using
    (mixed_eval untwisted (weight_entire hb c.property)
      ((2*k+3 : ℕ) : ℂ) (t₀ : ℂ) m 0 (s := 0) hs)

end FDSNOZDIFaithfulSpecialization
