import FDSN_ARITHMETICS.Spine.RelativeRank
import FDSN_OZDI_EQUIVALENCE_CLOSURE.PreLean.Condition

/-!
# Exact FDSN instance for the OZDI conditional-equivalence contract

The full FDSP2 Jet index is uncountable. We select a countable
two-parameter family by assigning the shift h=2k+3 and varying
the outer derivative order m, while fixing the deformation scale
t>0 and the inner derivative order l=0.

For untwisted FDSP2 this gives the deformed zeta-derivative family

  sum_{n≥1} A(t/n²) (-log n)^m / n^(s+2k+3),

where A is the admissible entire weightFunction.

This is NOT the ordinary zeta derivative unless A(t/n²) is
independent of n. The positive admissible FDSP2 weights are not
the constant function, so the numerical OZDI specialization
remains a separate CX obligation.
-/

noncomputable section

namespace FDSNOZDIFaithfulSpecialization

open NumberTheory.Frontdoor
open NumberTheory.FrontdoorSpecialisation2.Hyper
open NumberTheory.FrontdoorSpecialisation2.FDSNArithmetics

abbrev OZDIIndex := ℕ × ℕ

/-- Countable deformed-zeta slice: shift h=2k+3 encodes the odd
integer, m encodes the outer logarithmic derivative, t is fixed
positive, and l=0 removes the inner deformation derivative. -/
def fdsnOddJetSlice (t₀ : ℝ) (ht₀ : 0 < t₀) :
    OZDIIndex → Jet
  | (k,m) => ⟨((2*k+3 : ℕ) : ℂ), t₀, ht₀, m, 0⟩

theorem fdsnOddJetSlice_injective (t₀ : ℝ) (ht₀ : 0 < t₀) :
    Function.Injective (fdsnOddJetSlice t₀ ht₀) := by
  intro i j hij
  apply Prod.ext
  · have hh := congrArg Jet.h hij
    exact Nat.cast_injective (by exact_mod_cast hh)
  · exact congrArg Jet.m hij

/-- The selected FDSN germ family in the fraction field of the
generated germ algebra. -/
def fdsnOddJetFamily
    (ω : Twist) (b : ℕ) (c : ℕ → ℕ)
    (t₀ : ℝ) (ht₀ : 0 < t₀) :
    OZDIIndex → Ambient ω b c :=
  fun i => jetInField ω b c (fdsnOddJetSlice t₀ ht₀ i)

/-- The existing full FDSN relative-independence theorem restricts
to the countable deformed odd-jet slice. -/
theorem fdsnOddJetFamily_independent
    (ω : Twist) (b : ℕ) (σ : ℝ) (c : FrontdoorCode b σ)
    (hb : 2 ≤ b) (t₀ : ℝ) (ht₀ : 0 < t₀) :
    letI : IsDomain (Generated ω b c.val) :=
      generated_domain ω hb c.property
    AlgebraicIndependent (coefficientField ω b c.val)
      (fdsnOddJetFamily ω b c.val t₀ ht₀) := by
  letI : IsDomain (Generated ω b c.val) :=
    generated_domain ω hb c.property
  have hfull := FDSN_ARITHMETICS ω b σ c hb
  exact hfull.comp (fdsnOddJetSlice t₀ ht₀)
    (fdsnOddJetSlice_injective t₀ ht₀)

/-- The actual FDSN theorem also gives rational algebraic
independence of the selected germ family by restrictScalars. -/
theorem fdsnOddJetFamily_rational_independent
    (ω : Twist) (b : ℕ) (σ : ℝ) (c : FrontdoorCode b σ)
    (hb : 2 ≤ b) (t₀ : ℝ) (ht₀ : 0 < t₀) :
    letI : IsDomain (Generated ω b c.val) :=
      generated_domain ω hb c.property
    AlgebraicIndependent ℚ (fdsnOddJetFamily ω b c.val t₀ ht₀) := by
  letI : IsDomain (Generated ω b c.val) :=
    generated_domain ω hb c.property
  have hrel := fdsnOddJetFamily_independent ω b σ c hb t₀ ht₀
  exact AlgebraicIndependent.restrictScalars
    (FaithfulSMul.algebraMap_injective ℚ (coefficientField ω b c.val)) hrel

/-- Exact finite-point value of the untwisted FDSP2 odd-jet slice.
It is the L-series of the weighted coefficient row, not the
unweighted classical zeta derivative. -/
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
    simpa using_mod_cast hnat
  simpa [jetValue, fdsnOddJetSlice] using
    (mixed_eval untwisted (weight_entire hb c.property)
      ((2*k+3 : ℕ) : ℂ) (t₀ : ℂ) m 0 (s := 0) hs)

/-- Numerical specialization condition for this exact deformed slice.
It must identify its germ relation ideal with the numerical odd-zeta
relation ideal. -/
def actualFDSN_OZDI_FAITHFUL_SPECIALIZATION
    (ω : Twist) (b : ℕ) (σ : ℝ) (c : FrontdoorCode b σ)
    (hb : 2 ≤ b) (t₀ : ℝ) (ht₀ : 0 < t₀) : Prop :=
  FDSN_OZDI_FAITHFUL_SPECIALIZATION
    (Ambient ω b c.val)
    (fdsnOddJetFamily ω b c.val t₀ ht₀)
    OZDI.jet

/-- The rational FDSN germ shadow of the actual slice is
conditionally equivalent to numerical OZDI. -/
theorem actualFDSN_rationalShadow_iff_OZDI
    (ω : Twist) (b : ℕ) (σ : ℝ) (c : FrontdoorCode b σ)
    (hb : 2 ≤ b) (t₀ : ℝ) (ht₀ : 0 < t₀)
    (hCX : actualFDSN_OZDI_FAITHFUL_SPECIALIZATION
      ω b σ c hb t₀ ht₀) :
    letI : IsDomain (Generated ω b c.val) :=
      generated_domain ω hb c.property
    AlgebraicIndependent ℚ (fdsnOddJetFamily ω b c.val t₀ ht₀)
      ↔ OZDI.Statement := by
  letI : IsDomain (Generated ω b c.val) :=
    generated_domain ω hb c.property
  exact rationalGerm_iff_OZDI
    (Ambient ω b c.val)
    (coefficientField ω b c.val)
    (fdsnOddJetFamily ω b c.val t₀ ht₀)
    OZDI.jet hCX

/-- The full FDSN theorem is a sufficient provider for numerical OZDI
under the faithful-specialization condition. -/
theorem actualFDSN_implies_OZDI
    (ω : Twist) (b : ℕ) (σ : ℝ) (c : FrontdoorCode b σ)
    (hb : 2 ≤ b) (t₀ : ℝ) (ht₀ : 0 < t₀)
    (hCX : actualFDSN_OZDI_FAITHFUL_SPECIALIZATION
      ω b σ c hb t₀ ht₀) :
    OZDI.Statement := by
  have hQ := fdsnOddJetFamily_rational_independent ω b σ c hb t₀ ht₀
  exact (actualFDSN_rationalShadow_iff_OZDI
    ω b σ c hb t₀ ht₀ hCX).mp hQ


/-- Exact finite-point value of the selected untwisted FDSP2 jet
as a weighted Dirichlet series. The weight A(t/n²) is retained. -/
theorem fdsnOddJet_value_eq_weighted_LSeries
    (b : ℕ) (σ : ℝ) (c : FrontdoorCode b σ)
    (hb : 2 ≤ b) (k m : ℕ) (t₀ : ℝ) (ht₀ : 0 < t₀) :
    jetValue untwisted (weightFunction b c.val)
      (fdsnOddJetSlice t₀ ht₀ (k,m)) 0 =
    LSeries
      (twistedCoeff untwisted (weightFunction b c.val)
        (((2*k+3 : ℕ) : ℂ)) (t₀ : ℂ) m 0) 0 := by
  have hA := weight_entire hb c.property
  have hnat : 1 < 2*k+3 := by omega
  have hs : 1 < ((0 : ℂ) + ((2*k+3 : ℕ) : ℂ)).re := by
    simpa using_mod_cast hnat
  simpa [jetValue, fdsnOddJetSlice, iteratedDeriv_zero] using
    mixed_eval untwisted hA
      (((2*k+3 : ℕ) : ℂ)) (t₀ : ℂ) m 0 (s := 0) hs

end FDSNOZDIFaithfulSpecialization
