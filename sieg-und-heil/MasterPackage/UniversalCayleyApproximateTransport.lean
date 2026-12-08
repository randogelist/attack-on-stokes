import MasterPackage.UniversalCayleyDefectSupremum
import LanglandsAssembly.DedekindGrandRHBridge

set_option autoImplicit false
noncomputable section

namespace MasterPackage.UniversalCayleyApproximateTransport

open LanglandsAssembly
open LanglandsAssembly.NativeTRCMForwardClosure
open MasterPackage.UniversalCayleyDefectSupremum

/-!
# Approximate Cayley transport to the universal family

The comparison permits arbitrarily small additive errors and uses the
zero-augmented source defect set. Its precise normal form is the scalar
supremum inequality; it does not assert that the comparison holds for
any actual Dedekind/automorphic families.

No enumeration, exact zero matching, or Herglotz interpolation is needed.
-/

/-- Approximate pointwise domination by a source family defect. -/
def ApproximateCayleyDomination
    (U V : UniversalCompletedLFamily) (c : ℝ) : Prop :=
  0 ≤ c ∧
  ∀ (L : U.Object) (ρ : ℂ), U.nontrivialZero L ρ →
    ∀ ε : ℝ, 0 < ε →
      ∃ d ∈ zeroDefectSet V,
        NativeCayley.cayleyDefect ρ.re ≤ c * d + ε

/-- Exact witness domination supplies arbitrarily accurate domination. -/
theorem APPROXIMATE_DOMINATION_OF_EXACT_DOMINATION
    (U V : UniversalCompletedLFamily) (c : ℝ)
    (h : CayleyFamilyDomination U V c) :
    ApproximateCayleyDomination U V c := by
  rcases h with ⟨hc, hdom⟩
  refine ⟨hc, ?_⟩
  intro L ρ hρ ε hε
  obtain ⟨M, η, hη, hd⟩ := hdom L ρ hρ
  refine ⟨NativeCayley.cayleyDefect η.re, ?_, ?_⟩
  · exact Or.inr ⟨M, η, hη, rfl⟩
  · linarith

/-- The approximate domination can be passed to the scalar suprema. -/
theorem CAYLEY_SUP_LE_OF_APPROXIMATE_DOMINATION
    (U V : UniversalCompletedLFamily) (c : ℝ)
    (h : ApproximateCayleyDomination U V c) :
    universalCayleyDefectSup U ≤ c * universalCayleyDefectSup V := by
  rcases h with ⟨hc, hdom⟩
  apply (universalCayleyDefectSup_le_iff U
    (c * universalCayleyDefectSup V)).2
  refine ⟨mul_nonneg hc (universalCayleyDefectSup_nonneg V), ?_⟩
  intro L ρ hρ
  by_contra hn
  have hp : 0 < NativeCayley.cayleyDefect ρ.re -
      c * universalCayleyDefectSup V :=
    sub_pos.mpr (lt_of_not_ge hn)
  obtain ⟨d, hd, hbound⟩ := hdom L ρ hρ
    ((NativeCayley.cayleyDefect ρ.re -
      c * universalCayleyDefectSup V) / 2) (by linarith)
  have hdle : d ≤ universalCayleyDefectSup V := by
    unfold universalCayleyDefectSup
    exact le_csSup (zeroDefectSet_bddAbove V) hd
  have hmul := mul_le_mul_of_nonneg_left hdle hc
  linarith

/-- A scalar domination supplies approximate witnesses even when the
source supremum is not attained. -/
theorem APPROXIMATE_DOMINATION_OF_CAYLEY_SUP_LE
    (U V : UniversalCompletedLFamily) (c : ℝ)
    (hc : 0 ≤ c)
    (h : universalCayleyDefectSup U ≤ c * universalCayleyDefectSup V) :
    ApproximateCayleyDomination U V c := by
  refine ⟨hc, ?_⟩
  intro L ρ hρ ε hε
  have hle := le_trans (defect_le_universalSup U L ρ hρ) h
  by_cases hc0 : c = 0
  · refine ⟨0, zero_mem_zeroDefectSet V, ?_⟩
    rw [hc0] at hle ⊢
    linarith
  have hcpos : 0 < c := lt_of_le_of_ne hc (Ne.symm hc0)
  by_contra hn
  have hupper : universalCayleyDefectSup V ≤
      (NativeCayley.cayleyDefect ρ.re - ε) / c := by
    unfold universalCayleyDefectSup
    apply csSup_le ⟨0, zero_mem_zeroDefectSet V⟩
    intro d hd
    apply (le_div_iff₀ hcpos).2
    have hnot : ¬ NativeCayley.cayleyDefect ρ.re ≤ c * d + ε :=
      fun hb => hn ⟨d, hd, hb⟩
    have hlt := lt_of_not_ge hnot
    linarith [mul_comm d c]
  have hmul := (le_div_iff₀ hcpos).1 hupper
  rw [mul_comm (universalCayleyDefectSup V) c] at hmul
  linarith

/-- Exact scalar normal form, with no attainment hypothesis. -/
theorem APPROXIMATE_DOMINATION_IFF_CAYLEY_SUP_LE
    (U V : UniversalCompletedLFamily) (c : ℝ) :
    ApproximateCayleyDomination U V c ↔
      0 ≤ c ∧ universalCayleyDefectSup U ≤
        c * universalCayleyDefectSup V := by
  constructor
  · intro h
    exact ⟨h.1, CAYLEY_SUP_LE_OF_APPROXIMATE_DOMINATION U V c h⟩
  · rintro ⟨hc, h⟩
    exact APPROXIMATE_DOMINATION_OF_CAYLEY_SUP_LE U V c hc h

/-- Source RH propagates across approximate defect domination. -/
theorem UNIVERSAL_RH_OF_APPROXIMATE_DOMINATION
    (U V : UniversalCompletedLFamily) (c : ℝ)
    (h : ApproximateCayleyDomination U V c)
    (hV : UNIVERSAL_RH_PLUS V) :
    UNIVERSAL_RH_PLUS U := by
  have hz := (UNIVERSAL_RH_IFF_CAYLEY_DEFECT_SUP_ZERO V).1 hV
  have hle := CAYLEY_SUP_LE_OF_APPROXIMATE_DOMINATION U V c h
  rw [hz, mul_zero] at hle
  exact (UNIVERSAL_RH_IFF_CAYLEY_DEFECT_SUP_ZERO U).2
    (le_antisymm hle (universalCayleyDefectSup_nonneg U))

/-- The literal Dedekind family re-encoded in the universal interface. -/
def dedekindAsUniversal (K : DedekindFamily) : UniversalCompletedLFamily where
  Object := K.Field
  nontrivialZero := K.nontrivialZero

theorem DEDEKIND_RH_IFF_REENCODED_RH (K : DedekindFamily) :
    DEDEKIND_RH K ↔ UNIVERSAL_RH_PLUS (dedekindAsUniversal K) := by
  rfl

/-- The direct Dedekind-to-universal receiving theorem. -/
theorem DEDEKIND_RH_TO_UNIVERSAL_RH_OF_APPROXIMATE_DOMINATION
    (K : DedekindFamily) (U : UniversalCompletedLFamily) (c : ℝ)
    (h : ApproximateCayleyDomination U (dedekindAsUniversal K) c)
    (hK : DEDEKIND_RH K) :
    UNIVERSAL_RH_PLUS U :=
  UNIVERSAL_RH_OF_APPROXIMATE_DOMINATION U (dedekindAsUniversal K) c h
    ((DEDEKIND_RH_IFF_REENCODED_RH K).1 hK)

/-- Real-part approximation by genuine Dedekind zeros, with no exact match
or approximation of imaginary parts required. -/
def DedekindApproximateRealPartCover
    (K : DedekindFamily) (U : UniversalCompletedLFamily) : Prop :=
  ∀ (L : U.Object) (ρ : ℂ), U.nontrivialZero L ρ →
    ∀ ε : ℝ, 0 < ε →
      ∃ (M : K.Field) (η : ℂ), K.nontrivialZero M η ∧
        |ρ.re - η.re| < ε

/-- A direct alternative transport through closure of Dedekind real parts. -/
theorem DEDEKIND_RH_TO_UNIVERSAL_RH_OF_APPROXIMATE_REAL_PART_COVER
    (K : DedekindFamily) (U : UniversalCompletedLFamily)
    (h : DedekindApproximateRealPartCover K U)
    (hK : DEDEKIND_RH K) :
    UNIVERSAL_RH_PLUS U := by
  intro L ρ hρ
  by_contra hn
  have hp : 0 < |ρ.re - (1 : ℝ) / 2| :=
    abs_pos.mpr (sub_ne_zero.mpr hn)
  obtain ⟨M, η, hη, hclose⟩ := h L ρ hρ
    (|ρ.re - (1 : ℝ) / 2| / 2) (by linarith)
  rw [hK M η hη] at hclose
  linarith

/-- The reverse direction follows from an actual zero-preserving inclusion. -/
def DedekindUniversalEmbedding
    (K : DedekindFamily) (U : UniversalCompletedLFamily) : Prop :=
  ∃ embed : K.Field → U.Object,
    ∀ (L : K.Field) (ρ : ℂ), K.nontrivialZero L ρ →
      U.nontrivialZero (embed L) ρ

theorem UNIVERSAL_RH_TO_DEDEKIND_RH_OF_EMBEDDING
    (K : DedekindFamily) (U : UniversalCompletedLFamily)
    (h : DedekindUniversalEmbedding K U)
    (hU : UNIVERSAL_RH_PLUS U) :
    DEDEKIND_RH K := by
  rcases h with ⟨embed, he⟩
  intro L ρ hρ
  exact hU (embed L) ρ (he L ρ hρ)

/-- Full RH equivalence with two explicit cross-family obligations. -/
theorem UNIVERSAL_RH_IFF_DEDEKIND_RH_OF_APPROXIMATE_TRANSPORT
    (K : DedekindFamily) (U : UniversalCompletedLFamily) (c : ℝ)
    (h : ApproximateCayleyDomination U (dedekindAsUniversal K) c)
    (he : DedekindUniversalEmbedding K U) :
    UNIVERSAL_RH_PLUS U ↔ DEDEKIND_RH K :=
  ⟨UNIVERSAL_RH_TO_DEDEKIND_RH_OF_EMBEDDING K U he,
    DEDEKIND_RH_TO_UNIVERSAL_RH_OF_APPROXIMATE_DOMINATION K U c h⟩

end MasterPackage.UniversalCayleyApproximateTransport

#print axioms MasterPackage.UniversalCayleyApproximateTransport.APPROXIMATE_DOMINATION_IFF_CAYLEY_SUP_LE
#print axioms MasterPackage.UniversalCayleyApproximateTransport.DEDEKIND_RH_TO_UNIVERSAL_RH_OF_APPROXIMATE_DOMINATION
#print axioms MasterPackage.UniversalCayleyApproximateTransport.DEDEKIND_RH_TO_UNIVERSAL_RH_OF_APPROXIMATE_REAL_PART_COVER
#print axioms MasterPackage.UniversalCayleyApproximateTransport.UNIVERSAL_RH_IFF_DEDEKIND_RH_OF_APPROXIMATE_TRANSPORT
