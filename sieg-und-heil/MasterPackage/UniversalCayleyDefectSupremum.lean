import LanglandsAssembly.UniversalGrandRHBridge
import LanglandsAssembly.NativeTRCMForwardClosure

set_option autoImplicit false
noncomputable section

namespace MasterPackage.UniversalCayleyDefectSupremum

open LanglandsAssembly
open LanglandsAssembly.NativeTRCMForwardClosure

/-!
# Bounded scalar universal Cayley defect

This module uses the actual native Cayley construction, not a supplied
structural identity package. No zero enumeration, Herglotz interpolation,
arithmetic sector, or nonempty-family assumption is required.

The supremum of all defects (with zero inserted) is a real number in [0,1].
It vanishes exactly when the admitted family satisfies Universal RH-plus.
Positive cross-family domination gives a quantitative transport theorem.
Such domination is an explicit premise, not a proved arithmetic provider.
-/

/-- The native defect is bounded by one, by strict positivity of contraction. -/
theorem nativeDefect_le_one (sigma : ℝ) :
    NativeCayley.cayleyDefect sigma ≤ 1 := by
  have h := NativeCayley.cayleyContraction_pos sigma
  unfold NativeCayley.cayleyContraction at h
  linarith

/-- All actual admitted zero defects, with zero included even for empty families. -/
def zeroDefectSet (U : UniversalCompletedLFamily) : Set ℝ :=
  {x | x = 0 ∨ ∃ (L : U.Object) (ρ : ℂ),
    U.nontrivialZero L ρ ∧ x = NativeCayley.cayleyDefect ρ.re}

theorem zero_mem_zeroDefectSet (U : UniversalCompletedLFamily) :
    (0 : ℝ) ∈ zeroDefectSet U :=
  Or.inl rfl

theorem zeroDefectSet_bddAbove (U : UniversalCompletedLFamily) :
    BddAbove (zeroDefectSet U) := by
  refine ⟨1, ?_⟩
  intro x hx
  change x = 0 ∨ ∃ (L : U.Object) (ρ : ℂ),
    U.nontrivialZero L ρ ∧ x = NativeCayley.cayleyDefect ρ.re at hx
  rcases hx with hx | ⟨L, ρ, hρ, hx⟩
  · rw [hx]
    norm_num
  · rw [hx]
    exact nativeDefect_le_one ρ.re

/-- A bounded scalar measuring worst native Cayley loss in the admitted family. -/
def universalCayleyDefectSup (U : UniversalCompletedLFamily) : ℝ :=
  sSup (zeroDefectSet U)

theorem universalCayleyDefectSup_nonneg (U : UniversalCompletedLFamily) :
    0 ≤ universalCayleyDefectSup U := by
  unfold universalCayleyDefectSup
  exact le_csSup (zeroDefectSet_bddAbove U) (zero_mem_zeroDefectSet U)

/-- Every individual defect is bounded by the universal scalar. -/
theorem defect_le_universalSup
    (U : UniversalCompletedLFamily)
    (L : U.Object) (ρ : ℂ) (hρ : U.nontrivialZero L ρ) :
    NativeCayley.cayleyDefect ρ.re ≤ universalCayleyDefectSup U := by
  unfold universalCayleyDefectSup
  apply le_csSup (zeroDefectSet_bddAbove U)
  exact Or.inr ⟨L, ρ, hρ, rfl⟩

/-- The exact upper-bound characterization, for any real bound. -/
theorem universalCayleyDefectSup_le_iff
    (U : UniversalCompletedLFamily) (b : ℝ) :
    universalCayleyDefectSup U ≤ b ↔
      0 ≤ b ∧ ∀ (L : U.Object) (ρ : ℂ),
        U.nontrivialZero L ρ → NativeCayley.cayleyDefect ρ.re ≤ b := by
  constructor
  · intro h
    refine ⟨le_trans (universalCayleyDefectSup_nonneg U) h, ?_⟩
    intro L ρ hρ
    exact le_trans (defect_le_universalSup U L ρ hρ) h
  · rintro ⟨h0, h⟩
    unfold universalCayleyDefectSup
    apply csSup_le ⟨0, zero_mem_zeroDefectSet U⟩
    intro x hx
    change x = 0 ∨ ∃ (L : U.Object) (ρ : ℂ),
      U.nontrivialZero L ρ ∧ x = NativeCayley.cayleyDefect ρ.re at hx
    rcases hx with hx | ⟨L, ρ, hρ, hx⟩
    · rw [hx]
      exact h0
    · rw [hx]
      exact h L ρ hρ

theorem universalCayleyDefectSup_le_one (U : UniversalCompletedLFamily) :
    universalCayleyDefectSup U ≤ 1 := by
  apply (universalCayleyDefectSup_le_iff U 1).2
  refine ⟨by norm_num, ?_⟩
  intro L ρ hρ
  exact nativeDefect_le_one ρ.re

/-- Enumeration-free scalar equivalence with Universal RH-plus. -/
theorem UNIVERSAL_RH_IFF_CAYLEY_DEFECT_SUP_ZERO
    (U : UniversalCompletedLFamily) :
    UNIVERSAL_RH_PLUS U ↔ universalCayleyDefectSup U = 0 := by
  constructor
  · intro h
    apply le_antisymm ?_ (universalCayleyDefectSup_nonneg U)
    apply (universalCayleyDefectSup_le_iff U 0).2
    refine ⟨le_rfl, ?_⟩
    intro L ρ hρ
    exact le_of_eq ((NativeCayley.cayleyDefect_eq_zero_iff ρ.re).2
      (h L ρ hρ))
  · intro h L ρ hρ
    have hle := defect_le_universalSup U L ρ hρ
    rw [h] at hle
    exact (NativeCayley.cayleyDefect_eq_zero_iff ρ.re).1
      (le_antisymm hle (NativeCayley.cayleyDefect_nonneg ρ.re))

/-- The scalar is positive exactly when an admitted off-line zero exists. -/
theorem POSITIVE_CAYLEY_DEFECT_SUP_IFF_OFF_LINE_ZERO
    (U : UniversalCompletedLFamily) :
    0 < universalCayleyDefectSup U ↔
      ∃ (L : U.Object) (ρ : ℂ),
        U.nontrivialZero L ρ ∧ ρ.re ≠ (1 : ℝ) / 2 := by
  classical
  constructor
  · intro hp
    by_contra hn
    have hRH : UNIVERSAL_RH_PLUS U := by
      intro L ρ hρ
      by_contra hOff
      exact hn ⟨L, ρ, hρ, hOff⟩
    have hz := (UNIVERSAL_RH_IFF_CAYLEY_DEFECT_SUP_ZERO U).1 hRH
    linarith
  · rintro ⟨L, ρ, hρ, hOff⟩
    have hn : NativeCayley.cayleyDefect ρ.re ≠ 0 := by
      intro hzero
      exact hOff ((NativeCayley.cayleyDefect_eq_zero_iff ρ.re).1 hzero)
    have hp : 0 < NativeCayley.cayleyDefect ρ.re :=
      lt_of_le_of_ne (NativeCayley.cayleyDefect_nonneg ρ.re) (Ne.symm hn)
    exact lt_of_lt_of_le hp (defect_le_universalSup U L ρ hρ)

/-- Pointwise nonnegative domination of U defects by defects in V. -/
def CayleyFamilyDomination
    (U V : UniversalCompletedLFamily) (c : ℝ) : Prop :=
  0 ≤ c ∧ ∀ (L : U.Object) (ρ : ℂ), U.nontrivialZero L ρ →
    ∃ (M : V.Object) (η : ℂ), V.nontrivialZero M η ∧
      NativeCayley.cayleyDefect ρ.re ≤
        c * NativeCayley.cayleyDefect η.re

/-- An explicit family comparison controls the scalar defect quantitatively. -/
theorem CAYLEY_DEFECT_SUP_LE_OF_DOMINATION
    (U V : UniversalCompletedLFamily) (c : ℝ)
    (h : CayleyFamilyDomination U V c) :
    universalCayleyDefectSup U ≤ c * universalCayleyDefectSup V := by
  rcases h with ⟨hc, hdom⟩
  apply (universalCayleyDefectSup_le_iff U
    (c * universalCayleyDefectSup V)).2
  refine ⟨mul_nonneg hc (universalCayleyDefectSup_nonneg V), ?_⟩
  intro L ρ hρ
  obtain ⟨M, η, hη, hd⟩ := hdom L ρ hρ
  exact le_trans hd
    (mul_le_mul_of_nonneg_left (defect_le_universalSup V M η hη) hc)

/-- Transport Universal RH-plus along the explicit domination, without
requiring an exact zero-preserving embedding. -/
theorem UNIVERSAL_RH_OF_CAYLEY_DOMINATION
    (U V : UniversalCompletedLFamily) (c : ℝ)
    (h : CayleyFamilyDomination U V c)
    (hV : UNIVERSAL_RH_PLUS V) :
    UNIVERSAL_RH_PLUS U := by
  have hz := (UNIVERSAL_RH_IFF_CAYLEY_DEFECT_SUP_ZERO V).1 hV
  have hle := CAYLEY_DEFECT_SUP_LE_OF_DOMINATION U V c h
  rw [hz, mul_zero] at hle
  exact (UNIVERSAL_RH_IFF_CAYLEY_DEFECT_SUP_ZERO U).2
    (le_antisymm hle (universalCayleyDefectSup_nonneg U))

end MasterPackage.UniversalCayleyDefectSupremum

#print axioms MasterPackage.UniversalCayleyDefectSupremum.UNIVERSAL_RH_IFF_CAYLEY_DEFECT_SUP_ZERO
#print axioms MasterPackage.UniversalCayleyDefectSupremum.POSITIVE_CAYLEY_DEFECT_SUP_IFF_OFF_LINE_ZERO
#print axioms MasterPackage.UniversalCayleyDefectSupremum.CAYLEY_DEFECT_SUP_LE_OF_DOMINATION
#print axioms MasterPackage.UniversalCayleyDefectSupremum.UNIVERSAL_RH_OF_CAYLEY_DOMINATION
