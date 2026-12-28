import RoyalCourtWOB.PrimeReal.Spine.FullLayout
import RoyalCourtWOB.PrimeReal.Spine.Twins
import RoyalCourtWOB.PrimeReal.Spine.Geometry
import RoyalCourtWOB.PrimeReal.Spine.OldDomain

/-!
RoyalCourtWOB BX31–BX37, PreLean r1.

The root placement follows from three explicit estimates. The arithmetic
construction does not need an ultrafilter. The final statement uses one
layout throughout. No construction of a forcing extension is asserted.
-/
namespace RoyalCourtWOB

open PrimeReal
set_option autoImplicit false
universe u

/-- Select separated marker roots, fill to one half, and identify
the additive and linear rules on this very same compact set. -/
theorem ROYAL_COURT_PRIME_REALS (a : Positions) :
    ∃ p : Layout, p.free = a.free ∧ p.filler = a.filler ∧ p.spaced ∧
      PrimeRepresentation p ∧ IsCompact (Set.range p.values) ∧ BinaryCode p.values ∧
      (∀ U, Ultra U ↔ ∃ f, Normalized p.values f ∧ Decodes p.values f = U) ∧
      (∀ U, Ultra U ∧ Free U ↔ ∃ f, Functional p.values f ∧ Decodes p.values f = U ∧
        ∀ g, Functional p.values g → Decodes p.values g = U →
          Set.EqOn f g {x | InDomain p.values x}) := by
  obtain ⟨p,hf,he,hg,hr,hb,hu,hl⟩ := BX31_to_BX36 a
  exact ⟨p,hf,he,hg,hr,(BX32_compact hg.1).1,hb,hu,hl⟩

/-- Countable restrictions, the ambient extension and the internal
obstruction. F is the original blocked filter or any blocked family
contained in the upward closure of the old trace. -/
theorem TACHTSIS_WOB_PRIME_BX31_BX37 {M : House} {O V F : Family} {ι : Type u}
    (a : Positions) (t : OldTrace O V)
    (inside : Layout → (ℝ → ℚ) → Prop)
    (vis : ∀ p : Layout, p.spaced → Visibility M p.values (inside p))
    (pool : Supply M ι)
    (cover : ∀ A, F A → ∃ B, V B ∧ B ⊆ A)
    (blocked : ∀ U, M.family U → Ultra U → ExtendsFamily F U → False) :
    ∃ p : Layout, p.free = a.free ∧ p.filler = a.filler ∧
      (∀ n, p.marker n ∈ a.candidates) ∧ p.spaced ∧
      IsCompact (Set.range p.values) ∧ PrimeSeparation p M O V (inside p) ι := by
  obtain ⟨p,hf,he,hm,hg⟩ := a.layout
  refine ⟨p,hf,he,hm,hg,(BX32_compact hg.1).1,?_⟩
  apply BX37_joint p hg t (vis p hg) pool
  intro U hi hu hev
  apply blocked U hi hu
  intro A hA
  obtain ⟨B,hB,hsub⟩ := cover A hA
  exact hu.up (hev B hB) hsub

/-- If the demands themselves prevent any internal lift, the
failure already holds for the additive rules, without a linear map. -/
theorem ROYAL_COURT_PRIME_ADDITIVE_BLOCK {κ : Type*} {M : House}
    (p : Layout) (h : p.spaced) (B : κ → Set ℕ)
    (blocked : ∀ U, M.family U → Ultra U → (∀ j, U (B j)) → False) :
    ¬ ∃ f : ℝ → ℚ, M.family (Decodes p.values f) ∧ Normalized p.values f ∧
        ∀ j, f (p.values (B j)) = 1 := by
  rintro ⟨f,hi,hf,hall⟩
  exact blocked _ hi (BX35_toUltra (p.decoding h).2.1 hf) hall

/-- For X ≤ 2^50 · 16^k, the unused budget through X is at most the
initial segment and (2^17+1) slots per block. The lower bound in
PrimeRepresentation uses the actual filler and marker indices. -/
theorem TACHTSIS_WOB_PRIME_FROM_ESTIMATES {M : House} {O V F : Family} {ι : Type u}
    (est : PrimeEstimates) (t : OldTrace O V)
    (inside : Layout → (ℝ → ℚ) → Prop)
    (vis : ∀ p : Layout, p.spaced → Visibility M p.values (inside p))
    (pool : Supply M ι)
    (cover : ∀ A, F A → ∃ B, V B ∧ B ⊆ A)
    (blocked : ∀ U, M.family U → Ultra U → ExtendsFamily F U → False) :
    ∃ p : Layout,
      Set.range p.free = {r | Root r ∧ r ∉ p.reserved} ∧
      (∀ k X : ℕ, X ≤ blockEnd k →
        (reserveThrough p.reserved X).card ≤ (2^50+1) + k*(2^17+1)) ∧
      p.spaced ∧ IsCompact (Set.range p.values) ∧ PrimeSeparation p M O V (inside p) ι := by
  obtain ⟨p,hs,hfree,hbudget⟩ := BX32_full_layout est
  refine ⟨p,hfree,BX34_upper hbudget,hs,(BX32_compact hs.1).1,?_⟩
  apply BX37_joint p hs t (vis p hs) pool
  intro U hi hu hev
  apply blocked U hi hu
  intro A hA
  obtain ⟨B,hB,hsub⟩ := cover A hA
  exact hu.up (hev B hB) hsub

end RoyalCourtWOB
