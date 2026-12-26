import TheEndOfRH.GL2LitSymAnchor.Spine.Growth

/-!
Derive the local attachment from the same comparison used for the grid.
The scalar OriginLower concerns only the arithmetic stage at t = 0.
The separation argument in r3 uses positive mesh points instead.
-/

set_option autoImplicit false

namespace R07GL2.LitSym

open GrandRHGL12.Arithmetic R07GL2.GoodEuler GL2Mismatch Filter
open scoped NumberField Classical

universe u

variable {K : Type u} [Field K] [NumberField K] {D : Parameters K}

theorem temperedPrimes_of_origin (hs : SphericalTempered D)
    (origin : ∀ π : CuspTwo K, OriginLower (representative π)) :
    TemperedPrimes D := by
  intro π E
  obtain ⟨v, hgood, hout, hsmall⟩ := (origin π).small_prime E
  exact ⟨v, hout, hs π v hgood hsmall⟩

theorem localLaws_of_origin (R : RankTwoData D) (B : Blocks D)
    (origin : ∀ π : CuspTwo K, OriginLower (representative π)) : LocalLaws D where
  nonneg := by
    intro π v
    rw [R.radius]
    exact abs_nonneg _
  complementary := fun π v n _ hn => R.weight_set π v n hn
  unitary_bound := B.bound
  summands := by
    intro π n A hn hmatch
    have hmany := (temperedPrimes_of_origin R.spherical origin).frequently π
    obtain ⟨w, hw, he⟩ := (hmany.and_eventually hmatch).exists
    apply B.center (n+1) A (.inl w)
    intro x hx
    unfold MatchAt at he
    rw [he, R.weight_set π (.inl w) n hn, hw] at hx
    obtain ⟨j, hj⟩ := hx
    simpa only [mul_zero] using hj.symm

theorem localLaws_of_comparison (R : RankTwoData D) (B : Blocks D)
    (rows : ∀ F, Nonempty (Comparison D F)) : LocalLaws D := by
  refine localLaws_of_origin R B ?_
  intro π
  obtain ⟨row⟩ := rows (representative π)
  exact row.expansions.originLower

/-- Drop the Euler poles from the r2 list of sufficient inputs. -/
theorem attachments_without_poles (R : RankTwoData D) (B : Blocks D)
    (riesz : ∀ F, RieszIdentity D F) :
    LocalLaws D ∧ ∀ F, Nonempty (Comparison D F) := by
  have rows : ∀ F, Nonempty (Comparison D F) := fun F => ⟨(riesz F).comparison⟩
  exact ⟨localLaws_of_comparison R B rows, rows⟩

theorem GL2_ALL_PLACES_FROM_ORIGIN (P : FamilyData.{u})
    (rt : ∀ (L : Type u) [Field L] [NumberField L], RankTwoData (P.dataAt L))
    (bl : ∀ (L : Type u) [Field L] [NumberField L], Blocks (P.dataAt L))
    (origin : ∀ (L : Type u) [Field L] [NumberField L] (π : CuspTwo L),
      OriginLower (representative π))
    (cx : CX_LIT_SYM P) :
    ∀ (L : Type u) [Field L] [NumberField L] (π : CuspTwo L) (v : Place L),
      (P.dataAt L).theta π v = 0 := by
  refine GL2_ALL_PLACES_OF_CX_LIT_SYM P ?_ cx
  intro L _ _
  exact localLaws_of_origin (rt L) (bl L) (origin L)

/-- No independent pole, logarithmic expansion or Abel mean input. -/
theorem GL2_WX03_FROM_COMPARISON (P : FamilyData.{u})
    (rt : ∀ (L : Type u) [Field L] [NumberField L], RankTwoData (P.dataAt L))
    (bl : ∀ (L : Type u) [Field L] [NumberField L], Blocks (P.dataAt L))
    (rows : ∀ (L : Type u) [Field L] [NumberField L] (F : CuspEigen L),
      Nonempty (Comparison (P.dataAt L) F))
    (cx : CX_LIT_SYM P) : R07GL2.GoodEuler.WX03.{u} := by
  refine GL2_WX03_OF_CX_LIT_SYM P ?_ rows cx
  intro L _ _
  exact localLaws_of_comparison (rt L) (bl L) (rows L)

end R07GL2.LitSym
