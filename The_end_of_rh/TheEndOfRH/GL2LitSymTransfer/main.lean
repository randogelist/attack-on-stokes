import TheEndOfRH.GL2LitSymTransfer.Spine.GoodPeak
import TheEndOfRH.GL2LitSymTransfer.Spine.Omit
import TheEndOfRH.GL2LitSymTransfer.Spine.ReflectedLimit

/-!
Two-place transfer for the native WX03 grid. All interfaces concern
the same realization P. No new conjecture is added to CX_LIT_SYM.
The separate deletion route keeps a finite Riesz identity explicit.
-/

set_option autoImplicit false
noncomputable section

namespace R07GL2.LitSym

open GrandRHGL12.Arithmetic R07GL2.GoodEuler GL2Mismatch Filter
open scoped NumberField Classical

universe u
variable {K : Type u} [Field K] [NumberField K]
variable {D : Parameters K}

variable (P : FamilyData.{u})

theorem GL2_WX03_FROM_PAIRS
    (spread : ∀ (L : Type u) [Field L] [NumberField L], Spread (P.dataAt L))
    (peak : ∀ (L : Type u) [Field L] [NumberField L], PositivePeak (P.dataAt L))
    (cap : ∀ (L : Type u) [Field L] [NumberField L], AnchorCap (P.dataAt L))
    (rows : ∀ (L : Type u) [Field L] [NumberField L] (F : CuspEigen L),
      Nonempty (Comparison (P.dataAt L) F))
    (pairs : ∀ (L : Type u) [Field L] [NumberField L], CofinalPairs (P.dataAt L)) :
    R07GL2.GoodEuler.WX03.{u} := by
  intro L _ _ F M
  have h := grid_of_pairs (spread L) (peak L) (cap L) (pairs L) (rows L) F
  obtain ⟨n, hn, hh⟩ := ((eventually_ge_atTop M).and h).exists
  exact ⟨n, hn, hh.pass⟩

theorem GL2_WX03_FROM_TRANSFER
    (spread : ∀ (L : Type u) [Field L] [NumberField L], Spread (P.dataAt L))
    (peak : ∀ (L : Type u) [Field L] [NumberField L], PositivePeak (P.dataAt L))
    (cap : ∀ (L : Type u) [Field L] [NumberField L], AnchorCap (P.dataAt L))
    (rows : ∀ (L : Type u) [Field L] [NumberField L] (F : CuspEigen L),
      Nonempty (Comparison (P.dataAt L) F))
    (cx : CX_LIT_SYM P) : R07GL2.GoodEuler.WX03.{u} :=
  GL2_WX03_FROM_PAIRS P spread peak cap rows
    (fun L _ _ => pairs_of_lifts (cx.cofinal L))

/-- The good-place Hecke bound needs neither D.theta nor a full comparison. -/
theorem GL2_HECKE_FROM_TRANSFER
    (spread : ∀ (L : Type u) [Field L] [NumberField L], Spread (P.dataAt L))
    (good : ∀ (L : Type u) [Field L] [NumberField L], GoodSatake (P.dataAt L))
    (origin : ∀ (L : Type u) [Field L] [NumberField L] (F : CuspEigen L), OriginLower F)
    (cx : CX_LIT_SYM P) :
    ∀ (L : Type u) [Field L] [NumberField L] (F : CuspEigen L) (v : PrimePlace L),
      v ∉ F.bad → ‖eigenvalue F v‖ ≤ 2 := by
  intro L _ _ F v hv
  exact hecke_of_pairs (spread L) (good L) (pairs_of_lifts (cx.cofinal L))
    F (origin L F) v hv

/-- Deletion uses two regular parts and the finite quartic identity.
No spherical comparison is needed in this alternative. -/
theorem grid_of_deletion (hs : Spread D) (peaks : SymPeak D)
    (pairs : CofinalPairs D) (riesz : ∀ F, RieszIdentity D F)
    (F : CuspEigen K)
    (del : ∀ w, w ∉ F.bad → RawDeletion F (omitPrime F w) w) :
    ∀ᶠ n in atTop, PolynomialPass F n := by
  obtain ⟨w, hw, _, hl⟩ := (riesz F).row.expansions.originLower.small_prime ∅
  have h := (del w hw).reflectedDeletion (riesz F) (riesz (omitPrime F w))
  exact h.polynomial hw rfl (omitPrime_system F w) hl.le
    (fun v _ => theta_constant hs peaks pairs (systemOf F) v (.inl w)) (riesz F).row

theorem GL2_WX03_FROM_DELETION
    (spread : ∀ (L : Type u) [Field L] [NumberField L], Spread (P.dataAt L))
    (peaks : ∀ (L : Type u) [Field L] [NumberField L], SymPeak (P.dataAt L))
    (riesz : ∀ (L : Type u) [Field L] [NumberField L] (F : CuspEigen L),
      RieszIdentity (P.dataAt L) F)
    (del : ∀ (L : Type u) [Field L] [NumberField L] (F : CuspEigen L)
      (w : PrimePlace L), w ∉ F.bad → RawDeletion F (omitPrime F w) w)
    (cx : CX_LIT_SYM P) : R07GL2.GoodEuler.WX03.{u} := by
  intro L _ _ F M
  have h := grid_of_deletion (spread L) (peaks L) (pairs_of_lifts (cx.cofinal L))
    (riesz L) F (del L F)
  obtain ⟨n, hn, hh⟩ := ((eventually_ge_atTop M).and h).exists
  exact ⟨n, hn, hh.pass⟩

end R07GL2.LitSym
end
