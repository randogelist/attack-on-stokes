import TheEndOfRH.GL2LitSym.Spine.Comparison

/-!
# Conditional GL₂ endpoint for R07 under CX_LIT_SYM

The conjecture is all-place isobaric symmetric-power functoriality.
The theorem is parametric in the realization of the classical local
theory and the self-pair comparison. Neither realization is constructed
here. The conclusion WX03 uses only the native CuspEigen grid.

References
* Raghuram and Shahidi, Functoriality and special values of L-functions, §2.
* Ramakrishnan, Remarks on the symmetric powers of cusp forms on GL(2),
  Lemma 3.1.1.
* Blomer and Brumley, The role of the Ramanujan conjecture in analytic
  number theory, §5.
-/

set_option autoImplicit false

namespace R07GL2.LitSym

open GrandRHGL12.Arithmetic R07GL2.GoodEuler R07GL2.GoodGrid Filter
open scoped NumberField

universe u

variable (D : FamilyData.{u})

/-- The all-place conclusion needs no Rankin–Selberg or grid comparison. -/
theorem GL2_ALL_PLACES_OF_CX_LIT_SYM
    (laws : ∀ (K : Type u) [Field K] [NumberField K], LocalLaws (D.dataAt K))
    (cx : CX_LIT_SYM D) :
    ∀ (K : Type u) [Field K] [NumberField K] (π : CuspTwo K) (v : Place K),
      (D.dataAt K).theta π v = 0 := by
  intro K _ _ π v
  exact theta_zero (laws K) (cx.cofinal K) π v

/-- Spherical consequence stated directly on the native good Hecke operator. -/
theorem GL2_HECKE_OF_CX_LIT_SYM
    (laws : ∀ (K : Type u) [Field K] [NumberField K], LocalLaws (D.dataAt K))
    (satake : ∀ (K : Type u) [Field K] [NumberField K], SatakeComparison (D.dataAt K))
    (cx : CX_LIT_SYM D) :
    ∀ (K : Type u) [Field K] [NumberField K] (F : CuspEigen K) (v : PrimePlace K),
      v ∉ F.bad → ‖eigenvalue F v‖ ≤ 2 := by
  intro K _ _ F v hv
  exact hecke_bound (laws K) (cx.cofinal K) (satake K) F v hv

/-- For each vector, at every sufficiently large stage and every grid point,
the absolute contrast exceeds n^(-4h), which in turn exceeds the gate. -/
theorem GL2_GRID_OF_CX_LIT_SYM
    (laws : ∀ (K : Type u) [Field K] [NumberField K], LocalLaws (D.dataAt K))
    (rows : ∀ (K : Type u) [Field K] [NumberField K] (F : CuspEigen K),
      Nonempty (Comparison (D.dataAt K) F))
    (cx : CX_LIT_SYM D) :
    ∀ (K : Type u) [Field K] [NumberField K] (F : CuspEigen K),
      ∀ᶠ n in atTop, PolynomialPass F n ∧ (failures (stage F) n).card = 0 := by
  intro K _ _ F
  obtain ⟨R⟩ := rows K F
  have ht := all_tempered (laws K) (cx.cofinal K)
  filter_upwards [R.polynomial (fun v _ => ht F v)] with n hn
  exact ⟨hn, hn.zero_count⟩

/-- R07 revision 7, equation (61), in the forward direction. The classical
comparison inputs are separate from the single conjectural lift hypothesis. -/
theorem GL2_WX03_OF_CX_LIT_SYM
    (laws : ∀ (K : Type u) [Field K] [NumberField K], LocalLaws (D.dataAt K))
    (rows : ∀ (K : Type u) [Field K] [NumberField K] (F : CuspEigen K),
      Nonempty (Comparison (D.dataAt K) F))
    (cx : CX_LIT_SYM D) : R07GL2.GoodEuler.WX03.{u} := by
  intro K _ _
  exact field_test (laws K) (rows K) (cx.cofinal K)

end R07GL2.LitSym
