import FRONTIER_PRIME.EffectiveSplitting.Inputs

/-! A binomial that splits over the prime field has no new roots
in a field of the same characteristic. -/

set_option autoImplicit false

namespace FrontierPrime.SC
open Polynomial

theorem residue_nat {q k d : ℕ} [Fact q.Prime] {F : Type} [Field F] [CharP F q]
    (hk : 0 < k)
    (hs : (Polynomial.X ^ k - Polynomial.C (d : ZMod q) : Polynomial (ZMod q)).Splits)
    (x : F) (hx : x ^ k = (d : F)) : ∃ t : ℕ, x = (t : F) := by
  let ι : ZMod q →+* F := ZMod.castHom (dvd_refl q) F
  have hr : ((X ^ k - C (d : ZMod q)).map ι).IsRoot x := by
    rw [Polynomial.map_sub, Polynomial.map_pow, map_X, map_C, _root_.map_natCast,
      IsRoot.def, eval_sub, eval_pow, eval_X, eval_C, hx, sub_self]
  obtain ⟨y, hy⟩ := hs.mem_range_of_isRoot (X_pow_sub_C_ne_zero hk _) hr
  refine ⟨y.val, ?_⟩
  rw [← hy, ← _root_.map_natCast ι y.val, ZMod.natCast_zmod_val]

end FrontierPrime.SC
