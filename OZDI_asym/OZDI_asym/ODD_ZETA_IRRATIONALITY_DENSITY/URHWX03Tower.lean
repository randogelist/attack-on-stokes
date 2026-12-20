import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWX03Splitting
import Mathlib.FieldTheory.Galois.IsGaloisGroup
import Mathlib.NumberTheory.NumberField.Cyclotomic.Galois

/-!
# WX-03. Splitting counts in an abelian subfield

For F fixed by H, the indices of HI and HD in the top Galois group
are f(F)g(F) and g(F). Compute the intersections with H using the
relative extension K/F, so this also applies at ramified primes.
-/

set_option autoImplicit false
noncomputable section

namespace Secondgen.Admission.OddURH.WX03.Abelian

open NumberField Ideal MulAction WX03.Cyclotomic
open scoped Classical Pointwise

local instance (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩

private theorem join_index {G : Type} [Group G] [Finite G] [IsMulCommutative G]
    (H B : Subgroup G) {u v : ℕ} (hh : H.index = u * v)
    (hb : Nat.card B = u * Nat.card (B.subgroupOf H)) :
    (H ⊔ B).index = v := by
  have h := Subgroup.relIndex_mul_index (show B ≤ H ⊔ B from le_sup_right)
  rw [Subgroup.relIndex_sup_right] at h
  have hk : B.relIndex H * Nat.card (B.subgroupOf H) = Nat.card H :=
    (B.subgroupOf H).index_mul_card
  have hp : 0 < B.relIndex H := Nat.pos_of_ne_zero fun hz => by
    rw [hz, zero_mul] at hk
    exact Nat.card_pos.ne' hk.symm
  apply Nat.mul_right_cancel (Nat.card_pos (α := B))
  apply Nat.mul_left_cancel hp
  calc
    _ = Nat.card G := by rw [← mul_assoc, h, Subgroup.index_mul_card]
    _ = _ := by rw [← H.index_mul_card, hh, ← hk, hb]; ac_rfl

variable (K : Type) [Field K] [NumberField K] [IsAbelianGalois ℚ K]
  (p : Nat.Primes) (P : Ideal (𝓞 K)) [P.IsMaximal] [P.LiesOver (below p)]

theorem top_indices :
    (P.inertia Gal(K/ℚ)).index = (below p).inertiaDegIn (𝓞 K) * (Above K p).ncard ∧
      (stabilizer Gal(K/ℚ) P).index = (Above K p).ncard := by
  have h := ncard_primesOver_mul_ramificationIdxIn_mul_inertiaDegIn (below p) (𝓞 K) Gal(K/ℚ)
  constructor
  · apply Nat.mul_right_cancel (Nat.card_pos (α := P.inertia Gal(K/ℚ)))
    rw [Subgroup.index_mul_card, ← h, card_inertia_eq_ramificationIdxIn (below p) P]
    unfold Above
    ac_rfl
  · apply Nat.mul_right_cancel (Nat.card_pos (α := stabilizer Gal(K/ℚ) P))
    rw [Subgroup.index_mul_card, card_stabilizer_eq (below p) P]
    exact h.symm

set_option backward.isDefEq.respectTransparency false in
theorem tower_indices (F : IntermediateField ℚ K) :
    (F.fixingSubgroup ⊔ P.inertia Gal(K/ℚ)).index =
      (below p).inertiaDegIn (𝓞 F) * (Above F p).ncard ∧
    (F.fixingSubgroup ⊔ stabilizer Gal(K/ℚ) P).index = (Above F p).ncard := by
  let _ : IsGaloisGroup F.fixingSubgroup F K := by
    unfold IntermediateField.fixingSubgroup
    infer_instance
  let Q := P.under (𝓞 F)
  have hm := ncard_primesOver_mul_ramificationIdxIn_mul_inertiaDegIn (below p) (𝓞 F) Gal(F/ℚ)
  rw [IsGalois.card_aut_eq_finrank, IntermediateField.finrank_eq_fixingSubgroup_index] at hm
  have he := ramificationIdxIn_mul_ramificationIdxIn (p := below p) Q Gal(F/ℚ)
    (𝓞 K) Gal(K/ℚ) F.fixingSubgroup
  have hf := inertiaDegIn_mul_inertiaDegIn (below p) Q Gal(F/ℚ)
    (𝓞 K) Gal(K/ℚ) F.fixingSubgroup
  constructor
  · apply join_index _ _ (u := (below p).ramificationIdxIn (𝓞 F))
    · unfold Above
      rw [← hm]
      ac_rfl
    · change Nat.card (P.inertia Gal(K/ℚ)) =
        (below p).ramificationIdxIn (𝓞 F) * Nat.card (P.inertia F.fixingSubgroup)
      rw [card_inertia_eq_ramificationIdxIn (below p) P, card_inertia_eq_ramificationIdxIn Q P, he]
  · apply join_index _ _ (u := (below p).ramificationIdxIn (𝓞 F) * (below p).inertiaDegIn (𝓞 F))
    · unfold Above
      rw [← hm]
      ac_rfl
    · change Nat.card (stabilizer Gal(K/ℚ) P) =
        _ * Nat.card (stabilizer F.fixingSubgroup P)
      rw [card_stabilizer_eq (below p) P, card_stabilizer_eq Q P, ← he, ← hf]
      ac_rfl

end Secondgen.Admission.OddURH.WX03.Abelian

end
