import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWX03FullSplit
import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWX03Tower

/-!
# WX-03. Splitting in an arbitrary intermediate field

In the Galois field T, the stabilizer D of P has order e f. Its
intersection with the group fixing F has the relative order for T/F.
Thus the local degree below P in F equals the relative index in D.
All P must be considered when F need not be normal.
-/

set_option autoImplicit false
noncomputable section

namespace Secondgen.Admission.OddURH.WX03.Descent

open NumberField Ideal MulAction WX03.Cyclotomic
open scoped Classical Pointwise

local instance (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩

private def swap {G : Type} [Group G] (D H : Subgroup G) :
    D.subgroupOf H ≃ H.subgroupOf D where
  toFun x := ⟨⟨x.val.val, x.property⟩, x.val.property⟩
  invFun x := ⟨⟨x.val.val, x.property⟩, x.val.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

variable (T : Type) [Field T] [NumberField T] [IsGalois ℚ T]
    (F : IntermediateField ℚ T) (p : Nat.Primes)

abbrev decomposition (P : ↥(Above T p)) : Subgroup Gal(T/ℚ) :=
  stabilizer Gal(T/ℚ) P.val

set_option backward.isDefEq.respectTransparency false in
theorem relative_index (P : ↥(Above T p)) (Q : Ideal (𝓞 F)) [Q.IsMaximal] [P.val.LiesOver Q] :
    F.fixingSubgroup.relIndex (decomposition T p P) =
      Q.ramificationIdx ℤ * Q.inertiaDeg ℤ := by
  let _ : IsGaloisGroup F.fixingSubgroup F T := by
    unfold IntermediateField.fixingSubgroup
    infer_instance
  let H := F.fixingSubgroup
  let D := decomposition T p P
  have hr : Nat.card (D.subgroupOf H) =
      P.val.ramificationIdx (𝓞 F) * P.val.inertiaDeg (𝓞 F) := by
    change Nat.card (stabilizer F.fixingSubgroup P.val) = _
    rw [card_stabilizer_eq (G := F.fixingSubgroup) Q P.val,
      ramificationIdxIn_eq_ramificationIdx Q P.val F.fixingSubgroup,
      inertiaDegIn_eq_inertiaDeg Q P.val F.fixingSubgroup]
  have ha : Nat.card D = P.val.ramificationIdx ℤ * P.val.inertiaDeg ℤ := by
    change Nat.card (stabilizer Gal(T/ℚ) P.val) = _
    rw [card_stabilizer_eq (G := Gal(T/ℚ)) (below p) P.val,
      ramificationIdxIn_eq_ramificationIdx (below p) P.val Gal(T/ℚ),
      inertiaDegIn_eq_inertiaDeg (below p) P.val Gal(T/ℚ)]
  apply Nat.mul_right_cancel (Nat.card_pos (α := H.subgroupOf D))
  calc
    _ = Nat.card D := (H.subgroupOf D).index_mul_card
    _ = _ := by
      rw [ha, ← Nat.card_congr (swap D H), hr, ramificationIdx_tower Q P.val,
        inertiaDeg_tower Q P.val]
      ac_rfl

private theorem fixes_iff (P : ↥(Above T p)) (Q : Ideal (𝓞 F)) [Q.IsMaximal] [P.val.LiesOver Q] :
    decomposition T p P ≤ F.fixingSubgroup ↔
      Q.ramificationIdx ℤ = 1 ∧ Q.inertiaDeg ℤ = 1 := by
  rw [← Subgroup.relIndex_eq_one, relative_index T F p P Q]
  constructor
  · intro h
    exact ⟨Nat.dvd_one.mp ⟨_, h.symm⟩, Nat.dvd_one.mp ⟨_, h.symm.trans (mul_comm _ _)⟩⟩
  · rintro ⟨he, hf⟩
    rw [he, hf, one_mul]

set_option backward.isDefEq.respectTransparency false in
theorem split_subfield :
    Split F p ↔ ∀ P : ↥(Above T p), decomposition T p P ≤ F.fixingSubgroup := by
  constructor
  · intro h P
    let Q := P.val.under (𝓞 F)
    exact (fixes_iff T F p P Q).mpr (h ⟨Q, inferInstance, inferInstance⟩)
  · intro h Q
    obtain ⟨P, hm, hp⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral Q.val (S := 𝓞 T)
    let R : ↥(Above T p) := ⟨P, inferInstance, Ideal.LiesOver.trans P Q.val (below p)⟩
    exact (fixes_iff T F p R Q.val).mp (h R)

theorem split_below (h : Split T p) : Split F p := by
  refine (split_subfield T F p).mpr fun P => ?_
  obtain ⟨hf, he⟩ := (split_galois T p).mp h
  have hc : Nat.card (decomposition T p P) = 1 := by
    change Nat.card (stabilizer Gal(T/ℚ) P.val) = 1
    unfold Pole.degree at hf
    rw [card_stabilizer_eq (G := Gal(T/ℚ)) (below p) P.val, he, hf, one_mul]
  rw [Subgroup.card_eq_one.mp hc]
  exact bot_le

end Secondgen.Admission.OddURH.WX03.Descent

end
