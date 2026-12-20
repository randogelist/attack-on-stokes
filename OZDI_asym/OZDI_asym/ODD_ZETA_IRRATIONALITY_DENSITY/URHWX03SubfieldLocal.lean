import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWX03Annihilator
import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWX03Cyclotomic

/-!
# WX-03. Local product for an arbitrary cyclotomic subfield

For F fixed by H, evaluate the characters trivial on HI at a Frobenius
lift. The kernel consists of the characters trivial on HD. The two
indices in the tower therefore determine the entire Euler factor.
-/

set_option autoImplicit false
noncomputable section

namespace Secondgen.Admission.OddURH.WX03.Abelian

open NumberField Ideal MulAction WX03.Cyclotomic IsCyclotomicExtension.Rat
open scoped Classical Pointwise

local instance (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩

variable (n : ℕ) [NeZero n] (K : Type) [Field K] [NumberField K]
  [IsCyclotomicExtension {n} ℚ K] (p : Nat.Primes)

private def evaluate (X : Subgroup (DirichletCharacter ℂ n)) (a : (ZMod n)ˣ) : X →* ℂ where
  toFun χ := χ.val a.val
  map_one' := MulChar.one_apply a.isUnit
  map_mul' χ ψ := MulChar.mul_apply χ.val ψ.val a.val

private theorem mem_dual_join (A B : Subgroup Gal(K/ℚ)) (χ : DirichletCharacter ℂ n) :
    χ ∈ dual n K (A ⊔ B) ↔ χ ∈ dual n K A ∧ χ ∈ dual n K B := by
  rw [dual_join, Subgroup.mem_inf]

variable (P : Ideal (𝓞 K)) [P.IsMaximal] [P.LiesOver (below p)]
  (H : Subgroup Gal(K/ℚ)) {σ : Gal(K/ℚ)} (hσ : reduce n K p σ = frobUnit n p)

include hσ in
private theorem restrict_product (s : ℂ) :
    (∏ χ : dual n K H, localTerm χ.val s p) =
      ∏ χ : dual n K (H ⊔ P.inertia Gal(K/ℚ)),
        (1 - χ.val (galEquivZMod n K σ) * (p.val : ℂ) ^ (-s))⁻¹ := by
  have hle : dual n K (H ⊔ P.inertia Gal(K/ℚ)) ≤ dual n K H := by
    rw [dual_join]
    exact inf_le_left
  symm
  refine Finset.prod_of_injOn (Subgroup.inclusion hle) (Subgroup.inclusion_injective hle).injOn
    (fun _ _ => Finset.mem_univ _) ?_ ?_
  · intro χ _ hout
    have hz : χ.val.primitiveCharacter p.val = 0 := by
      by_contra hn
      have hχ : χ.val ∈ dual n K (H ⊔ P.inertia Gal(K/ℚ)) := by
        rw [dual_join]
        exact ⟨χ.property, (survives n K p P χ.val).mpr hn⟩
      exact hout ⟨⟨χ.val, hχ⟩, Finset.mem_univ _, rfl⟩
    change (1 - χ.val.primitiveCharacter p.val * (p.val : ℂ) ^ (-s))⁻¹ = 1
    rw [hz, zero_mul, sub_zero, inv_one]
  · intro χ _
    have hχ := (mem_dual_join n K H (P.inertia Gal(K/ℚ)) χ.val).mp χ.property
    exact congrArg (fun z : ℂ => (1 - z * (p.val : ℂ) ^ (-s))⁻¹)
      (at_lift n K p P hσ χ.val hχ.2)

include hσ in
private theorem kernel_card :
    Nat.card (evaluate n (dual n K (H ⊔ P.inertia Gal(K/ℚ)))
      (galEquivZMod n K σ)).toHomUnits.ker =
        Nat.card (dual n K (H ⊔ stabilizer Gal(K/ℚ) P)) := by
  let X := dual n K (H ⊔ P.inertia Gal(K/ℚ))
  let Y := dual n K (H ⊔ stabilizer Gal(K/ℚ) P)
  have hsub : H ⊔ P.inertia Gal(K/ℚ) ≤ H ⊔ stabilizer Gal(K/ℚ) P :=
    sup_le_sup le_rfl (Ideal.inertia_le_stabilizer P)
  have hle : Y ≤ X := (subgroupGalEquivSubgroupChar n K ℂ).monotone hsub
  have he : (evaluate n X (galEquivZMod n K σ)).toHomUnits.ker = Y.subgroupOf X := by
    apply SetLike.ext
    intro χ
    have hχ := (mem_dual_join n K H (P.inertia Gal(K/ℚ)) χ.val).mp χ.property
    rw [MonoidHom.mem_ker, Units.ext_iff]
    change χ.val (galEquivZMod n K σ) = 1 ↔ χ.val ∈ dual n K (H ⊔ stabilizer Gal(K/ℚ) P)
    rw [mem_dual_join, trivial_decomposition n K p P hσ χ.val hχ.2]
    exact ⟨fun h => ⟨hχ.1, h⟩, And.right⟩
  rw [he]
  exact Nat.card_congr (Subgroup.subgroupOfEquivOfLe hle).toEquiv

set_option backward.isDefEq.respectTransparency false in
theorem local_identity [IsAbelianGalois ℚ K] (F : IntermediateField ℚ K) (s : ℂ) :
    (∏ χ : dual n K F.fixingSubgroup, localTerm χ.val s p) = block F p s := by
  obtain ⟨P, hP, hp⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (below p) (S := 𝓞 K)
  obtain ⟨σ, hσ⟩ := reduce_surjective n K p (frobUnit n p)
  let X := dual n K (F.fixingSubgroup ⊔ P.inertia Gal(K/ℚ))
  let f := evaluate n X (galEquivZMod n K σ)
  obtain ⟨hi, hd⟩ := tower_indices K p P F
  have hg : Nat.card f.toHomUnits.ker = (Above F p).ncard :=
    (kernel_card n K p P F.fixingSubgroup hσ).trans ((dual_card n K _).trans hd)
  have ht : (below p).inertiaDegIn (𝓞 F) * (Above F p).ncard = Nat.card X :=
    hi.symm.trans (dual_card n K _).symm
  have hc : Nat.card f.toHomUnits.range = (below p).inertiaDegIn (𝓞 F) := by
    apply Nat.mul_right_cancel (Nat.card_pos (α := f.toHomUnits.ker))
    rw [← Subgroup.index_ker, Subgroup.index_mul_card, hg, ht]
  have hr : 0 < (below p).inertiaDegIn (𝓞 F) := by
    rw [← hc]
    exact Nat.card_pos
  rw [restrict_product n K p P F.fixingSubgroup hσ s]
  exact all_fibers f hr hc ht ((p.val : ℂ) ^ (-s))

end Secondgen.Admission.OddURH.WX03.Abelian

end
