import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWX03Frobenius
import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWX03Characters

/-!
# WX-03. Which primitive factors survive at p?

Triviality on inertia is equivalent to factoring through the level with
its p-part removed. For these characters any lift of p evaluates to the
primitive value. Its kernel detects triviality on the full stabilizer.
-/

set_option autoImplicit false
noncomputable section

namespace Secondgen.Admission.OddURH.WX03.Abelian

open NumberField Ideal MulAction WX03.Cyclotomic IsCyclotomicExtension.Rat DirichletCharacter
open scoped Classical Pointwise

variable (n : ℕ) [NeZero n] (K : Type) [Field K] [NumberField K]
  [IsCyclotomicExtension {n} ℚ K]

abbrev dual (B : Subgroup Gal(K/ℚ)) : Subgroup (DirichletCharacter ℂ n) :=
  (subgroupGalEquivSubgroupChar n K ℂ B).ofDual

theorem dual_join (A B : Subgroup Gal(K/ℚ)) :
    dual n K (A ⊔ B) = dual n K A ⊓ dual n K B :=
  congrArg OrderDual.ofDual ((subgroupGalEquivSubgroupChar n K ℂ).map_sup A B)

theorem dual_card [IsAbelianGalois ℚ K] (B : Subgroup Gal(K/ℚ)) :
    Nat.card (dual n K B) = B.index :=
  card_subgroupGalEquivSubgroupChar n K ℂ B

variable (p : Nat.Primes) (P : Ideal (𝓞 K)) [P.IsMaximal] [P.LiesOver (below p)]

theorem trivial_inertia (χ : DirichletCharacter ℂ n) :
    χ ∈ dual n K (P.inertia Gal(K/ℚ)) ↔ χ.FactorsThrough (primeFree n p) := by
  have hd : primeFree n p ∣ n := Nat.ordCompl_dvd n p.val
  rw [inertia_eq n K p P, dual, mem_subgroupGalEquivSubgroupChar_iff,
    factorsThrough_iff_ker_unitsMap hd]
  constructor
  · intro h u hu
    obtain ⟨σ, rfl⟩ := (galEquivZMod n K).surjective u
    rw [MonoidHom.mem_ker, Units.ext_iff, MulChar.coe_toUnitHom, Units.val_one]
    exact h σ hu
  · intro h σ hσ
    have he := h (show galEquivZMod n K σ ∈ (ZMod.unitsMap hd).ker from hσ)
    rw [MonoidHom.mem_ker, Units.ext_iff, MulChar.coe_toUnitHom, Units.val_one] at he
    exact he

private theorem lifted_at_prime (hd : primeFree n p ∣ n)
    (ψ : DirichletCharacter ℂ (primeFree n p)) :
    (changeLevel hd ψ).primitiveCharacter p.val = ψ p.val := by
  let _ : NeZero (primeFree n p) := ⟨(primeFree_pos n p).ne'⟩
  have hcop : p.val.Coprime (primeFree n p) := Nat.coprime_ordCompl p.property (NeZero.ne n)
  have he := primitiveCharacter_changeLevel_apply hd ψ (p.val : ℤ)
  rw [primitiveCharacter_apply_of_isCoprime ψ (Nat.isCoprime_iff_coprime.mpr hcop)] at he
  simpa only [Int.cast_natCast] using he

theorem survives (χ : DirichletCharacter ℂ n) :
    χ ∈ dual n K (P.inertia Gal(K/ℚ)) ↔ χ.primitiveCharacter p.val ≠ 0 := by
  rw [trivial_inertia n K p P]
  constructor
  · rintro ⟨hd, ψ, rfl⟩
    rw [lifted_at_prime n p hd ψ]
    exact MulChar.apply_ne_zero_iff.mpr ((ZMod.isUnit_prime_iff_not_dvd p.property).mpr
      (Nat.not_dvd_ordCompl p.property (NeZero.ne n)))
  · intro hn
    have hnd : ¬ p.val ∣ χ.conductor := by
      rw [← p.property.coprime_iff_not_dvd, ← Nat.isCoprime_iff_coprime,
        ← DirichletCharacter.apply_ne_zero_iff χ.primitiveCharacter, Int.cast_natCast]
      exact hn
    have hd : χ.conductor ∣ primeFree n p :=
      Nat.dvd_ordCompl_of_dvd_not_dvd χ.conductor_dvd_level hnd
    refine ⟨Nat.ordCompl_dvd n p.val, changeLevel hd χ.primitiveCharacter, ?_⟩
    rw [← changeLevel_trans, changeLevel_primitiveCharacter]

variable {σ : Gal(K/ℚ)} (hσ : reduce n K p σ = frobUnit n p)

include hσ

theorem at_lift (χ : DirichletCharacter ℂ n) (hχ : χ ∈ dual n K (P.inertia Gal(K/ℚ))) :
    χ (galEquivZMod n K σ) = χ.primitiveCharacter p.val := by
  obtain ⟨hd, ψ, rfl⟩ := (trivial_inertia n K p P χ).mp hχ
  rw [lifted_at_prime n p hd ψ, changeLevel_eq_cast_of_dvd]
  change ψ (reduce n K p σ).val = _
  rw [hσ, frobUnit, ZMod.coe_unitOfCoprime]

theorem trivial_decomposition (χ : DirichletCharacter ℂ n)
    (hχ : χ ∈ dual n K (P.inertia Gal(K/ℚ))) :
    χ ∈ dual n K (stabilizer Gal(K/ℚ) P) ↔ χ (galEquivZMod n K σ) = 1 := by
  rw [decomposition_eq n K p P, dual, mem_subgroupGalEquivSubgroupChar_iff]
  constructor
  · intro h
    apply h σ
    rw [Subgroup.mem_comap, hσ]
    exact Subgroup.mem_zpowers _
  · obtain ⟨hd, ψ, rfl⟩ := (trivial_inertia n K p P χ).mp hχ
    intro he τ hτ
    rw [changeLevel_eq_cast_of_dvd] at he ⊢
    change ψ (reduce n K p σ).val = 1 at he
    rw [hσ] at he
    have hk : Subgroup.zpowers (frobUnit n p) ≤ ψ.toUnitHom.ker := by
      apply Subgroup.zpowers_le.mpr
      rw [MonoidHom.mem_ker, Units.ext_iff, MulChar.coe_toUnitHom, Units.val_one]
      exact he
    have h := hk (show reduce n K p τ ∈ Subgroup.zpowers (frobUnit n p) from hτ)
    rw [MonoidHom.mem_ker, Units.ext_iff, MulChar.coe_toUnitHom, Units.val_one] at h
    exact h

end Secondgen.Admission.OddURH.WX03.Abelian

end
