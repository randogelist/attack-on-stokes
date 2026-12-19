import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWX03Local
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.GroupTheory.Index

/-!
# WX-03. All primitive local factors attached to one modulus

At p the characters which contribute are precisely the lifts from the
prime-to-p part of the level. Evaluation there has cyclic image of order
ord(p), with one fiber for each root. The character group itself need
not be cyclic. In particular the result applies at composite levels.
-/

set_option autoImplicit false
noncomputable section

namespace Secondgen.Admission.OddURH.WX03

open DirichletCharacter
open scoped Classical

namespace Cyclotomic

section Fibers

variable {G : Type} [Group G] [Fintype G] (f : G →* ℂ)

/-- The image, viewed inside the group of complex units, has a generator. -/
private theorem generator :
    ∃ x : G, IsPrimitiveRoot (f x) (Nat.card f.toHomUnits.range) := by
  let u := f.toHomUnits
  let _ : Finite u.range := Finite.of_surjective u.rangeRestrict u.rangeRestrict_surjective
  let _ : Fintype u.range := Fintype.ofFinite _
  obtain ⟨z, hz⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := u.range)
  obtain ⟨x, hx⟩ := u.rangeRestrict_surjective z
  refine ⟨x, IsPrimitiveRoot.iff_orderOf.mpr ?_⟩
  let c : u.range →* ℂ := (Units.coeHom ℂ).comp u.range.subtype
  have hc : Function.Injective c := Units.val_injective.comp Subtype.val_injective
  change orderOf (c (u.rangeRestrict x)) = Nat.card u.range
  rw [hx, orderOf_injective c hc, hz]

omit [Fintype G] in
private theorem pow_range_card (x : G) : f x ^ Nat.card f.toHomUnits.range = 1 := by
  let u := f.toHomUnits
  let c : u.range →* ℂ := (Units.coeHom ℂ).comp u.range.subtype
  change c (u.rangeRestrict x) ^ Nat.card u.range = 1
  rw [← map_pow, pow_card_eq_one', map_one]

/-- Parameterize a fiber by a power of one lift and an element of the kernel. -/
private theorem all_fibers {r g : ℕ} (hr : 0 < r)
    (hc : Nat.card f.toHomUnits.range = r) (hg : r * g = Nat.card G) (T : ℂ) :
    (∏ x : G, (1 - f x * T)⁻¹) = ((1 - T ^ r)⁻¹) ^ g := by
  let u := f.toHomUnits
  obtain ⟨x, hx⟩ := generator f
  rw [hc] at hx
  have hk : r * Nat.card u.ker = Nat.card G := by
    rw [← hc, ← Subgroup.index_ker, Subgroup.index_mul_card]
  have hkg : Fintype.card u.ker = g := by
    rw [← Nat.card_eq_fintype_card]
    exact Nat.mul_left_cancel hr (hk.trans hg.symm)
  let e : Fin r × u.ker → G := fun t => x ^ t.1.val * t.2.val
  have he (i : Fin r) (k : u.ker) : f (e (i, k)) = f x ^ i.val := by
    have hu : u k.val = 1 := k.property
    have hf : f k.val = 1 := congrArg Units.val hu
    change f (x ^ i.val * k.val) = _
    rw [map_mul, map_pow, hf, mul_one]
  have bij : Function.Bijective e := by
    refine (Fintype.bijective_iff_injective_and_card e).mpr ⟨?_, ?_⟩
    · rintro ⟨i, a⟩ ⟨j, b⟩ hab
      have hh := congrArg f hab
      rw [he, he] at hh
      have hij : i = j := Fin.ext (hx.pow_inj i.isLt j.isLt hh)
      subst j
      have hab' : x ^ i.val * a.val = x ^ i.val * b.val := hab
      have : a = b := Subtype.ext (mul_left_cancel hab')
      rw [this]
    · rw [Fintype.card_prod, Fintype.card_fin, hkg, hg, Nat.card_eq_fintype_card]
  calc
    _ = ∏ t : Fin r × u.ker, (1 - f x ^ t.1.val * T)⁻¹ := by
      symm
      refine Fintype.prod_bijective e bij _ _ ?_
      rintro ⟨i, k⟩
      rw [he]
    _ = (∏ i : Fin r, (1 - f x ^ i.val * T)⁻¹) ^ g := by
      rw [Fintype.prod_prod_type]
      simp only [Finset.prod_const, Finset.card_univ, hkg, Finset.prod_pow]
    _ = _ := by
      rw [Fin.prod_univ_eq_prod_range (fun j => (1 - f x ^ j * T)⁻¹) r, period_product hr hx T]

end Fibers

/-- The order of the evaluation image is the order of the residue class.
Characters separate the units, including when the unit group is noncyclic. -/
theorem unit_product {m g : ℕ} [NeZero m] {a : ZMod m} (ha : IsUnit a)
    (hg : orderOf a * g = m.totient) (T : ℂ) :
    (∏ χ : DirichletCharacter ℂ m, (1 - χ a * T)⁻¹) = ((1 - T ^ orderOf a)⁻¹) ^ g := by
  let f : DirichletCharacter ℂ m →* ℂ :=
    { toFun := fun χ => χ a
      map_one' := MulChar.one_apply ha
      map_mul' := fun χ ψ => MulChar.mul_apply χ ψ a }
  have hc : Nat.card f.toHomUnits.range = orderOf a := by
    apply Nat.dvd_antisymm
    · obtain ⟨χ, hχ⟩ := generator f
      apply hχ.dvd_of_pow_eq_one
      change χ a ^ orderOf a = 1
      rw [← map_pow, pow_orderOf_eq_one, map_one]
    · apply orderOf_dvd_of_pow_eq_one
      by_contra hn
      obtain ⟨χ, hχ⟩ := exists_apply_ne_one_of_hasEnoughRootsOfUnity ℂ hn
      rw [map_pow] at hχ
      exact hχ (pow_range_card f χ)
  have hr : 0 < orderOf a := Nat.pos_of_ne_zero fun he => by
    rw [he, zero_mul] at hg
    exact (Nat.totient_pos.mpr (NeZero.pos m)).ne' hg.symm
  exact all_fibers f hr hc (hg.trans (card_eq_totient_of_hasEnoughRootsOfUnity ℂ m).symm) T

/-- Remove the full p-part from the common level. At p, precisely the
characters lifted from the remaining level retain a primitive Euler factor. -/
theorem remove_p_part (n p : ℕ) [NeZero n] (hp : p.Prime) (T : ℂ) :
    (∏ χ : DirichletCharacter ℂ n, (1 - χ.primitiveCharacter p * T)⁻¹) =
      ∏ ψ : DirichletCharacter ℂ (n / p ^ n.factorization p), (1 - ψ p * T)⁻¹ := by
  let m := n / p ^ n.factorization p
  let _ : NeZero m := ⟨(Nat.ordCompl_pos p (NeZero.ne n)).ne'⟩
  have hd : m ∣ n := Nat.ordCompl_dvd n p
  have hcop : p.Coprime m := Nat.coprime_ordCompl hp (NeZero.ne n)
  symm
  refine Finset.prod_of_injOn (changeLevel (R := ℂ) hd) (changeLevel_injective (R := ℂ) hd).injOn
    (fun _ _ => Finset.mem_univ _) ?_ ?_
  · intro χ _ hout
    have hz : χ.primitiveCharacter p = 0 := by
      by_contra hn
      have hnd : ¬ p ∣ χ.conductor := by
        rw [← hp.coprime_iff_not_dvd, ← Nat.isCoprime_iff_coprime,
          ← DirichletCharacter.apply_ne_zero_iff χ.primitiveCharacter, Int.cast_natCast]
        exact hn
      have hdiv : χ.conductor ∣ m :=
        Nat.dvd_ordCompl_of_dvd_not_dvd χ.conductor_dvd_level hnd
      refine hout ⟨changeLevel hdiv χ.primitiveCharacter, Finset.mem_univ _, ?_⟩
      rw [← changeLevel_trans, changeLevel_primitiveCharacter]
    rw [hz, zero_mul, sub_zero, inv_one]
  · intro ψ _
    have he := primitiveCharacter_changeLevel_apply hd ψ (p : ℤ)
    rw [primitiveCharacter_apply_of_isCoprime ψ (Nat.isCoprime_iff_coprime.mpr hcop)] at he
    simp only [Int.cast_natCast] at he
    rw [he]

end Cyclotomic

end Secondgen.Admission.OddURH.WX03

end
