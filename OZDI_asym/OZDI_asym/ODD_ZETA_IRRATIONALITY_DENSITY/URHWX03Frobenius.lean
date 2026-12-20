import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWX03Tower

/-!
# WX-03. Inertia and decomposition at every rational prime

Reduce the cyclotomic exponent modulo the prime-to-p part of the level.
On the residue field, inertia acts trivially and the stabilizer acts by
p-powers. The top field splitting counts upgrade the two inclusions to
equalities. There is no coprimality assumption on p and the original level.
-/

set_option autoImplicit false
noncomputable section

namespace Secondgen.Admission.OddURH.WX03.Abelian

open NumberField Ideal MulAction WX03.Cyclotomic IsCyclotomicExtension.Rat
open scoped Classical Pointwise

local instance (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩

abbrev primeFree (n : ℕ) (p : Nat.Primes) := n / p.val ^ n.factorization p.val

theorem primeFree_pos (n : ℕ) [NeZero n] (p : Nat.Primes) : 0 < primeFree n p :=
  Nat.ordCompl_pos p.val (NeZero.ne n)

abbrev frobUnit (n : ℕ) [NeZero n] (p : Nat.Primes) : (ZMod (primeFree n p))ˣ :=
  ZMod.unitOfCoprime p.val (Nat.coprime_ordCompl p.property (NeZero.ne n))

variable (n : ℕ) [NeZero n] (K : Type) [Field K] [NumberField K]
  [IsCyclotomicExtension {n} ℚ K] (p : Nat.Primes)

def reduce : Gal(K/ℚ) →* (ZMod (primeFree n p))ˣ :=
  (ZMod.unitsMap (Nat.ordCompl_dvd n p.val)).comp (galEquivZMod n K).toMonoidHom

theorem reduce_surjective : Function.Surjective (reduce n K p) :=
  (ZMod.unitsMap_surjective (Nat.ordCompl_dvd n p.val)).comp (galEquivZMod n K).surjective

variable (P : Ideal (𝓞 K)) [P.IsMaximal] [P.LiesOver (below p)]

attribute [local instance] Ideal.Quotient.field

set_option backward.isDefEq.respectTransparency false in
private theorem action_mod (σ : Gal(K/ℚ)) (l : ℕ)
    (h : ∀ x : 𝓞 K, Ideal.Quotient.mk P (σ • x) = Ideal.Quotient.mk P x ^ l) :
    (reduce n K p σ).val = (l : ZMod (primeFree n p)) := by
  let _ : NeZero (primeFree n p) := ⟨(primeFree_pos n p).ne'⟩
  have hζ := IsCyclotomicExtension.zeta_spec n ℚ K
  let ξ := hζ.toInteger ^ (p.val ^ n.factorization p.val)
  have hξ : IsPrimitiveRoot ξ (primeFree n p) :=
    hζ.toInteger_isPrimitiveRoot.pow (NeZero.pos n) (Nat.ordProj_mul_ordCompl_eq_self n p.val).symm
  have h₀ : IsPrimitiveRoot (Ideal.Quotient.mk P ξ) (primeFree n p) := by
    refine hξ.idealQuotient_mk (by simpa using IsMaximal.ne_top inferInstance) ?_
    rw [← pow_inertiaDeg p.val P]
    exact Nat.Coprime.pow_left _ (Nat.coprime_ordCompl p.property (NeZero.ne n))
  have he := h ξ
  rw [galEquivZMod_smul_of_pow_eq n K σ
    ((hξ.pow_eq_one_iff_dvd n).mpr (Nat.ordCompl_dvd n p.val)), map_pow,
    (h₀.isOfFinOrder (NeZero.ne _)).pow_inj_mod, ← h₀.eq_orderOf,
    ← ZMod.natCast_eq_natCast_iff', ZMod.natCast_val] at he
  exact he

theorem inertia_eq : P.inertia Gal(K/ℚ) = (reduce n K p).ker := by
  let _ : IsAbelianGalois ℚ K := IsCyclotomicExtension.isAbelianGalois {n} ℚ K
  let _ : NeZero (primeFree n p) := ⟨(primeFree_pos n p).ne'⟩
  have hle : P.inertia Gal(K/ℚ) ≤ (reduce n K p).ker := by
    intro σ hσ
    apply MonoidHom.mem_ker.mpr
    apply Units.ext
    have h := action_mod n K p P σ 1 fun x => by
      rw [pow_one]
      exact Ideal.Quotient.eq.mpr (hσ x)
    rw [Nat.cast_one] at h
    exact h
  by_contra hn
  apply (Subgroup.index_strictAnti (lt_of_le_of_ne hle hn)).ne
  obtain ⟨hf, hg⟩ := splitting K n p
  rw [← MonoidHom.comap_bot, Subgroup.index_comap_of_surjective _ (reduce_surjective n K p),
    Subgroup.index_bot, Nat.card_eq_fintype_card, ZMod.card_units_eq_totient,
    (top_indices K p P).1, hf]
  exact hg.symm

set_option backward.isDefEq.respectTransparency false in
private theorem stabilizer_le :
    stabilizer Gal(K/ℚ) P ≤ (Subgroup.zpowers (frobUnit n p)).comap (reduce n K p) := by
  intro σ hσ
  let τ := IsFractionRing.stabilizerHom Gal(K/ℚ) (below p) P
    (ℤ ⧸ below p) (𝓞 K ⧸ P) ⟨σ, hσ⟩
  have : CharP (ℤ ⧸ below p) p.val := ringChar.of_eq (Int.ringChar_idealQuot p.val)
  have : Finite (𝓞 K ⧸ P) := Ring.HasFiniteQuotients.finiteQuotient (NeZero.ne P)
  obtain ⟨i, hi⟩ := FiniteField.exists_forall_apply_eq_pow (ℤ ⧸ below p) p.val (𝓞 K ⧸ P) τ
  have h := action_mod n K p P σ (p.val ^ i) fun x => by
    have hx := IsFractionRing.stabilizerHom_apply_apply_mk Gal(K/ℚ) (below p) P
      (ℤ ⧸ below p) (𝓞 K ⧸ P) ⟨σ, hσ⟩ x
    simp only [Algebra.algebraMap_self, RingHomCompTriple.comp_apply] at hx
    specialize hi (Ideal.Quotient.mk P x)
    unfold below at hi hx
    rwa [hx, Int.card_ideal_quot] at hi
  refine ⟨(i : ℤ), ?_⟩
  change frobUnit n p ^ (i : ℤ) = reduce n K p σ
  rw [zpow_natCast]
  apply Units.ext
  rw [Units.val_pow_eq_pow_val, frobUnit, ZMod.coe_unitOfCoprime, h, Nat.cast_pow]

theorem decomposition_eq :
    stabilizer Gal(K/ℚ) P = (Subgroup.zpowers (frobUnit n p)).comap (reduce n K p) := by
  let _ : IsAbelianGalois ℚ K := IsCyclotomicExtension.isAbelianGalois {n} ℚ K
  let _ : NeZero (primeFree n p) := ⟨(primeFree_pos n p).ne'⟩
  by_contra hn
  apply (Subgroup.index_strictAnti (lt_of_le_of_ne (stabilizer_le n K p P) hn)).ne
  rw [Subgroup.index_comap_of_surjective _ (reduce_surjective n K p), (top_indices K p P).2]
  apply Nat.mul_left_cancel (Nat.card_pos (α := Subgroup.zpowers (frobUnit n p)))
  rw [Subgroup.card_mul_index, Nat.card_zpowers,
    ← orderOf_injective _ Units.coeHom_injective, Units.coeHom_apply, frobUnit,
    ZMod.coe_unitOfCoprime, Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]
  exact (splitting K n p).2.symm

end Secondgen.Admission.OddURH.WX03.Abelian

end
