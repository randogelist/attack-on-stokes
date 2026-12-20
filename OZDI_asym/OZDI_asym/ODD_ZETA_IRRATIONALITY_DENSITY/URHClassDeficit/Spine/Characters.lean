import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWXDedekindClassSeries
import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWX03FieldLog
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.GroupTheory.FiniteAbelian.Duality
import Mathlib.GroupTheory.Index
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

/-!
# Power classes and the relative prime row

Section 96.4. The finite character identity holds at every ideal norm.
At prime norm the norm fiber is exactly the set counted by primeCount.
The separate comparison with a prescribed upper field uses a splitting
law for that field, including the primes ramified over the rationals.
-/

set_option autoImplicit false
noncomputable section

namespace Secondgen.Admission.OddURH.ClassDeficit

open NumberField WX02.ClassTest WX03.Descent
open scoped Classical

private theorem dual_sum {G : Type} [CommGroup G] [Finite G]
    [Fintype (G →* ℂˣ)] (g : G) :
    (∑ χ : G →* ℂˣ, (χ g : ℂ)) = if g = 1 then (Nat.card G : ℂ) else 0 := by
  by_cases hg : g = 1
  · rw [if_pos hg, hg]
    simp only [map_one, Units.val_one, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, mul_one, ← Nat.card_eq_fintype_card,
      CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity G ℂ]
  · rw [if_neg hg]
    let ev : (G →* ℂˣ) →* ℂ :=
      { toFun := fun χ => (χ g : ℂ)
        map_one' := rfl
        map_mul' := fun _ _ => rfl }
    have hne : ev ≠ 1 := by
      obtain ⟨χ, hχ⟩ := CommGroup.exists_apply_ne_one_of_hasEnoughRootsOfUnity G ℂ hg
      intro h
      exact hχ (Units.ext (congrArg (fun f : (G →* ℂˣ) →* ℂ => f χ) h))
    exact character_sum hne

variable (T : Type) [Field T] [NumberField T] (ℓ : ℕ)

def powerSubgroup : Subgroup (ClassGroup (𝓞 T)) :=
  (powMonoidHom (α := ClassGroup (𝓞 T)) ℓ).range

theorem mem_powerSubgroup (C : ClassGroup (𝓞 T)) :
    C ∈ powerSubgroup T ℓ ↔ ∃ D : ClassGroup (𝓞 T), D ^ ℓ = C :=
  Iff.rfl

abbrev PowerQuotient := ClassGroup (𝓞 T) ⧸ powerSubgroup T ℓ

def classIndex : ℕ := Nat.card (PowerQuotient T ℓ)

/-- In the coprime case every ideal class is an ℓ-th power. -/
theorem index_one_of_coprime (h : (Nat.card (ClassGroup (𝓞 T))).Coprime ℓ) :
    classIndex T ℓ = 1 := by
  change (powerSubgroup T ℓ).index = 1
  rw [Subgroup.index_eq_one]
  refine top_unique fun C _ => (mem_powerSubgroup T ℓ C).mpr ?_
  exact (powCoprime h).surjective C

def powerCount (n : ℕ) : ℕ :=
  ((fiber T n).filter fun I => ClassGroup.mk0 I ∈ powerSubgroup T ℓ).card

private def inflate (χ : PowerQuotient T ℓ →* ℂˣ) : ClassCharacter T :=
  (Units.coeHom ℂ).comp (χ.comp (QuotientGroup.mk' (powerSubgroup T ℓ)))

private theorem inflate_injective : Function.Injective (inflate T ℓ) := by
  intro χ ψ he
  apply MonoidHom.ext
  intro x
  obtain ⟨C, rfl⟩ := QuotientGroup.mk'_surjective (powerSubgroup T ℓ) x
  exact Units.ext (congrArg (fun f : ClassCharacter T => f C) he)

local instance dualFintype : Fintype (PowerQuotient T ℓ →* ℂˣ) := Fintype.ofFinite _

def characters : Finset (ClassCharacter T) :=
  Finset.univ.image (inflate T ℓ)

def nontrivial : Finset (ClassCharacter T) := (characters T ℓ).erase 1

theorem mem_characters (χ : ClassCharacter T) :
    χ ∈ characters T ℓ ↔ χ ^ ℓ = 1 := by
  rw [characters, Finset.mem_image]
  constructor
  · rintro ⟨ψ, _, rfl⟩
    apply MonoidHom.ext
    intro C
    have hc : QuotientGroup.mk' (powerSubgroup T ℓ) (C ^ ℓ) = 1 :=
      (QuotientGroup.eq_one_iff _).mpr ((mem_powerSubgroup T ℓ _).mpr ⟨C, rfl⟩)
    rw [MonoidHom.pow_apply, ← map_pow]
    simp only [inflate, MonoidHom.comp_apply, hc, map_one, MonoidHom.one_apply]
  · intro h
    have hk : powerSubgroup T ℓ ≤ χ.toHomUnits.ker := by
      intro C hc
      obtain ⟨D, rfl⟩ := (mem_powerSubgroup T ℓ C).mp hc
      rw [MonoidHom.mem_ker]
      apply Units.ext
      change χ (D ^ ℓ) = 1
      rw [map_pow, ← MonoidHom.pow_apply, h, MonoidHom.one_apply]
    refine ⟨QuotientGroup.lift (powerSubgroup T ℓ) χ.toHomUnits hk, Finset.mem_univ _, ?_⟩
    exact MonoidHom.ext fun _ => rfl

theorem mem_nontrivial (χ : ClassCharacter T) :
    χ ∈ nontrivial T ℓ ↔ χ ≠ 1 ∧ χ ^ ℓ = 1 := by
  rw [nontrivial, Finset.mem_erase, mem_characters]

theorem card_characters : (characters T ℓ).card = classIndex T ℓ := by
  rw [characters, Finset.card_image_of_injective _ (inflate_injective T ℓ),
    Finset.card_univ, ← Nat.card_eq_fintype_card]
  exact CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity (PowerQuotient T ℓ) ℂ

theorem orthogonality (C : ClassGroup (𝓞 T)) :
    (∑ χ ∈ characters T ℓ, χ C) =
      if C ∈ powerSubgroup T ℓ then (classIndex T ℓ : ℂ) else 0 := by
  rw [characters, Finset.sum_image (inflate_injective T ℓ).injOn]
  simpa only [QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff, classIndex, inflate,
    MonoidHom.comp_apply, Units.coeHom_apply] using
    dual_sum (QuotientGroup.mk' (powerSubgroup T ℓ) C)

theorem coefficient_sum (n : ℕ) :
    (∑ χ ∈ characters T ℓ, coefficient χ n) =
      (classIndex T ℓ : ℂ) * (powerCount T ℓ n : ℂ) := by
  unfold coefficient
  rw [Finset.sum_comm]
  simp_rw [orthogonality T ℓ]
  calc
    _ = ∑ _I ∈ (fiber T n).filter (fun I => ClassGroup.mk0 I ∈ powerSubgroup T ℓ),
            (classIndex T ℓ : ℂ) := by rw [Finset.sum_filter]
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm, powerCount]

theorem coefficient_sum_nontrivial (n : ℕ) :
    (∑ χ ∈ nontrivial T ℓ, coefficient χ n) =
      (classIndex T ℓ : ℂ) * (powerCount T ℓ n : ℂ) - ((fiber T n).card : ℂ) := by
  have h1 : (1 : ClassCharacter T) ∈ characters T ℓ :=
    (mem_characters T ℓ _).mpr (one_pow _)
  have he : coefficient (1 : ClassCharacter T) n = ((fiber T n).card : ℂ) := by
    simp [coefficient]
  rw [eq_sub_iff_add_eq, nontrivial, ← he,
    Finset.sum_erase_add (characters T ℓ) (fun χ => coefficient χ n) h1, coefficient_sum]

theorem prime_fiber_card (p : Nat.Primes) : (fiber T p.val).card = primeCount T p := by
  symm
  unfold primeCount
  let ideal (v : WX02.Place T) (hv : v ∈ WX01.PlaceLog.atNorm T p.val) :
      IntegralIdeal T :=
    ⟨v.asIdeal, Ideal.absNorm_ne_zero_iff_mem_nonZeroDivisors.mp
      (by rw [WX01.PlaceLog.mem_atNorm.mp hv]; exact p.property.ne_zero)⟩
  refine Finset.card_bij ideal ?_ ?_ ?_
  · intro v hv
    exact mem_fiber.mpr (WX01.PlaceLog.mem_atNorm.mp hv)
  · intro v hv w hw he
    exact IsDedekindDomain.HeightOneSpectrum.ext
      (congrArg (fun I : IntegralIdeal T => I.val) he)
  · intro I hI
    have hn : Ideal.absNorm I.val = p.val := mem_fiber.mp hI
    have hp : I.val.IsPrime := by
      apply Ideal.isPrime_of_irreducible_absNorm
      rw [hn]
      exact (Nat.irreducible_iff_nat_prime _).mpr p.property
    have h0 : I.val ≠ ⊥ := by
      intro he
      rw [he, Ideal.absNorm_bot] at hn
      exact p.property.ne_zero hn.symm
    let v : WX02.Place T := ⟨I.val, hp, h0⟩
    exact ⟨v, WX01.PlaceLog.mem_atNorm.mpr hn, Subtype.ext rfl⟩

theorem prime_character_sum (p : Nat.Primes) :
    (∑ χ ∈ nontrivial T ℓ, coefficient χ p.val) =
      (classIndex T ℓ : ℂ) * (powerCount T ℓ p.val : ℂ) - (primeCount T p : ℂ) := by
  rw [coefficient_sum_nontrivial, prime_fiber_card]

theorem prime_character_sum_of_split (H : Type) [Field H] [NumberField H]
    (p : Nat.Primes) (counts : primeCount H p = classIndex T ℓ * powerCount T ℓ p.val) :
    (∑ χ ∈ nontrivial T ℓ, coefficient χ p.val) =
      (primeCount H p : ℂ) - (primeCount T p : ℂ) := by
  rw [prime_character_sum, counts, Nat.cast_mul]

theorem nontrivial_empty (h : classIndex T ℓ = 1) : nontrivial T ℓ = ∅ := by
  have h1 : (1 : ClassCharacter T) ∈ characters T ℓ :=
    (mem_characters T ℓ _).mpr (one_pow _)
  apply Finset.card_eq_zero.mp
  rw [nontrivial, Finset.card_erase_of_mem h1, card_characters, h]

theorem prime_character_sum_of_index_one (h : classIndex T ℓ = 1) (p : Nat.Primes) :
    (∑ χ ∈ nontrivial T ℓ, coefficient χ p.val) = 0 := by
  rw [nontrivial_empty T ℓ h, Finset.sum_empty]

theorem powerCount_of_index_one (h : classIndex T ℓ = 1) (p : Nat.Primes) :
    powerCount T ℓ p.val = primeCount T p := by
  have he := prime_character_sum_of_index_one T ℓ h p
  rw [prime_character_sum, h, Nat.cast_one, one_mul, sub_eq_zero, Nat.cast_inj] at he
  exact he

#print axioms mem_nontrivial
#print axioms index_one_of_coprime
#print axioms orthogonality
#print axioms prime_character_sum
#print axioms prime_character_sum_of_split
#print axioms prime_character_sum_of_index_one
#print axioms powerCount_of_index_one

end Secondgen.Admission.OddURH.ClassDeficit

end
