import FRONTIER_PRIME.EffectiveSplitting.Inputs

/-!
# Complete splitting gives a reduction map to the prime field

For a Galois extension the number of primes above a rational prime times
the common ramification index and residue degree is the extension degree.
Equality in the counting bound forces the residue degree to be one.
-/

noncomputable section
namespace FrontierPrime.SC
open NumberField
set_option autoImplicit false

private abbrev below (q : ℕ) : Ideal ℤ := Ideal.span {(q : ℤ)}

private theorem prime_count_identity (K : Type) [Field K] [NumberField K]
    [IsGalois ℚ K] (q : ℕ) [Fact q.Prime] :
    ((below q).primesOver (𝓞 K)).ncard *
      ((below q).ramificationIdxIn (𝓞 K) * (below q).inertiaDegIn (𝓞 K)) =
        Module.finrank ℚ K := by
  have h := Ideal.ncard_primesOver_mul_ramificationIdxIn_mul_inertiaDegIn
    (below q) (𝓞 K) Gal(K/ℚ)
  rw [IsGalois.card_aut_eq_finrank] at h
  exact h

theorem prime_count_le (K : Type) [Field K] [NumberField K] [IsGalois ℚ K]
    (q : ℕ) [Fact q.Prime] :
    ((Ideal.span {(q : ℤ)} : Ideal ℤ).primesOver (𝓞 K)).ncard ≤ Module.finrank ℚ K :=
  Nat.le_of_dvd Module.finrank_pos
    ⟨(below q).ramificationIdxIn (𝓞 K) * (below q).inertiaDegIn (𝓞 K),
      (prime_count_identity K q).symm⟩

private theorem hom_of_prime_norm (K : Type) [Field K] [NumberField K]
    (q : ℕ) [hq : Fact q.Prime] (P : Ideal (𝓞 K)) (hn : Ideal.absNorm P = q) :
    Nonempty (𝓞 K →+* ZMod q) := by
  have hc : Nat.card (𝓞 K ⧸ P) = q := by
    rw [Ideal.absNorm_apply, Submodule.cardQuot_apply] at hn
    exact hn
  letI : Finite (𝓞 K ⧸ P) := Nat.finite_of_card_ne_zero (by rw [hc]; exact hq.out.ne_zero)
  letI : Fintype (𝓞 K ⧸ P) := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card] at hc
  let e := ZMod.ringEquivOfPrime (𝓞 K ⧸ P) hq.out hc
  exact ⟨e.symm.toRingHom.comp (Ideal.Quotient.mk P)⟩

theorem split_hom (K : Type) [Field K] [NumberField K] [IsGalois ℚ K]
    (q : ℕ) [Fact q.Prime]
    (he : ((Ideal.span {(q : ℤ)} : Ideal ℤ).primesOver (𝓞 K)).ncard =
      Module.finrank ℚ K) :
    Nonempty (𝓞 K →+* ZMod q) := by
  change ((below q).primesOver (𝓞 K)).ncard = Module.finrank ℚ K at he
  have h := prime_count_identity K q
  rw [he] at h
  have hef : (below q).ramificationIdxIn (𝓞 K) * (below q).inertiaDegIn (𝓞 K) = 1 :=
    Nat.mul_left_cancel (show 0 < Module.finrank ℚ K from Module.finrank_pos)
      (h.trans (mul_one _).symm)
  have hf : (below q).inertiaDegIn (𝓞 K) = 1 := by
    apply Nat.dvd_one.mp
    rw [← hef]
    exact dvd_mul_left _ _
  obtain ⟨P⟩ := (inferInstance : Nonempty ((below q).primesOver (𝓞 K)))
  apply hom_of_prime_norm K q P.val
  rw [← Ideal.pow_inertiaDeg q P.val,
    ← Ideal.inertiaDegIn_eq_inertiaDeg (below q) P.val Gal(K/ℚ), hf, pow_one]

end FrontierPrime.SC
end
