import FRONTIER_PRIME.SplittingCriterion.Criterion
import FRONTIER_PRIME.SplittingCriterion.RationalStructure
import FRONTIER_PRIME.UniformChebotarev.Defs

/-! Complete splitting forces residue degree one at every rational prime.
Conversely, above both exponents a degree-one residue field splits both
binomials, so the splitting criterion gives the full number of primes. -/

noncomputable section
namespace FrontierPrime.UC
open NumberField
set_option autoImplicit false

private abbrev rationalPrime (q : ℕ) : Ideal ℤ := Ideal.span {(q : ℤ)}

private theorem residue_map (K : Type) [Field K] [NumberField K] [IsGalois ℚ K]
    (q : ℕ) [hq : Fact q.Prime] (hf : (rationalPrime q).inertiaDegIn (𝓞 K) = 1) :
    Nonempty (𝓞 K →+* ZMod q) := by
  obtain ⟨P⟩ := (inferInstance : Nonempty ((rationalPrime q).primesOver (𝓞 K)))
  have hn : Ideal.absNorm P.val = q := by
    rw [← Ideal.pow_inertiaDeg q P.val,
      ← Ideal.inertiaDegIn_eq_inertiaDeg (rationalPrime q) P.val Gal(K/ℚ), hf, pow_one]
  have hc : Nat.card (𝓞 K ⧸ P.val) = q := by
    rw [Ideal.absNorm_apply, Submodule.cardQuot_apply] at hn
    exact hn
  letI : Finite (𝓞 K ⧸ P.val) :=
    Nat.finite_of_card_ne_zero (by rw [hc]; exact hq.out.ne_zero)
  letI : Fintype (𝓞 K ⧸ P.val) := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card] at hc
  let e := ZMod.ringEquivOfPrime (𝓞 K ⧸ P.val) hq.out hc
  exact ⟨e.symm.toRingHom.comp (Ideal.Quotient.mk P.val)⟩

private theorem field_facts (K : Type) [Field K] [NumberField K]
    {m n q : ℕ} {A : Algebra ℚ K} {M : Module ℚ K}
    (sf : @Polynomial.IsSplittingField ℚ K _ _ A (kummerPolynomial m n))
    (hm : 2 ≤ m) (hn : 1 ≤ n) (hq : q.Prime) :
    0 < (rationalPrime q).inertiaDegIn (𝓞 K) ∧
    ((rationalPrime q).primesOver (𝓞 K)).ncard ≤ @Module.finrank ℚ K _ _ M ∧
    (((rationalPrime q).primesOver (𝓞 K)).ncard = @Module.finrank ℚ K _ _ M →
      (rationalPrime q).inertiaDegIn (𝓞 K) = 1) ∧
    ((rationalPrime q).inertiaDegIn (𝓞 K) = 1 → ES.splitTest m n q) := by
  rw [Subsingleton.elim M (fieldRatModule K)]
  rw [Subsingleton.elim A (fieldRatAlgebra K)] at sf
  clear A M
  letI : Polynomial.IsSplittingField ℚ K (kummerPolynomial m n) := sf
  letI : Normal ℚ K := Normal.of_isSplittingField (kummerPolynomial m n)
  letI : IsGalois ℚ K := ⟨⟩
  letI : Fact q.Prime := ⟨hq⟩
  have hid := Ideal.ncard_primesOver_mul_ramificationIdxIn_mul_inertiaDegIn
    (rationalPrime q) (𝓞 K) Gal(K/ℚ)
  rw [IsGalois.card_aut_eq_finrank] at hid
  have hpos : 0 < Module.finrank ℚ K := Module.finrank_pos
  refine ⟨?_, SC.prime_count_le K q, ?_, ?_⟩
  · apply Nat.pos_of_ne_zero
    intro hzero
    rw [hzero, mul_zero, mul_zero] at hid
    exact hpos.ne hid
  · intro he
    rw [he] at hid
    have hef : (rationalPrime q).ramificationIdxIn (𝓞 K) *
        (rationalPrime q).inertiaDegIn (𝓞 K) = 1 :=
      Nat.mul_left_cancel hpos (hid.trans (mul_one _).symm)
    apply Nat.dvd_one.mp
    rw [← hef]
    exact dvd_mul_left _ _
  · intro hf
    obtain ⟨r⟩ := residue_map K q hf
    have hm0 : 0 < m := by omega
    obtain ⟨h₂, h₁⟩ := SC.factors_split (K := K) (m := m) (n := n) hm0 hn
    refine ⟨hq, ?_, ?_⟩
    · have h := SC.reduce_split K (d := 2) hm0 (by simpa only [Nat.cast_two] using h₂) r
      simpa only [Nat.cast_two] using h
    · have h := SC.reduce_split K (k := n) (d := 1) hn
        (by simpa only [Nat.cast_one] using h₁) r
      simpa only [Nat.cast_one] using h

theorem local_facts {m n q : ℕ} (hm : 2 ≤ m) (hn : 1 ≤ n) (hq : q.Prime) :
    0 < inertiaDegree m n q ∧ primesAbove m n q ≤ ES.degreeK m n ∧
    (ES.fullySplit m n q → inertiaDegree m n q = 1) ∧
    (m < q → n < q → inertiaDegree m n q = 1 → ES.fullySplit m n q) := by
  obtain ⟨hpos, hle, hforward, htest⟩ := field_facts (ES.KField m n) (M := inferInstance)
    (Polynomial.IsSplittingField.splittingField (kummerPolynomial m n)) hm hn hq
  refine ⟨hpos, hle, fun hs => hforward hs.2, ?_⟩
  intro hmq hnq hf
  exact (SC.split_iff_fullySplit hm hn hmq hnq).mp (htest hf)

end FrontierPrime.UC
end
