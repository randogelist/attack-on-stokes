import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWX03Pole
import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWXHeckePlaceTraces
import Mathlib.NumberTheory.NumberField.Discriminant.Different
import Mathlib.NumberTheory.RamificationInertia.Unramified

/-!
# WX-03. Detecting complete splitting by the first coefficient

The number of places of norm p is at most the field degree. Equality
forces every local product e f to be one. This works even for a field
which is not Galois over the rationals.
-/

set_option autoImplicit false
noncomputable section

namespace Secondgen.Admission.OddURH.WX03.Descent

open NumberField Ideal IsDedekindDomain Cyclotomic
open scoped Classical

local instance (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩

variable (K : Type) [Field K] [NumberField K] (p : Nat.Primes)

def primeCount : ℕ := (WX01.PlaceLog.atNorm K p.val).card

def Split : Prop :=
  ∀ Q : ↥(Above K p), Q.val.ramificationIdx ℤ = 1 ∧ Q.val.inertiaDeg ℤ = 1

private theorem count_le :
    primeCount K p ≤ Fintype.card ↥(Above K p) := by
  let V := WX01.PlaceLog.atNorm K p.val
  have over (v : ↥V) : v.val.asIdeal.LiesOver (below p) := by
    have hv : WX01.PlaceLog.index (v.val, 0) = p.val ^ 1 := by
      simpa only [WX01.PlaceLog.index, Nat.zero_add, pow_one] using
        WX01.PlaceLog.mem_atNorm.mp v.property
    have he := (WX01.PlaceLog.over_power p.property hv).1
    unfold below
    rw [← he]
    exact Int.liesOver_span_absNorm v.val.asIdeal
  let f : ↥V → ↥(Above K p) := fun v => ⟨v.val.asIdeal, v.val.isPrime, over v⟩
  have hi : Function.Injective f := fun _ _ h => Subtype.ext (HeightOneSpectrum.ext
    (congrArg (fun Q : ↥(Above K p) => Q.val) h))
  simpa only [primeCount, V, Fintype.card_coe] using Fintype.card_le_of_injective f hi

private theorem count_ge (h : Split K p) :
    Fintype.card ↥(Above K p) ≤ primeCount K p := by
  let v (Q : ↥(Above K p)) : WX02.Place K :=
    ⟨Q.val, Q.property.1, Ideal.ne_bot_of_mem_primesOver
      (show below p ≠ ⊥ by simpa [below] using p.property.ne_zero) Q.property⟩
  have hv (Q : ↥(Above K p)) : v Q ∈ WX01.PlaceLog.atNorm K p.val := by
    rw [WX01.PlaceLog.mem_atNorm]
    change Ideal.absNorm Q.val = p.val
    rw [← Ideal.pow_inertiaDeg p.val Q.val, (h Q).2, pow_one]
  let f : ↥(Above K p) → ↥(WX01.PlaceLog.atNorm K p.val) := fun Q => ⟨v Q, hv Q⟩
  have hi : Function.Injective f := by
    intro Q R he
    exact Subtype.ext (congrArg (fun x : ↥(WX01.PlaceLog.atNorm K p.val) => x.val.asIdeal) he)
  simpa only [primeCount, Fintype.card_coe] using Fintype.card_le_of_injective f hi

private theorem fundamental :
    (∑ Q : ↥(Above K p), Q.val.ramificationIdx ℤ * Q.val.inertiaDeg ℤ) =
      Module.finrank ℚ K := by
  rw [← RingOfIntegers.rank K]
  exact Ideal.sum_ramification_inertia_eq_finrank (below p) (𝓞 K)

theorem split_iff : Split K p ↔ primeCount K p = Module.finrank ℚ K := by
  have hcard : (∑ _Q : ↥(Above K p), (1 : ℕ)) = Fintype.card ↥(Above K p) := by simp
  constructor
  · intro h
    refine (le_antisymm (count_le K p) (count_ge K p h)).trans ?_
    rw [← hcard, ← fundamental K p]
    exact Finset.sum_congr rfl fun Q _ => by rw [(h Q).1, (h Q).2, one_mul]
  · intro h Q
    have hpos (R : ↥(Above K p)) : 1 ≤ R.val.ramificationIdx ℤ * R.val.inertiaDeg ℤ :=
      Nat.mul_pos (R.val.ramificationIdx_pos ℤ) (R.val.inertiaDeg_pos ℤ)
    have he : Q.val.ramificationIdx ℤ * Q.val.inertiaDeg ℤ = 1 := by
      by_contra hn
      have ht := Finset.sum_lt_sum (s := Finset.univ) (fun R _ => hpos R)
        ⟨Q, Finset.mem_univ _, lt_of_le_of_ne (hpos Q) (Ne.symm hn)⟩
      rw [hcard, fundamental K p, ← h] at ht
      exact (count_le K p).not_gt ht
    exact ⟨Nat.dvd_one.mp ⟨_, he.symm⟩, Nat.dvd_one.mp ⟨_, he.symm.trans (mul_comm _ _)⟩⟩

section Galois

variable [IsGalois ℚ K]

theorem split_galois : Split K p ↔
    Pole.degree K p = 1 ∧ (below p).ramificationIdxIn (𝓞 K) = 1 := by
  constructor
  · intro h
    obtain ⟨Q⟩ := (inferInstance : Nonempty ↥(Above K p))
    rw [Pole.degree, inertiaDegIn_eq_inertiaDeg (below p) Q.val Gal(K/ℚ),
      ramificationIdxIn_eq_ramificationIdx (below p) Q.val Gal(K/ℚ)]
    exact (h Q).symm
  · rintro ⟨hf, he⟩ Q
    rw [← ramificationIdxIn_eq_ramificationIdx (below p) Q.val Gal(K/ℚ),
      ← inertiaDegIn_eq_inertiaDeg (below p) Q.val Gal(K/ℚ)]
    exact ⟨he, hf⟩

theorem split_of_degree_one (hd : ¬ p.val ∣ (discr K).natAbs)
    (hf : Pole.degree K p = 1) : Split K p := by
  have hp : Prime (p.val : ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa using p.property)
  have hu : Algebra.IsUnramifiedIn (𝓞 K) (below p) :=
    (not_dvd_discr_iff_isUnramifiedIn K (𝓞 K) hp).mp fun h =>
      hd (by simpa using Int.natAbs_dvd_natAbs.mpr h)
  intro Q
  refine ⟨hu.ramificationIdx_eq_one Q.property.2, ?_⟩
  rw [← inertiaDegIn_eq_inertiaDeg (below p) Q.val Gal(K/ℚ)]
  exact hf

/-- Use the pole comparison twice on the same field. If no good prime
has degree one then the forbidden implication is vacuous. -/
theorem degree_one_outside (S : Finset Nat.Primes) :
    ∃ p ∉ S, Pole.degree K p = 1 := by
  by_contra! h
  exact Pole.obstruction K K S fun p hp hf => (h p hp hf).elim

end Galois

end Secondgen.Admission.OddURH.WX03.Descent

end
