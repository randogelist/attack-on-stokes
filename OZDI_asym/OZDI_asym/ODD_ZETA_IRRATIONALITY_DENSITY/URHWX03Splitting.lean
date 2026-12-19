import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWXDedekindEuler
import Mathlib.NumberTheory.NumberField.Cyclotomic.Ideal
import Mathlib.RingTheory.Ideal.Int
import Mathlib.Topology.Algebra.InfiniteSum.Constructions

/-!
# WX-03. Grouping the Dedekind Euler product by rational primes

For Galois number fields group WX02.full_euler by contraction to ℤ.
For cyclotomic fields compute the residue degree and number of primes
from the part of the level prime to p. This includes p dividing the level.
-/

set_option autoImplicit false
noncomputable section

namespace Secondgen.Admission.OddURH.WX03.Cyclotomic

open Ideal NumberField IsDedekindDomain
open scoped Classical

local instance (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩

abbrev below (p : Nat.Primes) : Ideal ℤ := Ideal.span {(p.val : ℤ)}

variable (K : Type) [Field K] [NumberField K]

abbrev Above (p : Nat.Primes) := (below p).primesOver (𝓞 K)

private def flatten (t : Σ p : Nat.Primes, ↥(Above K p)) : WX02.Place K :=
  ⟨t.2.val, t.2.property.1, Ideal.ne_bot_of_mem_primesOver
    (show below t.1 ≠ ⊥ by simpa [below] using t.1.property.ne_zero) t.2.property⟩

/-- Each nonzero prime ideal occurs in exactly one fiber. -/
private theorem flatten_bijective : Function.Bijective (flatten K) := by
  constructor
  · rintro ⟨p, P⟩ ⟨q, Q⟩ he
    have h : P.val = Q.val := congrArg (fun v : WX02.Place K => v.asIdeal) he
    have hb : below p = below q :=
      (P.val.over_def (below p)).trans
        ((congrArg (Ideal.under ℤ) h).trans (Q.val.over_def (below q)).symm)
    have hpq : p = q := by
      apply Subtype.ext
      simpa [below, Ideal.absNorm_span_natCast] using congrArg Ideal.absNorm hb
    subst q
    have : P = Q := Subtype.ext h
    rw [this]
  · intro v
    let _ : NeZero v.asIdeal := ⟨v.ne_bot⟩
    let p : Nat.Primes := ⟨(v.asIdeal.under ℤ).absNorm, Nat.absNorm_under_prime v.asIdeal⟩
    have hv : v.asIdeal.LiesOver (below p) := Int.liesOver_span_absNorm v.asIdeal
    exact ⟨⟨p, ⟨v.asIdeal, v.isPrime, hv⟩⟩, rfl⟩

private theorem norm_power (p r : ℕ) (s : ℂ) :
    ((p ^ r : ℕ) : ℂ) ^ (-s) = ((p : ℂ) ^ (-s)) ^ r := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [pow_succ p r, Nat.cast_mul, Complex.natCast_mul_natCast_cpow, ih, pow_succ]

def block (p : Nat.Primes) (s : ℂ) : ℂ :=
  ((1 - ((p.val : ℂ) ^ (-s)) ^ (below p).inertiaDegIn (𝓞 K))⁻¹) ^ (Above K p).ncard

/-- No ordering of the prime ideals or truncation by norm is assumed. -/
theorem grouped_euler [IsGalois ℚ K] {s : ℂ} (hs : 1 < s.re) :
    HasProd (fun p : Nat.Primes => block K p s) (dedekindZeta K s) := by
  let e := Equiv.ofBijective (flatten K) (flatten_bijective K)
  let F : WX02.Place K → ℂ := fun v => (1 - WX02.idealTerm s v.asIdeal)⁻¹
  have ht : HasProd (F ∘ e) (dedekindZeta K s) :=
    (e.hasProd_iff (f := F)).mpr (WX02.full_euler K hs)
  refine ht.sigma ?_
  intro p
  let r := (below p).inertiaDegIn (𝓞 K)
  let b := (1 - ((p.val : ℂ) ^ (-s)) ^ r)⁻¹
  have he : (fun P : ↥(Above K p) => (F ∘ e) ⟨p, P⟩) = fun _ => b := by
    funext P
    change (1 - ((Ideal.absNorm P.val : ℂ) ^ (-s)))⁻¹ =
      (1 - ((p.val : ℂ) ^ (-s)) ^ (below p).inertiaDegIn (𝓞 K))⁻¹
    rw [← Ideal.pow_inertiaDeg p.val P.val, norm_power,
      Ideal.inertiaDegIn_eq_inertiaDeg (below p) P.val Gal(K/ℚ)]
  rw [he]
  change HasProd (fun _ : ↥(Above K p) => b) (b ^ (Above K p).ncard)
  simpa only [Finset.prod_const, Finset.card_univ, Set.fintypeCard_eq_ncard] using
    (hasProd_fintype (fun _ : ↥(Above K p) => b))

/-- The factor φ(p^k) from ramification cancels the same factor in
the field degree. The remaining degree is the number of unramified
characters, counted with their Frobenius multiplicities. -/
theorem splitting (n : ℕ) [NeZero n] [IsCyclotomicExtension {n} ℚ K] (p : Nat.Primes) :
    let m := n / p.val ^ n.factorization p.val
    (below p).inertiaDegIn (𝓞 K) = orderOf (p.val : ZMod m) ∧
      orderOf (p.val : ZMod m) * (Above K p).ncard = m.totient := by
  let _ : IsGalois ℚ K := IsCyclotomicExtension.isGalois {n} ℚ K
  let m := n / p.val ^ n.factorization p.val
  have hcop : p.val.Coprime m := Nat.coprime_ordCompl p.property (NeZero.ne n)
  have hp : ¬ p.val ∣ m := p.property.coprime_iff_not_dvd.mp hcop
  have hn : n = p.val ^ n.factorization p.val * m :=
    (Nat.ordProj_mul_ordCompl_eq_self n p.val).symm
  have hmain := Ideal.ncard_primesOver_mul_ramificationIdxIn_mul_inertiaDegIn
    (below p) (𝓞 K) Gal(K/ℚ)
  rw [IsGalois.card_aut_eq_finrank, IsCyclotomicExtension.Rat.finrank n K] at hmain
  change (below p).inertiaDegIn (𝓞 K) = orderOf (p.val : ZMod m) ∧
    orderOf (p.val : ZMod m) * (Above K p).ncard = m.totient
  cases h : n.factorization p.val with
  | zero =>
    rw [h, pow_zero, one_mul] at hn
    have hpn : ¬ p.val ∣ n := by rwa [hn]
    have hr := IsCyclotomicExtension.Rat.inertiaDegIn_eq_of_not_dvd (m := n) p.val K hpn
    have he := IsCyclotomicExtension.Rat.ramificationIdxIn_eq_of_not_dvd (m := n) p.val K hpn
    rw [he, one_mul, hr] at hmain
    rw [← hn]
    exact ⟨hr, (mul_comm _ _).trans hmain⟩
  | succ k =>
    rw [h] at hn
    have hr := IsCyclotomicExtension.Rat.inertiaDegIn_eq n K hn hp
    have he := IsCyclotomicExtension.Rat.ramificationIdxIn_eq n K hn hp
    have ht : n.totient = (p.val ^ (k + 1)).totient * m.totient := by
      rw [hn, Nat.totient_mul (hcop.pow_left _)]
    rw [he, hr, ← Nat.totient_prime_pow_succ p.property k, ht] at hmain
    refine ⟨hr, Nat.mul_left_cancel (Nat.totient_pos.mpr (pow_pos p.property.pos (k + 1))) ?_⟩
    exact (by ac_rfl : (p.val ^ (k + 1)).totient *
      (orderOf (p.val : ZMod m) * (Above K p).ncard) =
      (Above K p).ncard * ((p.val ^ (k + 1)).totient * orderOf (p.val : ZMod m))).trans hmain

end Secondgen.Admission.OddURH.WX03.Cyclotomic

end
