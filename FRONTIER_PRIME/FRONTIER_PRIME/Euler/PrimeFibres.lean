import FRONTIER_PRIME.Euler.IdealSeries
import Mathlib.NumberTheory.RamificationInertia.Galois
import Mathlib.RingTheory.Ideal.Int

/-! Group the finite product over prime ideals according to the rational
prime below each ideal. Ramified primes are included once per prime ideal. -/

noncomputable section
namespace FrontierPrime.EP
open Filter NumberField
open scoped Classical
set_option autoImplicit false

variable (K : Type) [Field K] [NumberField K]

abbrev f (q : ℕ) : ℕ :=
  (Ideal.span {(q : ℤ)} : Ideal ℤ).inertiaDegIn (𝓞 K)

abbrev g (q : ℕ) : ℕ :=
  ((Ideal.span {(q : ℤ)} : Ideal ℤ).primesOver (𝓞 K)).ncard

def primeFibre (q : ℕ) : Finset (Ideal (𝓞 K)) :=
  IsDedekindDomain.primesOverFinset (Ideal.span {(q : ℤ)}) (𝓞 K)

def T (S : Finset ℕ) : Finset (Ideal (𝓞 K)) :=
  (S.filter Nat.Prime).biUnion (primeFibre K)

private theorem below_ne_bot {q : ℕ} (hq : q.Prime) :
    (Ideal.span {(q : ℤ)} : Ideal ℤ) ≠ ⊥ :=
  Ideal.span_singleton_eq_bot.not.mpr (Int.natCast_ne_zero.mpr hq.ne_zero)

theorem mem_primeFibre {q : ℕ} (hq : q.Prime) {P : Ideal (𝓞 K)} :
    P ∈ primeFibre K q ↔ P ∈ (Ideal.span {(q : ℤ)} : Ideal ℤ).primesOver (𝓞 K) := by
  letI : Fact q.Prime := ⟨hq⟩
  exact IsDedekindDomain.mem_primesOverFinset_iff (below_ne_bot hq) (𝓞 K)

theorem prime_of_mem_T {S : Finset ℕ} {P : Ideal (𝓞 K)} (hP : P ∈ T K S) : Prime P := by
  obtain ⟨q, hq, hp⟩ := Finset.mem_biUnion.mp hP
  have h := (Finset.mem_filter.mp hq).2
  exact Ideal.prime_of_mem_primesOver (below_ne_bot h) ((mem_primeFibre K h).mp hp)

theorem fibre_disjoint {q r : ℕ} (hq : q.Prime) (hr : r.Prime) (hne : q ≠ r) :
    Disjoint (primeFibre K q) (primeFibre K r) := by
  apply Finset.disjoint_left.mpr
  intro P hP hP'
  obtain ⟨_, ⟨heq⟩⟩ := (mem_primeFibre K hq).mp hP
  obtain ⟨_, ⟨her⟩⟩ := (mem_primeFibre K hr).mp hP'
  have eq := heq.trans her.symm
  apply hne
  simpa [Ideal.absNorm_span_natCast] using congrArg (fun I : Ideal ℤ => Ideal.absNorm I) eq

theorem eventually_mem_T {P : Ideal (𝓞 K)} (hP : Prime P) :
    ∀ᶠ S : Finset ℕ in atTop, P ∈ T K S := by
  letI : P.IsPrime := Ideal.isPrime_of_prime hP
  letI : NeZero P := ⟨hP.ne_zero⟩
  let q := Ideal.absNorm (P.under ℤ)
  have hq : q.Prime := Nat.absNorm_under_prime P
  have hp : P ∈ primeFibre K q :=
    (mem_primeFibre K hq).mpr ⟨inferInstance, Int.liesOver_span_absNorm P⟩
  filter_upwards [eventually_ge_atTop ({q} : Finset ℕ)] with S hS
  exact Finset.mem_biUnion.mpr
    ⟨q, Finset.mem_filter.mpr ⟨Finset.singleton_subset_iff.mp hS, hq⟩, hp⟩

theorem card_primeFibre {q : ℕ} (hq : q.Prime) : (primeFibre K q).card = g K q := by
  have he : (↑(primeFibre K q) : Set (Ideal (𝓞 K))) =
      (Ideal.span {(q : ℤ)} : Ideal ℤ).primesOver (𝓞 K) := by
    ext P
    exact mem_primeFibre K hq
  rw [g, ← Set.ncard_coe_finset, he]

variable [IsGalois ℚ K]

theorem weight_primeFibre (z : ℂ) {q : ℕ} (hq : q.Prime)
    {P : Ideal (𝓞 K)} (hP : P ∈ primeFibre K q) :
    weight K z P = Complex.exp (-(f K q : ℂ) * (Real.log q : ℂ) * z) := by
  letI : Fact q.Prime := ⟨hq⟩
  have hp := (mem_primeFibre K hq).mp hP
  letI : P.IsPrime := hp.1
  letI : P.LiesOver (Ideal.span {(q : ℤ)}) := hp.2
  have hnorm : Ideal.absNorm P = q ^ f K q := by
    rw [f, ← Ideal.pow_inertiaDeg q P,
      ← Ideal.inertiaDegIn_eq_inertiaDeg (Ideal.span {(q : ℤ)}) P Gal(K/ℚ)]
  have hn : q ^ f K q ≠ 0 := pow_ne_zero _ hq.ne_zero
  rw [weight, hnorm, LSeries.term_of_ne_zero hn, one_div,
    Complex.cpow_def_of_ne_zero (Nat.cast_ne_zero.mpr hn), ← Complex.natCast_log,
    ← Complex.exp_neg, Nat.cast_pow, Real.log_pow, Complex.ofReal_mul, Complex.ofReal_natCast,
    neg_mul, neg_mul]

theorem prod_T (S : Finset ℕ) (z : ℂ) :
    (∏ P ∈ T K S, (1 - weight K z P)) =
      ∏ q ∈ S, if q.Prime then
        (1 - Complex.exp (-(f K q : ℂ) * (Real.log q : ℂ) * z)) ^ g K q else 1 := by
  have hd : Set.PairwiseDisjoint (↑(S.filter Nat.Prime)) (primeFibre K) := by
    intro q hq r hr hne
    exact fibre_disjoint K (Finset.mem_filter.mp hq).2 (Finset.mem_filter.mp hr).2 hne
  rw [T, Finset.prod_biUnion hd, ← Finset.prod_filter]
  refine Finset.prod_congr rfl fun q hq => ?_
  have hp := (Finset.mem_filter.mp hq).2
  rw [← card_primeFibre K hp, ← Finset.prod_const]
  exact Finset.prod_congr rfl fun P hP => congrArg (fun x : ℂ => 1 - x)
    (weight_primeFibre K z hp hP)

end FrontierPrime.EP
end
