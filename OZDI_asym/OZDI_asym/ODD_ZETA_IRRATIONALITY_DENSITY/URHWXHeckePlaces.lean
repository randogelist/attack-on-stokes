import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWXDedekindEuler
import Mathlib.NumberTheory.RamificationInertia.Inertia
import Mathlib.RingTheory.RamificationInertia.Basic
import Mathlib.RingTheory.Ideal.Int
import Mathlib.Data.Nat.Factorization.PrimePow
import Mathlib.Data.Set.Card

/-!
# WX-01. The rational indices of prime-ideal logarithms

A local logarithm contributes once for each positive power of a place.
At a fixed integer index there is at most one exponent per place, but
there may be several distinct places, even with identical norms.
-/

set_option autoImplicit false
noncomputable section

namespace Secondgen.Admission.OddURH.WX01.PlaceLog

open NumberField IsDedekindDomain WX02
open scoped Classical

variable {K : Type} [Field K] [NumberField K]

def below (v : Place K) : ℕ := Ideal.absNorm (Ideal.under ℤ v.asIdeal)

theorem below_prime (v : Place K) : (below v).Prime := by
  let _ : NeZero v.asIdeal := ⟨v.ne_bot⟩
  exact Nat.absNorm_under_prime v.asIdeal

theorem norm_gt_one (v : Place K) : 1 < Ideal.absNorm v.asIdeal := by
  have h0 := mt Ideal.absNorm_eq_zero_iff.mp v.ne_bot
  have h1 := mt Ideal.absNorm_eq_one_iff.mp v.isPrime.ne_top
  omega

/-- The second coordinate starts at zero, as in the logarithm series. -/
def index (x : Place K × ℕ) : ℕ := Ideal.absNorm x.1.asIdeal ^ (x.2 + 1)

private theorem decomposition (x : Place K × ℕ) :
    ∃ d : ℕ, 0 < d ∧ index x = below x.1 ^ (d * (x.2 + 1)) := by
  let _ : x.1.asIdeal.LiesOver (Ideal.span {(below x.1 : ℤ)}) :=
    Int.liesOver_span_absNorm x.1.asIdeal
  let d := (Ideal.span {(below x.1 : ℤ)}).inertiaDeg' x.1.asIdeal
  have h : Ideal.absNorm x.1.asIdeal = below x.1 ^ d :=
    Ideal.absNorm_eq_pow_inertiaDeg' x.1.asIdeal (below_prime x.1)
  have hd : d ≠ 0 := by
    intro he
    rw [he, pow_zero] at h
    exact (norm_gt_one x.1).ne' h
  exact ⟨d, Nat.pos_of_ne_zero hd, by rw [index, h, pow_mul]⟩

theorem index_primePower (x : Place K × ℕ) : IsPrimePow (index x) := by
  obtain ⟨d, hd, he⟩ := decomposition x
  exact (isPrimePow_nat_iff _).mpr
    ⟨below x.1, d * (x.2 + 1), below_prime _, Nat.mul_pos hd (Nat.succ_pos _), he.symm⟩

theorem over_power {x : Place K × ℕ} {p m : ℕ} (hp : p.Prime)
    (h : index x = p ^ m) : below x.1 = p ∧ x.2 + 1 ≤ m := by
  obtain ⟨d, hd, he⟩ := decomposition x
  have hb := below_prime x.1
  have hdvd : below x.1 ∣ p ^ m := by
    rw [← h, he]
    exact dvd_pow_self _ (Nat.mul_pos hd (Nat.succ_pos _)).ne'
  have heq := (Nat.prime_dvd_prime_iff_eq hb hp).mp (hb.dvd_of_dvd_pow hdvd)
  rw [heq] at he
  have hm := Nat.pow_right_injective hp.two_le (he.symm.trans h)
  exact ⟨heq, (Nat.le_mul_of_pos_left _ hd).trans hm.le⟩

private theorem ideal_inj (n : ℕ) :
    Set.InjOn (fun x : Place K × ℕ => x.1.asIdeal) {x | index x = n} := by
  rintro ⟨v, j⟩ (hj : index (v, j) = n) ⟨w, k⟩ (hk : index (w, k) = n) h
  have hv : v = w := HeightOneSpectrum.ext h
  subst w
  have he : j + 1 = k + 1 :=
    Nat.pow_right_injective (norm_gt_one v) (show Ideal.absNorm v.asIdeal ^ (j + 1) =
      Ideal.absNorm v.asIdeal ^ (k + 1) from hj.trans hk.symm)
  exact Prod.ext rfl (Nat.succ.inj he)

/-- Count each prime ideal once, including at a ramified prime. -/
private theorem over_bound (P : Ideal ℤ) [P.IsMaximal] :
    (P.primesOver (𝓞 K)).ncard ≤ Module.finrank ℚ K := by
  rw [← Set.fintypeCard_eq_ncard, ← RingOfIntegers.rank K,
    ← Ideal.sum_ramification_inertia_eq_finrank P (𝓞 K),
    ← Finset.card_univ, Finset.card_eq_sum_ones]
  refine Finset.sum_le_sum fun q _ => ?_
  exact Nat.mul_pos (q.val.ramificationIdx_pos ℤ) (q.val.inertiaDeg_pos ℤ)

private theorem fiber_bound (K : Type) [Field K] [NumberField K] (n : ℕ) :
    {x : Place K × ℕ | index x = n}.Finite ∧
    {x : Place K × ℕ | index x = n}.ncard ≤ Module.finrank ℚ K := by
  by_cases hn : IsPrimePow n
  · obtain ⟨p, m, hp, _, rfl⟩ := (isPrimePow_nat_iff n).mp hn
    let _ : Fact p.Prime := ⟨hp⟩
    let P := Ideal.span {(p : ℤ)}
    have hm : Set.MapsTo (fun x : Place K × ℕ => x.1.asIdeal)
        {x | index x = p ^ m} (P.primesOver (𝓞 K)) := by
      intro x hx
      refine ⟨x.1.isPrime, ?_⟩
      change x.1.asIdeal.LiesOver (Ideal.span {(p : ℤ)})
      rw [← (over_power hp (x := x) hx).1]
      exact Int.liesOver_span_absNorm x.1.asIdeal
    have hf := IsDedekindDomain.primesOver_finite P (𝓞 K)
    exact ⟨Set.Finite.of_injOn hm (ideal_inj _) hf,
      (Set.ncard_le_ncard_of_injOn (fun x : Place K × ℕ => x.1.asIdeal)
        (fun _ hx => hm hx) (ideal_inj (p ^ m)) hf).trans (over_bound (K := K) P)⟩
  · have he : {x : Place K × ℕ | index x = n} = ∅ := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.notMem_empty, iff_false]
      exact fun h => hn (h ▸ index_primePower x)
    simp [he]

def powers (K : Type) [Field K] [NumberField K] (n : ℕ) : Finset (Place K × ℕ) :=
  (fiber_bound K n).1.toFinset

@[simp] theorem mem_powers {n : ℕ} {x : Place K × ℕ} :
    x ∈ powers K n ↔ index x = n := by simp [powers]

theorem card_powers (K : Type) [Field K] [NumberField K] (n : ℕ) :
    (powers K n).card ≤ Module.finrank ℚ K := by
  rw [powers, ← Set.ncard_eq_toFinset_card _ (fiber_bound K n).1]
  exact (fiber_bound K n).2

theorem tsum_fiber (n : ℕ) {E : Type} [NormedAddCommGroup E] (f : Place K × ℕ → E) :
    ∑' x : {x : Place K × ℕ // index x = n}, f x.val = ∑ x ∈ powers K n, f x := by
  refine (tsum_congr_subtype f (P := fun x => index x = n) (Q := fun x => x ∈ powers K n)
    (fun _ => mem_powers.symm)).trans ?_
  exact Finset.tsum_subtype (powers K n) f

theorem finite_fiber (K : Type) [Field K] [NumberField K] (n : ℕ) :
    {x : Place K × ℕ | index x = n}.Finite :=
  (fiber_bound K n).1

def weight (a : Place K → ℂ) (x : Place K × ℕ) : ℂ :=
  a x.1 ^ (x.2 + 1) / ((x.2 : ℂ) + 1)

def coeff (a : Place K → ℂ) (n : ℕ) : ℂ := ∑ x ∈ powers K n, weight a x

theorem weight_le {a : Place K → ℂ} (ha : ∀ v, ‖a v‖ ≤ 1) (x : Place K × ℕ) :
    ‖weight a x‖ ≤ 1 := by
  rw [weight, norm_div, norm_pow, ← Nat.cast_add_one, Complex.norm_natCast]
  have h : (1 : ℝ) ≤ ((x.2 + 1 : ℕ) : ℝ) := by simp
  exact div_le_one_of_le₀ ((pow_le_one₀ (norm_nonneg _) (ha _)).trans h)
    (zero_le_one.trans h)

theorem coeff_le {a : Place K → ℂ} (ha : ∀ v, ‖a v‖ ≤ 1) (n : ℕ) :
    ‖coeff a n‖ ≤ (Module.finrank ℚ K : ℝ) := by
  calc
    _ ≤ ∑ x ∈ powers K n, ‖weight a x‖ := norm_sum_le _ _
    _ ≤ ∑ _x ∈ powers K n, (1 : ℝ) := Finset.sum_le_sum fun x _ => weight_le ha x
    _ ≤ _ := by
      rw [Finset.sum_const, nsmul_eq_mul, mul_one]
      exact_mod_cast card_powers K n

theorem coeff_vanish (a : Place K → ℂ) {n : ℕ} (hn : ¬IsPrimePow n) :
    coeff a n = 0 := by
  refine Finset.sum_eq_zero fun x hx => False.elim (hn ?_)
  exact (mem_powers.mp hx) ▸ index_primePower x

#print axioms card_powers
#print axioms coeff_le
#print axioms coeff_vanish

end Secondgen.Admission.OddURH.WX01.PlaceLog

end
