import CollatzDeltaOne.PrimeTransfer.Agreement.RootCriterion

/-! No sieve hypothesis is needed to get arbitrarily large harmonic mass.
The four generic factor lemmas are from attack-on-primes/PrimeSeedAdmissibility.lean
at 2c3f98d389c222d83b460e896d1293f039b49034, isolated from the record seed.
The definition of a root follows attack-on-primes/PrimeRootDecomposition.lean. -/
noncomputable section
namespace CollatzDeltaOne.PrimeTransfer.Agreement
open Finset Filter Topology
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1500000

def step (p : ℕ) : ℕ := (mersenne p).minFac
def Root (q : ℕ) : Prop :=
  Nat.Prime q ∧ 3 ≤ q ∧ ¬ ∃ p : ℕ, Nat.Prime p ∧ 3 ≤ p ∧ step p = q

/-- A prime factor of a prime-exponent Mersenne number has exact order `p`
for the residue of `2`, and hence `p` divides the predecessor of the factor. -/
theorem prime_factor_order_and_pred_dvd
    {p q : ℕ} (hp : Nat.Prime p) (hq : Nat.Prime q)
    (hdiv : q ∣ mersenne p) :
    orderOf (2 : ZMod q) = p ∧ p ∣ q - 1 := by
  letI : Fact (Nat.Prime p) := ⟨hp⟩
  letI : Fact (Nat.Prime q) := ⟨hq⟩
  have hcast : ((mersenne p : ℕ) : ZMod q) = 0 :=
    (ZMod.natCast_eq_zero_iff (mersenne p) q).mpr hdiv
  have hpow : (2 : ZMod q) ^ p = 1 := by
    calc
      (2 : ZMod q) ^ p = ((2 ^ p : ℕ) : ZMod q) := by simp
      _ = ((mersenne p + 1 : ℕ) : ZMod q) :=
        congrArg (fun n : ℕ => (n : ZMod q)) (succ_mersenne p).symm
      _ = ((mersenne p : ℕ) : ZMod q) + 1 := by
        simp only [Nat.cast_add, Nat.cast_one]
      _ = 1 := by rw [hcast, zero_add]
  have htwo_ne_zero : (2 : ZMod q) ≠ 0 := by
    intro hzero
    rw [hzero, zero_pow hp.ne_zero] at hpow
    exact zero_ne_one hpow
  have htwo_ne_one : (2 : ZMod q) ≠ 1 := by
    intro hone
    have hcancel : (1 : ZMod q) + 1 = (1 : ZMod q) + 0 := by
      simpa only [one_add_one_eq_two, add_zero] using hone
    exact one_ne_zero (add_left_cancel hcancel)
  have horder : orderOf (2 : ZMod q) = p :=
    orderOf_eq_prime hpow htwo_ne_one
  refine ⟨horder, ?_⟩
  simpa only [horder] using ZMod.orderOf_dvd_card_sub_one htwo_ne_zero

/-- Every prime factor is larger than the prime exponent, including `p = 2`. -/
theorem prime_factor_gt
    {p q : ℕ} (hp : Nat.Prime p) (hq : Nat.Prime q)
    (hdiv : q ∣ mersenne p) : p < q := by
  have hpred := (prime_factor_order_and_pred_dvd hp hq hdiv).2
  have hq_two : 2 ≤ q := hq.two_le
  have hpred_pos : 0 < q - 1 := by omega
  have hle : p ≤ q - 1 := Nat.le_of_dvd hpred_pos hpred
  omega

/-- Odd prime exponents force prime divisors into the progression `1 mod 2*p`. -/
theorem prime_factor_two_mul_dvd
    {p q : ℕ} (hp : Nat.Prime p) (hp_three : 3 ≤ p)
    (hq : Nat.Prime q) (hdiv : q ∣ mersenne p) : 2 * p ∣ q - 1 := by
  have hgt : p < q := prime_factor_gt hp hq hdiv
  have hq_ne_two : q ≠ 2 := by omega
  have htwo_dvd : 2 ∣ q - 1 := (hq.even_sub_one hq_ne_two).two_dvd
  have hp_dvd : p ∣ q - 1 := (prime_factor_order_and_pred_dvd hp hq hdiv).2
  exact Nat.Prime.dvd_mul_of_dvd_ne (by omega : 2 ≠ p)
    Nat.prime_two hp htwo_dvd hp_dvd

/-- Quantitative lower bound for every prime divisor. -/
theorem prime_factor_lower_bound
    {p q : ℕ} (hp : Nat.Prime p) (hp_three : 3 ≤ p)
    (hq : Nat.Prime q) (hdiv : q ∣ mersenne p) : 2 * p + 1 ≤ q := by
  have hmul_dvd : 2 * p ∣ q - 1 :=
    prime_factor_two_mul_dvd hp hp_three hq hdiv
  have hq_two : 2 ≤ q := hq.two_le
  have hpred_pos : 0 < q - 1 := by omega
  have hle : 2 * p ≤ q - 1 := Nat.le_of_dvd hpred_pos hmul_dvd
  omega


lemma step_large {p : ℕ} (h : Nat.Prime p) (h3 : 3 ≤ p) : 2*p+1 ≤ step p := by
  have hn : mersenne p ≠ 1 := by
    have := Nat.pow_le_pow_right (by decide : (0:ℕ)<2) h3
    have := succ_mersenne p
    omega
  exact prime_factor_lower_bound h h3 (Nat.minFac_prime hn) (Nat.minFac_dvd _)

def oddBelow (X : ℕ) : Finset ℕ := X.primesBelow \ (3:ℕ).primesBelow

lemma mem_odd {X p : ℕ} : p ∈ oddBelow X ↔ p < X ∧ Nat.Prime p ∧ 3 ≤ p := by
  constructor
  · intro h
    obtain ⟨hl,hu⟩ := mem_sdiff.mp h
    obtain ⟨hp,hh⟩ := Nat.mem_primesBelow.mp hl
    exact ⟨hp,hh,le_of_not_gt (fun he => hu (Nat.mem_primesBelow.mpr ⟨he,hh⟩))⟩
  · rintro ⟨hp,hh,h3⟩
    exact mem_sdiff.mpr ⟨Nat.mem_primesBelow.mpr ⟨hp,hh⟩,
      fun h => (not_lt.mpr h3) (Nat.mem_primesBelow.mp h).1⟩

def reciprocalMass (S : Finset ℕ) := ∑ p ∈ S, (1:ℝ) / p

theorem half_retained (X : ℕ) :
    reciprocalMass (oddBelow X) / 2 ≤ mass ((oddBelow X).filter Root) := by
  let S := oddBelow X
  have sub : (S.filter fun q => ¬Root q) ⊆ S.image step := by
    intro q hq
    obtain ⟨hs,hn⟩ := mem_filter.mp hq
    obtain ⟨hqX,hqp,hq3⟩ := mem_odd.mp hs
    have hh : ∃ p : ℕ, Nat.Prime p ∧ 3 ≤ p ∧ step p = q := by
      by_contra he
      exact hn ⟨hqp,hq3,he⟩
    obtain ⟨p,hp,h3,rfl⟩ := hh
    have := step_large hp h3
    exact mem_image.mpr ⟨p, mem_odd.mpr ⟨by omega,hp,h3⟩, rfl⟩
  have loss : reciprocalMass (S.filter fun q => ¬Root q) ≤ reciprocalMass S / 2 := by
    unfold reciprocalMass
    refine le_trans (sum_le_sum_of_subset_of_nonneg sub (fun i _ _ => by positivity)) ?_
    refine le_trans (sum_image_le_of_nonneg (fun _ _ => by positivity)) ?_
    rw [sum_div]
    apply sum_le_sum
    intro p hp
    obtain ⟨_,h,h3⟩ := mem_odd.mp hp
    have hl : 2*(p:ℝ) ≤ step p := by
      exact_mod_cast (show 2*p ≤ step p by have := step_large h h3; omega)
    rw [show (1:ℝ) / p / 2 = 1 / (2*(p:ℝ)) by ring]
    exact one_div_le_one_div_of_le (by positivity) hl
  have keep : reciprocalMass (S.filter Root) ≤ mass (S.filter Root) := by
    apply sum_le_sum
    intro p hp
    have hh : (1:ℝ) < p := by exact_mod_cast (mem_odd.mp (mem_filter.mp hp).1).2.1.one_lt
    rw [weight, ← one_div]
    exact one_div_le_one_div_of_le (by linarith) (by linarith)
  have both : reciprocalMass (S.filter Root) + reciprocalMass (S.filter fun q => ¬Root q)
      = reciprocalMass S := sum_filter_add_sum_filter_not S Root _
  change reciprocalMass S / 2 ≤ mass (S.filter Root)
  linarith

theorem arbitrarily_large (k : ℕ) : ∃ X ≥ 3, (k:ℝ) / 2 ≤ reciprocalMass (oddBelow X) := by
  induction k with
  | zero => exact ⟨3,le_rfl,by simp [reciprocalMass, oddBelow]⟩
  | succ k ih =>
    obtain ⟨Y,hY,hy⟩ := ih
    let Z := (4 ^ (Y.primesBelow.card + 1)).succ
    let X := max Y Z
    refine ⟨X,hY.trans (le_max_left _ _),?_⟩
    have step' : (1:ℝ)/2 ≤ reciprocalMass (X.primesBelow \ Y.primesBelow) := by
      refine le_trans (one_half_le_sum_primes_ge_one_div Y) ?_
      apply sum_le_sum_of_subset_of_nonneg
      · exact sdiff_subset_sdiff (Nat.primesBelow_mono (le_max_right Y Z)) (Subset.refl _)
      · intros; positivity
    have hs (i j : ℕ) (h : i ≤ j) :
        reciprocalMass (j.primesBelow \ i.primesBelow) + reciprocalMass i.primesBelow =
          reciprocalMass j.primesBelow := sum_sdiff (Nat.primesBelow_mono h)
    unfold oddBelow at *
    push_cast
    linarith only [step',hy,hs 3 Y hY,hs Y X (le_max_left Y Z),hs 3 X (hY.trans (le_max_left Y Z))]

theorem rich_roots : Rich Root := by
  intro B
  obtain ⟨k,hk⟩ := exists_nat_gt (4*B)
  obtain ⟨X,_,hx⟩ := arbitrarily_large k
  refine ⟨(oddBelow X).filter Root, ?_, ?_⟩
  · linarith only [hk, hx, half_retained X]
  · intro q hq
    exact ⟨(mem_filter.mp hq).2.1,(mem_filter.mp hq).2⟩

theorem root_criterion : Tendsto share atTop (𝓝 1) ↔ Test Root :=
  density_one_iff rich_roots

#print axioms half_retained
#print axioms rich_roots
#print axioms root_criterion
end CollatzDeltaOne.PrimeTransfer.Agreement
end
