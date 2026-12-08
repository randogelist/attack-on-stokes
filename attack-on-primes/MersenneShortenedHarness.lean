import Mathlib.NumberTheory.LucasLehmer
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.Tactic
import FactorExtrema

/-!
# Shortened Lucas–Lehmer certificate harness

Generic source candidate for the native Lean 4.33.0 foundation.
No large selected Mersenne number is evaluated here.

For odd p ≥ 7, put r = floor(p/3)+1. An arbitrary trace seed whose
r-2 iterates under x ↦ x²-2 reach zero modulo 2^p-1 certifies primality.

The proof is divided into the trace/order lemma, complementary-divisor
exclusion, and certificate assembly. Seed construction is deliberately
not hidden in the verifier. Classical Lucas–Lehmer gives completeness,
not an improved cost for discovering a seed.

STATUS: prepared source; native compilation and certification pending.
-/

set_option autoImplicit false

namespace MersenneShortenedHarness

/-- Iterate the trace doubling operation from an arbitrary seed. -/
def traceIter {R : Type*} [Ring R] (c : R) : ℕ → R
  | 0 => c
  | k + 1 => traceIter c k ^ 2 - 2

theorem traceIter_add {R : Type*} [Ring R] (c : R) (i j : ℕ) :
    traceIter c (i + j) = traceIter (traceIter c i) j := by
  induction j with
  | zero => rfl
  | succ j ih => simp only [Nat.add_succ, traceIter, ih]

theorem map_traceIter {R S : Type*} [Ring R] [Ring S]
    (f : R →+* S) (c : R) (k : ℕ) :
    f (traceIter c k) = traceIter (f c) k := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [traceIter, map_sub, map_pow, map_ofNat, ih]

/-- Trace doubling for reciprocal pairs. -/
theorem traceIter_pair {R : Type*} [CommRing R] {u v : R}
    (huv : u * v = 1) (k : ℕ) :
    traceIter (u + v) k = u ^ (2 ^ k) + v ^ (2 ^ k) := by
  induction k with
  | zero => simp [traceIter]
  | succ k ih =>
    rw [traceIter, ih]
    have hm : u ^ (2 ^ k) * v ^ (2 ^ k) = 1 := by
      rw [← mul_pow, huv, one_pow]
    calc
      (u ^ (2 ^ k) + v ^ (2 ^ k)) ^ 2 - 2 =
          (u ^ (2 ^ k)) ^ 2 + (v ^ (2 ^ k)) ^ 2 +
            2 * (u ^ (2 ^ k) * v ^ (2 ^ k)) - 2 := by ring
      _ = (u ^ (2 ^ k)) ^ 2 + (v ^ (2 ^ k)) ^ 2 := by rw [hm]; ring
      _ = u ^ (2 ^ (k + 1)) + v ^ (2 ^ (k + 1)) := by
        rw [← pow_mul, ← pow_mul, Nat.pow_succ]

/-- A trace witness forces exact dyadic order in one of the two tori
over the prime field. The algebraic closure is a proof device, not a
computational dependency of the executable recurrence. -/
theorem local_order_restriction {q k : ℕ} (hq : q.Prime)
    (hq_gt : 2 < q) (c : ZMod q) (hc : traceIter c k = 0) :
    2 ^ (k + 2) ∣ q - 1 ∨ 2 ^ (k + 2) ∣ q + 1 := by
  letI : Fact q.Prime := ⟨hq⟩
  let K := AlgebraicClosure (ZMod q)
  let f : ZMod q →+* K := algebraMap _ _
  let x : K := f c
  have htwo : (2 : K) ≠ 0 := by
    intro hz
    have hd : q ∣ 2 :=
      (CharP.cast_eq_zero_iff K q 2).mp (by simpa using hz)
    exact (not_le_of_gt hq_gt) (Nat.le_of_dvd (by decide : 0 < 2) hd)
  obtain ⟨δ, hδ⟩ := IsAlgClosed.exists_pow_nat_eq (x ^ 2 - 4)
    (n := 2) (by decide)
  let u : K := (x + δ) / 2
  let v : K := (x - δ) / 2
  have hsum : u + v = x := by
    dsimp [u, v]
    field_simp [htwo] <;> ring
  have huv : u * v = 1 := by
    dsimp [u, v]
    field_simp [htwo] <;> linear_combination -hδ
  have hu : u ≠ 0 := by
    intro hz
    rw [hz, zero_mul] at huv
    exact zero_ne_one huv
  have htrace : traceIter (u + v) k = 0 := by
    rw [hsum]
    change traceIter (f c) k = 0
    rw [← map_traceIter, hc, map_zero]
  rw [traceIter_pair huv] at htrace
  have hneg : u ^ (2 ^ (k + 1)) = -1 := by
    have h := congrArg (fun z : K => u ^ (2 ^ k) * z) htrace
    rw [mul_add, ← pow_add, ← mul_pow, huv, one_pow, mul_zero] at h
    have hpow : (2 : ℕ) ^ k + 2 ^ k = 2 ^ (k + 1) := by
      rw [Nat.pow_succ]
      omega
    rw [hpow] at h
    linear_combination h
  have hone : u ^ (2 ^ (k + 2)) = 1 := by
    calc
      u ^ (2 ^ (k + 2)) = (u ^ (2 ^ (k + 1))) ^ 2 := by
        rw [← pow_mul, ← Nat.pow_succ]
      _ = 1 := by rw [hneg]; simp
  have hsign : (-1 : K) ≠ 1 := by
    intro he
    apply htwo
    linear_combination -he
  have hord : orderOf u = 2 ^ (k + 2) := by
    apply Nat.eq_prime_pow_of_dvd_least_prime_pow (k := k + 1) Nat.prime_two
    · intro hd
      exact hsign (hneg.symm.trans (orderOf_dvd_iff_pow_eq_one.mp hd))
    · exact orderOf_dvd_iff_pow_eq_one.mpr hone
  have hxpow : x ^ q = x := by
    change (f c) ^ q = f c
    rw [← map_pow, ZMod.pow_card]
  have hsumQ : u ^ q + v ^ q = u + v := by
    rw [← add_pow_expChar, hsum, hxpow]
  have hprodQ : u ^ q * v ^ q = 1 := by rw [← mul_pow, huv, one_pow]
  have hroot : (u ^ q - u) * (u ^ q - v) = 0 := by
    calc
      (u ^ q - u) * (u ^ q - v) =
          u ^ q * (u ^ q - (u + v)) + u * v := by ring
      _ = -(u ^ q * v ^ q) + 1 := by rw [← hsumQ, huv]; ring
      _ = 0 := by rw [hprodQ]; ring
  rcases mul_eq_zero.mp hroot with hminus | hplus
  · left
    rw [← hord]
    apply orderOf_dvd_iff_pow_eq_one.mpr
    have h : u ^ (q - 1) * u = u := by
      rw [← pow_succ, show q - 1 + 1 = q by omega, sub_eq_zero.mp hminus]
    exact mul_right_cancel₀ hu (h.trans (one_mul u).symm)
  · right
    rw [← hord]
    apply orderOf_dvd_iff_pow_eq_one.mpr
    rw [pow_succ, sub_eq_zero.mp hplus, mul_comm, huv]

/-- An odd power of two is not an integer square. -/
private theorem odd_two_pow_not_square {e a : ℕ} (he : Odd e) :
    a ^ 2 ≠ 2 ^ e := by
  intro h
  have hd : a ∣ 2 ^ e := by
    rw [← h, pow_two]
    exact dvd_mul_right a a
  obtain ⟨j, _hj, haj⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hd
  rw [haj, ← pow_mul] at h
  have hj : j * 2 = e := Nat.pow_right_injective (by decide : 1 < 2) h
  obtain ⟨l, hl⟩ := he
  omega

/-- If the complementary signed factors have product B²E-1 with E<B,
then the two coefficients coincide and E is a square. -/
private theorem signed_pair_square {B E : ℕ} {a b : ℤ}
    (hB : 1 < B) (hE : E < B) (ha : 0 < a) (hb : 0 < b)
    (hp : ((B : ℤ) * a + 1) * ((B : ℤ) * b - 1) + 1 =
      (B : ℤ) ^ 2 * (E : ℤ)) :
    a.toNat ^ 2 = E := by
  have hBz : 1 < (B : ℤ) := by exact_mod_cast hB
  have hEz : (E : ℤ) < (B : ℤ) := by exact_mod_cast hE
  have hB0 : 0 ≤ (B : ℤ) := by omega
  have hdiff : b - a = (B : ℤ) * ((E : ℤ) - a * b) := by
    apply mul_left_cancel₀ (show (B : ℤ) ≠ 0 by omega)
    nlinarith only [hp]
  have hgap : 0 ≤ (B : ℤ) * ((B : ℤ) - 1 - E) :=
    mul_nonneg hB0 (by omega)
  have haB : a < (B : ℤ) := by
    by_contra! hab
    have hbprod : 0 ≤ (B : ℤ) * b - 1 := by
      have hh := mul_nonneg hB0 (show 0 ≤ b - 1 by omega)
      nlinarith only [hh, hBz]
    have h1 := mul_nonneg (show 0 ≤ a - (B : ℤ) by omega) hbprod
    have h2 := mul_nonneg (show 0 ≤ b - 1 by omega)
      (show 0 ≤ (B : ℤ) ^ 2 + 1 by positivity)
    nlinarith only [h1, h2, hgap, hdiff]
  have hbB : b < (B : ℤ) := by
    by_contra! hba
    have haprod : 0 ≤ (B : ℤ) * a + 1 := by
      have hh := mul_nonneg hB0 (le_of_lt ha)
      linarith only [hh]
    have h1 := mul_nonneg (show 0 ≤ b - (B : ℤ) by omega) haprod
    have h2 := mul_nonneg (show 0 ≤ a - 1 by omega)
      (show 0 ≤ (B : ℤ) ^ 2 - 1 by
        have hh := mul_nonneg (show 0 ≤ (B : ℤ) - 1 by omega)
          (show 0 ≤ (B : ℤ) + 1 by omega)
        nlinarith only [hh])
    nlinarith only [h1, h2, hgap, hdiff, hBz]
  have hzero : (E : ℤ) - a * b = 0 := by
    by_contra hn
    rcases lt_or_gt_of_ne hn with hh | hh
    · have h1 := mul_nonneg hB0 (show 0 ≤ -1 - ((E : ℤ) - a * b) by omega)
      nlinarith only [h1, hdiff, haB, hb]
    · have h1 := mul_nonneg hB0 (show 0 ≤ (E : ℤ) - a * b - 1 by omega)
      nlinarith only [h1, hdiff, hbB, ha]
  have hab : b = a := by rw [hzero, mul_zero] at hdiff; omega
  rw [hab] at hzero
  have hs : ((a.toNat : ℕ) : ℤ) ^ 2 = (E : ℤ) := by
    rw [Int.toNat_of_nonneg (le_of_lt ha)]
    nlinarith only [hzero]
  exact_mod_cast hs

/-- Positive signed coefficients forced by a nontrivial factor. -/
private theorem plus_coeff_pos {B a A : ℤ} (hB : 0 ≤ B)
    (hA : 1 < A) (he : A = B * a + 1) : 0 < a := by
  by_contra! hn
  have hh := mul_nonpos_of_nonneg_of_nonpos hB hn
  linarith only [hh, hA, he]

private theorem minus_coeff_pos {B b C : ℤ} (hB : 0 ≤ B)
    (hC : 1 < C) (he : C = B * b - 1) : 0 < b := by
  by_contra! hn
  have hh := mul_nonpos_of_nonneg_of_nonpos hB hn
  linarith only [hh, hC, he]

/-- Complementary-divisor exclusion: no nontrivial divisor of an
odd-exponent Mersenne number can occupy a signed layer above p/3
in the range 2r ≤ p. -/
theorem signed_divisor_exclusion {p r A C : ℕ}
    (hpodd : Odd p) (hr : 2 ≤ r) (h2r : 2 * r ≤ p)
    (h3r : p < 3 * r) (hA : 1 < A) (hC : 1 < C)
    (hprod : A * C = mersenne p)
    (hs : 2 ^ r ∣ A - 1 ∨ 2 ^ r ∣ A + 1) : False := by
  let B : ℕ := 2 ^ r
  let E : ℕ := 2 ^ (p - 2 * r)
  have hB : 1 < B := by
    dsimp [B]
    exact Nat.one_lt_two_pow (by omega : r ≠ 0)
  have hE : E < B := by
    dsimp [E, B]
    exact Nat.pow_lt_pow_right (by decide : 1 < 2) (by omega)
  have hpow : B ^ 2 * E = 2 ^ p := by
    dsimp [B, E]
    rw [← pow_mul, ← pow_add]
    congr 1
    omega
  have hprodZ : (A : ℤ) * (C : ℤ) + 1 = (B : ℤ) ^ 2 * (E : ℤ) := by
    have hh : A * C + 1 = B ^ 2 * E := by
      rw [hprod, succ_mersenne, hpow]
    exact_mod_cast hh
  have hBz : 0 ≤ (B : ℤ) := by positivity
  have hAz : 1 < (A : ℤ) := by exact_mod_cast hA
  have hCz : 1 < (C : ℤ) := by exact_mod_cast hC
  have hEodd : Odd (p - 2 * r) := by
    obtain ⟨j, hj⟩ := hpodd
    exact ⟨j - r, by omega⟩
  change B ∣ A - 1 ∨ B ∣ A + 1 at hs
  rcases hs with hplus | hminus
  · obtain ⟨a, ha⟩ := hplus
    have haN : A = B * a + 1 := by omega
    have haZ : (A : ℤ) = (B : ℤ) * (a : ℤ) + 1 := by exact_mod_cast haN
    let b : ℤ := (B : ℤ) * E - (a : ℤ) * C
    have hbZ : (C : ℤ) = (B : ℤ) * b - 1 := by
      dsimp [b]
      rw [haZ] at hprodZ
      nlinarith only [hprodZ]
    have hh : ((B : ℤ) * (a : ℤ) + 1) * ((B : ℤ) * b - 1) + 1 =
        (B : ℤ) ^ 2 * (E : ℤ) := by rw [← haZ, ← hbZ]; exact hprodZ
    have hsq := signed_pair_square hB hE
      (plus_coeff_pos hBz hAz haZ) (minus_coeff_pos hBz hCz hbZ) hh
    exact odd_two_pow_not_square hEodd (by simpa only [E] using hsq)
  · obtain ⟨b, hb⟩ := hminus
    have hbZ0 : (A : ℤ) + 1 = (B : ℤ) * (b : ℤ) := by exact_mod_cast hb
    have hbZ : (A : ℤ) = (B : ℤ) * (b : ℤ) - 1 := by linarith only [hbZ0]
    let a : ℤ := (b : ℤ) * C - (B : ℤ) * E
    have haZ : (C : ℤ) = (B : ℤ) * a + 1 := by
      dsimp [a]
      rw [hbZ] at hprodZ
      nlinarith only [hprodZ]
    have hh : ((B : ℤ) * a + 1) * ((B : ℤ) * (b : ℤ) - 1) + 1 =
        (B : ℤ) ^ 2 * (E : ℤ) := by
      rw [← haZ, ← hbZ, mul_comm (C : ℤ) (A : ℤ)]
      exact hprodZ
    have hsq := signed_pair_square hB hE
      (plus_coeff_pos hBz hCz haZ) (minus_coeff_pos hBz hAz hbZ) hh
    exact odd_two_pow_not_square hEodd (by simpa only [E] using hsq)

/-- The first integral signed layer strictly above p/3. -/
def criticalDepth (p : ℕ) : ℕ := p / 3 + 1

/-- Soundness of the supplied shortened trace certificate. No assumption
about how c was obtained appears in the theorem. -/
theorem shortened_sound {p : ℕ} (hp : 7 ≤ p) (hodd : Odd p)
    (c : ZMod (mersenne p))
    (hc : traceIter c (criticalDepth p - 2) = 0) :
    (mersenne p).Prime := by
  let N := mersenne p
  let q := N.minFac
  let C := FactorExtrema.maxProperFactor N
  let r := criticalDepth p
  have hN : 1 < N := one_lt_mersenne.mpr (by omega)
  have hq : q.Prime := Nat.minFac_prime (ne_of_gt hN)
  have hdiv : q ∣ N := Nat.minFac_dvd N
  have hq_gt : 2 < q := by
    have hh := LucasLehmer.two_lt_q (p - 2)
    rw [show p - 2 + 2 = p by omega] at hh
    exact hh
  have hprod : q * C = N := FactorExtrema.minFac_mul_maxProperFactor N
  by_contra hcomposite
  have hCne : C ≠ 1 := by
    intro he
    exact hcomposite ((FactorExtrema.maxProperFactor_eq_one_iff_prime hN).mp he)
  have hCpos : 0 < C := by
    by_contra! h
    have hz : C = 0 := by omega
    rw [hz, mul_zero] at hprod
    omega
  have hC : 1 < C := by omega
  have hr : 2 ≤ r := by dsimp [r, criticalDepth]; omega
  have h2r : 2 * r ≤ p := by dsimp [r, criticalDepth]; omega
  have h3r : p < 3 * r := by dsimp [r, criticalDepth]; omega
  let f : ZMod N →+* ZMod q := ZMod.castHom hdiv (ZMod q)
  have hlocal : traceIter (f c) (r - 2) = 0 := by
    rw [← map_traceIter]
    change f (traceIter c (criticalDepth p - 2)) = 0
    rw [hc, map_zero]
  have hs := local_order_restriction hq hq_gt (f c) hlocal
  rw [show r - 2 + 2 = r by omega] at hs
  exact signed_divisor_exclusion hodd hr h2r h3r hq.one_lt hC hprod hs

theorem traceIter_four (p k : ℕ) :
    traceIter (4 : ZMod (mersenne p)) k = LucasLehmer.sZMod p k := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [traceIter, LucasLehmer.sZMod, ih]

/-- Classical completeness provides a witness, but not accelerated
generation: its construction is the standard recurrence prefix. -/
theorem shortened_complete {p : ℕ} (hp : 7 ≤ p) (hprime : (mersenne p).Prime) :
    ∃ c : ZMod (mersenne p), traceIter c (criticalDepth p - 2) = 0 := by
  have h : LucasLehmer.sZMod p (p - 2) = 0 :=
    lucas_lehmer_necessity p (by omega) hprime
  refine ⟨traceIter (4 : ZMod (mersenne p)) (p - criticalDepth p), ?_⟩
  rw [← traceIter_add]
  have hk : p - criticalDepth p + (criticalDepth p - 2) = p - 2 := by
    unfold criticalDepth
    omega
  rw [hk, traceIter_four]
  exact h

theorem MERSENNE_SHORTENED_LUCAS_LEHMER_HARNESS {p : ℕ}
    (hp : 7 ≤ p) (hodd : Odd p) :
    (mersenne p).Prime ↔
      ∃ c : ZMod (mersenne p), traceIter c (criticalDepth p - 2) = 0 :=
  ⟨shortened_complete hp, fun ⟨c, hc⟩ => shortened_sound hp hodd c hc⟩

/-- Arithmetic verifier. The exponent preconditions are explicit in
verify_sound; this Boolean alone is not a test for out-of-domain inputs. -/
def verify (p c : ℕ) : Bool :=
  decide (traceIter (c : ZMod (mersenne p)) (criticalDepth p - 2) = 0)

theorem verify_sound {p c : ℕ} (hp : 7 ≤ p) (hodd : Odd p)
    (h : verify p c = true) : (mersenne p).Prime :=
  shortened_sound hp hodd _ (of_decide_eq_true h)

/-- The extremal-factor endpoint, using the existing structural package. -/
theorem extremal_collapse {p c : ℕ} (hp : 7 ≤ p) (hodd : Odd p)
    (h : verify p c = true) :
    (mersenne p).minFac = mersenne p ∧
      FactorExtrema.maxPrimeFactor (mersenne p) = mersenne p := by
  have hprime := verify_sound hp hodd h
  exact ⟨hprime.minFac_eq, FactorExtrema.maxPrimeFactor_eq_self_of_prime hprime⟩

/-! Bounded regression fixtures; no record-scale residue is computed. -/
example : verify 7 16 = true := by decide

example : (mersenne 7).Prime :=
  verify_sound (by decide) (by exact ⟨3, by decide⟩)
    (c := 16) (by decide)

example (c : ℕ) : verify 11 c = false := by
  cases h : verify 11 c with
  | false => rfl
  | true =>
    have hprime := verify_sound (p := 11) (c := c) (by decide)
      (by exact ⟨5, by decide⟩) h
    exact False.elim ((by decide : ¬ (mersenne 11).Prime) hprime)

end MersenneShortenedHarness
