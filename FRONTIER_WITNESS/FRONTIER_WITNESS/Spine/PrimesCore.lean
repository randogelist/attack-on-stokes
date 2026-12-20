import FRONTIER_WITNESS.Spine.Basic
import Mathlib.NumberTheory.LucasPrimality
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.NormNum.Prime

/-!
Arithmetic verification for the finite frame. The inputs to the numeral
checks have at most 52 exponent bits. The proof of the successor bound
uses only the progression and divisibility of the selected prime, so no
Mersenne number at the size of one of these primes is evaluated.
-/

namespace FrontierWitness.PrimeCertificate
open PrimeSeedAdmissibility

/-- Fixed-depth, binary modular powering. The recursive value occurs only
once per round, as the base of a square. -/
noncomputable def residue (a q depth e : ℕ) : ℕ :=
  (Nat.rec (motive := fun _ : ℕ => ℕ → ℕ)
    (fun _ : ℕ => 1 % q)
    (fun (_ : ℕ) (prev : ℕ → ℕ) (x : ℕ) =>
      (prev (x / 2) ^ 2 * a ^ (x % 2)) % q) depth) e

theorem residue_eq (a q depth e : ℕ) (he : e < 2 ^ depth) :
    residue a q depth e = a ^ e % q := by
  induction depth generalizing e with
  | zero =>
    rw [pow_zero] at he
    have h : e = 0 := by omega
    rw [h, pow_zero] <;> rfl
  | succ n ih =>
    have hhalf : e / 2 < 2 ^ n := by
      rw [pow_succ] at he
      omega
    change (residue a q n (e / 2) ^ 2 * a ^ (e % 2)) % q = a ^ e % q
    rw [ih _ hhalf]
    calc
      _ = ((a ^ (e / 2)) ^ 2 * a ^ (e % 2)) % q := by
        change (a ^ (e / 2) % q) ^ 2 * a ^ (e % 2) ≡
          (a ^ (e / 2)) ^ 2 * a ^ (e % 2) [MOD q]
        exact ((Nat.mod_modEq (a ^ (e / 2)) q).pow 2).mul_right (a ^ (e % 2))
      _ = a ^ e % q := by
        rw [← pow_mul, ← pow_add, show e / 2 * 2 + e % 2 = e by omega]

theorem pow_one_iff (a q e : ℕ) (hq : 1 < q) (he : e < 2 ^ 52) :
    ((a : ZMod q) ^ e = 1) ↔ residue a q 52 e = 1 := by
  rw [residue_eq a q 52 e he]
  simpa only [Nat.cast_pow, Nat.cast_one, Nat.mod_eq_of_lt hq] using
    (ZMod.natCast_eq_natCast_iff' (a ^ e) 1 q)

/-- Factorization of the predecessor into prime powers. -/
def factors : List (ℕ × ℕ) → ℕ
  | [] => 1
  | (p, t) :: rest => p ^ t * factors rest

def tests (n a : ℕ) : List (ℕ × ℕ) → Prop
  | [] => True
  | (p, _) :: rest =>
    p.Prime ∧ residue a n 52 ((n - 1) / p) ≠ 1 ∧ tests n a rest

theorem tests_cover {n a d : ℕ} (hd : d.Prime) (fs : List (ℕ × ℕ))
    (ht : tests n a fs) (hf : d ∣ factors fs) :
    residue a n 52 ((n - 1) / d) ≠ 1 := by
  induction fs with
  | nil => exact (hd.not_dvd_one hf).elim
  | cons pe rest ih =>
    obtain ⟨p, t⟩ := pe
    change p.Prime ∧ residue a n 52 ((n - 1) / p) ≠ 1 ∧ tests n a rest at ht
    change d ∣ p ^ t * factors rest at hf
    rcases hd.dvd_mul.mp hf with h | h
    · have heq : d = p := Nat.prime_eq_prime_of_dvd_pow hd ht.1 h
      rw [heq]
      exact ht.2.1
    · exact ih ht.2.2 h

theorem lucas {n : ℕ} (a : ℕ) (fs : List (ℕ × ℕ))
    (hlo : 1 < n) (hhi : n < 2 ^ 52)
    (hf : n - 1 = factors fs) (ha : residue a n 52 (n - 1) = 1)
    (ht : tests n a fs) : n.Prime := by
  have hs : n - 1 < 2 ^ 52 := lt_of_le_of_lt (Nat.sub_le _ _) hhi
  apply lucas_primality n (a : ZMod n) ((pow_one_iff a n (n - 1) hlo hs).mpr ha)
  intro d hd hdiv hbad
  rw [hf] at hdiv
  have he : (n - 1) / d < 2 ^ 52 := lt_of_le_of_lt (Nat.div_le_self (n - 1) d) hs
  exact tests_cover hd fs ht hdiv
    ((pow_one_iff a n ((n - 1) / d) hlo he).mp hbad)

/-- An odd-prime predecessor would give a prime order dividing the part u
after removing a power of two from n - 1. -/
theorem root_of_order {n : ℕ} (hn : n.Prime) (hn3 : 3 ≤ n)
    (t u : ℕ) (hdec : n - 1 = 2 ^ t * u) (hu : u < 2 ^ 52)
    (hcheck : residue 2 n 52 u ≠ 1) : IsPrimeRoot n := by
  refine ⟨hn, hn3, ?_⟩
  rintro ⟨p, hp, hp3, hpre⟩
  have hd : n ∣ mersenne p := by
    rw [← hpre]
    exact primeStep_dvd p
  obtain ⟨hord, hdp⟩ := prime_factor_order_and_pred_dvd hp hn hd
  rw [hdec] at hdp
  have hpu : p ∣ u := by
    rcases hp.dvd_mul.mp hdp with h | h
    · have hle := Nat.le_of_dvd (by decide : 0 < 2) (hp.dvd_of_dvd_pow h)
      omega
    · exact h
  obtain ⟨k, hk⟩ := hpu
  apply hcheck
  apply (pow_one_iff 2 n u hn.one_lt hu).mp
  rw [show ((2 : ℕ) : ZMod n) = 2 by simp, hk, pow_mul, ← hord, pow_orderOf_eq_one, one_pow]

/-- Balanced check of the multipliers s+1 through s+2^depth. -/
noncomputable def scan (p depth s : ℕ) : Bool :=
  (Nat.rec (motive := fun _ : ℕ => ℕ → Bool)
    (fun t : ℕ => decide (residue 2 (2 * p * (t + 1) + 1) 52 p ≠ 1))
    (fun (d : ℕ) (prev : ℕ → Bool) (t : ℕ) =>
      prev t && prev (t + 2 ^ d)) depth) s

theorem scan_sound {p k depth s : ℕ}
    (h : scan p depth s = true) (hlo : s < k) (hhi : k ≤ s + 2 ^ depth) :
    residue 2 (2 * p * k + 1) 52 p ≠ 1 := by
  induction depth generalizing s with
  | zero =>
    rw [pow_zero] at hhi
    rw [show k = s + 1 by omega]
    change decide (residue 2 (2 * p * (s + 1) + 1) 52 p ≠ 1) = true at h
    exact of_decide_eq_true h
  | succ d ih =>
    change (scan p d s && scan p d (s + 2 ^ d)) = true at h
    simp only [Bool.and_eq_true] at h
    rw [pow_succ] at hhi
    by_cases hmid : k ≤ s + 2 ^ d
    · exact ih (s := s) h.1 hlo hmid
    · exact ih (s := s + 2 ^ d) h.2 (by omega) (by omega)

theorem join {p depth s : ℕ} (hl : scan p depth s = true)
    (hr : scan p depth (s + 2 ^ depth) = true) :
    scan p (depth + 1) s = true := by
  change (scan p depth s && scan p depth (s + 2 ^ depth)) = true
  simp [hl, hr]

theorem scan512 {p : ℕ}
    (b0 : scan p 6 0 = true) (b1 : scan p 6 64 = true)
    (b2 : scan p 6 128 = true) (b3 : scan p 6 192 = true)
    (b4 : scan p 6 256 = true) (b5 : scan p 6 320 = true)
    (b6 : scan p 6 384 = true) (b7 : scan p 6 448 = true) :
    scan p 9 0 = true :=
  join (depth := 8) (s := 0)
    (join (depth := 7) (s := 0)
      (join (depth := 6) (s := 0) b0 b1)
      (join (depth := 6) (s := 128) b2 b3))
    (join (depth := 7) (s := 256)
      (join (depth := 6) (s := 256) b4 b5)
      (join (depth := 6) (s := 384) b6 b7))

theorem successor {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p)
    (hsmall : p < 2 ^ 52) (hs : scan p 9 0 = true) :
    1024 * p < primeStep p := by
  have hadm := MERSENNE_SEED_CANONICAL_PRIME_SUCCESSOR hp hp3
  obtain ⟨k, hk⟩ := hadm.progression
  have hgt := hadm.prime.one_lt
  have he : primeStep p = 2 * p * k + 1 := by omega
  have hkpos : 0 < k := by
    by_contra h
    rw [show k = 0 by omega, mul_zero, zero_add] at he
    omega
  by_contra hb
  have hkmax : k ≤ 0 + 2 ^ 9 := by
    change k ≤ 512
    by_contra h
    have hle : 2 * p * 512 ≤ 2 * p * k := Nat.mul_le_mul_left _ (by omega)
    omega
  have hne := scan_sound hs hkpos hkmax
  apply hne
  rw [← he]
  apply (pow_one_iff 2 (primeStep p) p hgt hsmall).mp
  have hz := (ZMod.natCast_eq_zero_iff (mersenne p) (primeStep p)).mpr hadm.divides
  calc
    ((2 : ℕ) : ZMod (primeStep p)) ^ p = ((2 ^ p : ℕ) : ZMod (primeStep p)) := by
      rw [Nat.cast_pow]
    _ = ((mersenne p + 1 : ℕ) : ZMod (primeStep p)) :=
      congrArg (fun x : ℕ => (x : ZMod (primeStep p))) (succ_mersenne p).symm
    _ = 1 := by rw [Nat.cast_add, hz, Nat.cast_one, zero_add]

def Verified (p : ℕ) : Prop :=
  IsPrimeRoot p ∧ p ≡ 1 [MOD 18480 ^ 2] ∧ 1024 * p < primeStep p

theorem verify (p a t u : ℕ) (fs : List (ℕ × ℕ)) (hlo : 3 ≤ p) (hhi : p < 2 ^ 52)
    (hcong : p ≡ 1 [MOD 18480 ^ 2]) (hf : p - 1 = factors fs)
    (ha : residue a p 52 (p - 1) = 1) (ht : tests p a fs)
    (hdec : p - 1 = 2 ^ t * u) (hu : u < 2 ^ 52)
    (hcheck : residue 2 p 52 u ≠ 1) (hs : scan p 9 0 = true) : Verified p := by
  have hp : p.Prime := lucas a fs (by omega) hhi hf ha ht
  exact ⟨root_of_order hp hlo t u hdec hu hcheck, hcong, successor hp hlo hhi hs⟩

end FrontierWitness.PrimeCertificate
