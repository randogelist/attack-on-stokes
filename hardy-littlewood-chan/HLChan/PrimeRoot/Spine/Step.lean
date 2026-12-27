import HLChan.Composite194.main
import Mathlib.FieldTheory.Finite.Basic

/-!
The selected successor is the least prime divisor of 2^p - 1.
The generic order argument follows attack-on-primes/PrimeSeedAdmissibility.
Only the prime exponents up to 2t are removed from the successor list.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace MasterPackage.HardyLittlewood.PrimeRoot

def step (p : ℕ) : ℕ := (2 ^ p - 1 : ℕ).minFac

def IsRoot (q : ℕ) : Prop :=
  q.Prime ∧ 3 ≤ q ∧ ¬ ∃ p : ℕ, p.Prime ∧ 3 ≤ p ∧ step p = q

def excluded (t : ℕ) : Finset ℕ :=
  insert 2 (((Finset.Icc 3 (2 * t)).filter Nat.Prime).image step)

theorem excluded_card (t : ℕ) (ht : 2 ≤ t) : (excluded t).card ≤ 2 * t := by
  let S := (Finset.Icc 3 (2 * t)).filter Nat.Prime
  have hc : S.card ≤ (Finset.Icc 3 (2 * t)).card :=
    Finset.card_le_card (Finset.filter_subset _ _)
  rw [Nat.card_Icc] at hc
  have hi : (S.image step).card ≤ S.card := Finset.card_image_le
  change (insert 2 (S.image step)).card ≤ 2 * t
  by_cases h : 2 ∈ S.image step
  · rw [Finset.insert_eq_of_mem h]
    omega
  · rw [Finset.card_insert_of_notMem h]
    omega

theorem mem_excluded {t q : ℕ} :
    q ∈ excluded t ↔ q = 2 ∨ ∃ p : ℕ, p.Prime ∧ 3 ≤ p ∧ p ≤ 2 * t ∧ step p = q := by
  rw [excluded, Finset.mem_insert]
  refine or_congr Iff.rfl ?_
  constructor
  · intro h
    obtain ⟨p, hp, he⟩ := Finset.mem_image.mp h
    obtain ⟨hb, hpr⟩ := Finset.mem_filter.mp hp
    obtain ⟨hl, hu⟩ := Finset.mem_Icc.mp hb
    exact ⟨p, hpr, hl, hu, he⟩
  · rintro ⟨p, hp, hl, hu, he⟩
    exact Finset.mem_image.mpr
      ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hl, hu⟩, hp⟩, he⟩

theorem root_not_excluded {q : ℕ} (h : IsRoot q) (t : ℕ) : q ∉ excluded t := by
  intro hmem
  obtain ⟨_, hq, hn⟩ := h
  rcases mem_excluded.mp hmem with he | ⟨p, hp, hl, _, he⟩
  · omega
  · exact hn ⟨p, hp, hl, he⟩

theorem order_dvd {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hd : q ∣ 2 ^ p - 1) : orderOf (2 : ZMod q) = p ∧ p ∣ q - 1 := by
  letI : Fact (Nat.Prime p) := ⟨hp⟩
  letI : Fact (Nat.Prime q) := ⟨hq⟩
  have hcast : ((2 ^ p - 1 : ℕ) : ZMod q) = 0 :=
    (ZMod.natCast_eq_zero_iff (2 ^ p - 1) q).mpr hd
  have he : (2 ^ p - 1 : ℕ) + 1 = 2 ^ p :=
    Nat.sub_add_cancel (show 0 < (2 : ℕ) ^ p by positivity)
  have hpow : (2 : ZMod q) ^ p = 1 := by
    calc
      (2 : ZMod q) ^ p = ((2 ^ p : ℕ) : ZMod q) := by simp
      _ = ((2 ^ p - 1 + 1 : ℕ) : ZMod q) :=
        congrArg (fun n : ℕ => (n : ZMod q)) he.symm
      _ = 1 := by rw [Nat.cast_add, Nat.cast_one, hcast, zero_add]
  have htwo_ne_zero : (2 : ZMod q) ≠ 0 := by
    intro hz
    rw [hz, zero_pow hp.ne_zero] at hpow
    exact zero_ne_one hpow
  have htwo_ne_one : (2 : ZMod q) ≠ 1 := by
    intro hone
    have hcancel : (1 : ZMod q) + 1 = (1 : ZMod q) + 0 := by
      simpa only [one_add_one_eq_two, add_zero] using hone
    exact one_ne_zero (add_left_cancel hcancel)
  have ho : orderOf (2 : ZMod q) = p := orderOf_eq_prime hpow htwo_ne_one
  refine ⟨ho, ?_⟩
  simpa only [ho] using ZMod.orderOf_dvd_card_sub_one htwo_ne_zero

theorem step_dvd (p : ℕ) : step p ∣ 2 ^ p - 1 := Nat.minFac_dvd _

theorem predecessor_unique {p r q : ℕ} (hp : p.Prime) (hr : r.Prime) (hq : q.Prime)
    (h1 : step p = q) (h2 : step r = q) : p = r := by
  have dp : q ∣ 2 ^ p - 1 := h1 ▸ step_dvd p
  have dr : q ∣ 2 ^ r - 1 := h2 ▸ step_dvd r
  exact (order_dvd hp hq dp).1.symm.trans (order_dvd hr hq dr).1

theorem progression {p q : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) (hq : q.Prime)
    (hd : q ∣ 2 ^ p - 1) : ∃ m : ℕ, 1 ≤ m ∧ q = 2 * m * p + 1 := by
  have hpq := (order_dvd hp hq hd).2
  have hq2 := hq.two_le
  have hle : p ≤ q - 1 := Nat.le_of_dvd (by omega) hpq
  have htwo : 2 ∣ q - 1 := (hq.even_sub_one (by omega)).two_dvd
  have hmul : 2 * p ∣ q - 1 :=
    Nat.Prime.dvd_mul_of_dvd_ne (by omega : 2 ≠ p) Nat.prime_two hp htwo hpq
  obtain ⟨m, hm⟩ := hmul
  refine ⟨m, ?_, ?_⟩
  · by_contra hl
    have hzero : m = 0 := by omega
    rw [hzero, mul_zero] at hm
    omega
  · rw [show 2 * m * p = 2 * p * m by ring, ← hm, Nat.sub_add_cancel (by omega)]

/-- A finite check for selection among the factors in the progression. -/
theorem step_eq_iff {p m : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) (hm : 1 ≤ m) :
    step p = 2 * m * p + 1 ↔
      (2 * m * p + 1) ∣ (2 ^ p - 1) ∧
        ∀ b : ℕ, 1 ≤ b → b < m → ¬ (2 * b * p + 1) ∣ (2 ^ p - 1) := by
  have hpow : (2 : ℕ) ^ 3 ≤ 2 ^ p :=
    pow_le_pow_right₀ (by decide : 1 ≤ (2 : ℕ)) hp3
  have hbig : 8 ≤ (2 : ℕ) ^ p := hpow
  have hne : (2 : ℕ) ^ p - 1 ≠ 1 := by omega
  have hmin (b : ℕ) (hb : 1 ≤ b) (hd : (2 * b * p + 1) ∣ (2 ^ p - 1)) :
      step p ≤ 2 * b * p + 1 := by
    have hpos : 0 < 2 * b * p := Nat.mul_pos (by omega) hp.pos
    exact Nat.minFac_le_of_dvd (by omega) hd
  constructor
  · intro he
    refine ⟨he ▸ step_dvd p, ?_⟩
    intro b hb hlt hd
    have hle := hmin b hb hd
    rw [he] at hle
    have hstrict : 2 * b * p < 2 * m * p :=
      Nat.mul_lt_mul_of_pos_right (by omega) hp.pos
    omega
  · rintro ⟨hd, hnone⟩
    have hpr : (step p).Prime := Nat.minFac_prime hne
    obtain ⟨b, hb, he⟩ := progression hp hp3 hpr (step_dvd p)
    have hbm : m ≤ b := by
      by_contra hn
      apply hnone b hb (by omega)
      exact he ▸ step_dvd p
    have hle := hmin m hm hd
    apply le_antisymm hle
    rw [he]
    exact Nat.add_le_add_right (Nat.mul_le_mul_right p (show 2 * m ≤ 2 * b by omega)) 1

/-- Only selected successors with a short multiplier survive outside the small image. -/
theorem selected_iff {t q : ℕ} (ht : 2 ≤ t) (hq : q.Prime) (hq3 : 3 ≤ q)
    (hb : q ≤ 2 * t ^ 2) :
    q ∉ excluded t ∧ ¬ IsRoot q ↔
      ∃ p m : ℕ, p.Prime ∧ 2 * t < p ∧ step p = q ∧
        1 ≤ m ∧ 2 * m < t ∧ q = 2 * m * p + 1 := by
  constructor
  · rintro ⟨hout, hnr⟩
    have hex : ∃ p : ℕ, p.Prime ∧ 3 ≤ p ∧ step p = q := by
      by_contra hn
      exact hnr ⟨hq, hq3, hn⟩
    obtain ⟨p, hp, hp3, he⟩ := hex
    have hpt : 2 * t < p := by
      by_contra hn
      exact hout (mem_excluded.mpr (Or.inr ⟨p, hp, hp3, by omega, he⟩))
    obtain ⟨m, hm, heq⟩ := progression hp hp3 hq (he ▸ step_dvd p)
    have hsmall : 2 * m < t := by
      by_contra hn
      have hbad : 2 * t ^ 2 ≤ 2 * m * p := by
        calc
          _ = t * (2 * t) := by ring
          _ ≤ _ := Nat.mul_le_mul (by omega) hpt.le
      omega
    exact ⟨p, m, hp, hpt, he, hm, hsmall, heq⟩
  · rintro ⟨p, _, hp, hpt, he, _⟩
    constructor
    · intro hin
      rcases mem_excluded.mp hin with heq | ⟨r, hr, _, hrt, hre⟩
      · omega
      · have := predecessor_unique hp hr hq he hre
        omega
    · exact fun h => h.2.2 ⟨p, hp, by omega, he⟩

/-- The predecessor and multiplier indexing a selected entry are unique. -/
theorem selected_unique {p r q m b : ℕ} (hp : p.Prime) (hr : r.Prime) (hq : q.Prime)
    (h1 : step p = q) (h2 : step r = q)
    (hm : q = 2 * m * p + 1) (hb : q = 2 * b * r + 1) :
    p = r ∧ m = b := by
  have he := predecessor_unique hp hr hq h1 h2
  subst r
  have hc : 2 * m * p = 2 * b * p := Nat.add_right_cancel (hm.symm.trans hb)
  have hx : 2 * m = 2 * b := mul_right_cancel₀ hp.ne_zero hc
  exact ⟨rfl, by omega⟩

end MasterPackage.HardyLittlewood.PrimeRoot
