import Mathlib

/-! Explicit cube roots at every prime divisor of 1 + 108 n^6. -/

set_option autoImplicit false

noncomputable section
namespace CubicPrimeWitnesses

open Finset

def F (n : ℕ) : ℕ := 1 + 108*n^6

def split (p : ℕ) : Prop :=
  p.Prime ∧ ∃ a b c : ZMod p,
    a^3 = 2 ∧ b^3 = 2 ∧ c^3 = 2 ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c

section Explicit

variable {K : Type*} [CommRing K]

def rootA (t : K) : K := -6*t^2
def rootB (t : K) : K := 3*t^2*(1+18*t^3)
def rootC (t : K) : K := 3*t^2*(1-18*t^3)

theorem cubes (t : K) (h : 1 + 108*t^6 = 0) :
    (rootA t)^3 = 2 ∧ (rootB t)^3 = 2 ∧ (rootC t)^3 = 2 := by
  unfold rootA rootB rootC
  refine ⟨?_, ?_, ?_⟩
  · linear_combination (-2) * h
  · linear_combination (-2 + 243*t^6 + 1458*t^9) * h
  · linear_combination (-2 + 243*t^6 - 1458*t^9) * h

theorem differences (t : K) (h : 1 + 108*t^6 = 0) :
    (rootA t - rootB t) * (rootA t - rootC t) * (rootB t - rootC t)
      = 11664*t^9 := by
  unfold rootA rootB rootC
  linear_combination (-2916*t^9) * h

end Explicit

theorem three_roots {K : Type*} [Field K] (t : K)
    (h : 1 + 108*t^6 = 0) (h6 : (6 : K) ≠ 0) :
    ∃ a b c : K, a^3 = 2 ∧ b^3 = 2 ∧ c^3 = 2 ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c := by
  have ht : t ≠ 0 := by
    intro hz
    simp [hz] at h
  have hu : (11664 : K) ≠ 0 := by
    intro hz
    apply pow_ne_zero 6 h6
    linear_combination 4 * hz
  have hn : (rootA t - rootB t) * (rootA t - rootC t) * (rootB t - rootC t) ≠ 0 := by
    rw [differences t h]
    exact mul_ne_zero hu (pow_ne_zero _ ht)
  obtain ⟨ha, hb, hc⟩ := cubes t h
  refine ⟨rootA t, rootB t, rootC t, ha, hb, hc, ?_, ?_, ?_⟩
  · intro he
    exact hn (by rw [he, sub_self, zero_mul, zero_mul])
  · intro he
    exact hn (by rw [he, sub_self, mul_zero, zero_mul])
  · intro he
    exact hn (by rw [he, sub_self, mul_zero])

theorem split_of_dvd {n p : ℕ} (hp : p.Prime) (hd : p ∣ F n) : split p := by
  letI : Fact p.Prime := ⟨hp⟩
  have hz : (F n : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hd
  have he : (1 : ZMod p) + 108*(n : ZMod p)^6 = 0 := by
    simpa [F] using hz
  have h6 : (6 : ZMod p) ≠ 0 := by
    intro h
    have bad : (1 : ZMod p) = 0 := by
      linear_combination he - 18*(n : ZMod p)^6 * h
    exact one_ne_zero bad
  exact ⟨hp, three_roots (n : ZMod p) he h6⟩

def E01 : Prop :=
  ∀ n p : ℕ, p.Prime → p ∣ F n → p % 6 = 1 ∧ split p

def blockProduct (N : ℕ) : ℕ := ∏ n ∈ Icc 1 N, F n

def blockLcm (N : ℕ) : ℕ := (Icc 1 N).lcm F

def E02 : Prop :=
  ∀ N : ℕ, 1 ≤ N →
    blockProduct N ∣ (Nat.factorial (N-1) * blockLcm N)^6 ∧
    108^N * N^6 ≤ (blockLcm N)^6

def largeFactors (B : ℕ) : Finset ℕ :=
  (blockProduct (64 * B)).primeFactors.filter (fun p => B < p)

def E03 : Prop :=
  ∀ B : ℕ, 1 ≤ B →
    4^B < (∏ p ∈ largeFactors B, p) ∧
    ∀ p ∈ largeFactors B, split p ∧ p ≤ F (64 * B)

/-- If p is not 1 modulo 3, Fermat forces any two cube roots to agree. -/
private theorem residue_three {p : ℕ} (hs : split p) : p % 3 = 1 := by
  obtain ⟨hp, a, b, _, ha, hb, _, hab, _, _⟩ := hs
  letI : Fact p.Prime := ⟨hp⟩
  have hp2 := hp.two_le
  by_contra hn
  obtain ⟨k, hk⟩ : ∃ k : ℕ, 3 * k = p ∨ 3 * k = (p - 1) + p := by
    by_cases h : p % 3 = 0
    · exact ⟨p / 3, Or.inl (by omega)⟩
    · exact ⟨((p - 1) + p) / 3, Or.inr (by omega)⟩
  have uniq (x : ZMod p) (hx : x^3 = 2) : x = (2 : ZMod p)^k := by
    rw [← hx, ← pow_mul]
    rcases hk with h | h
    · rw [h, ZMod.pow_card]
    · rw [h, pow_add, ZMod.pow_card]
      by_cases h0 : x = 0
      · rw [h0, mul_zero]
      · rw [ZMod.pow_card_sub_one_eq_one h0, one_mul]
  exact hab ((uniq a ha).trans (uniq b hb).symm)

theorem e01 : E01 := by
  intro n p hp hd
  have hs := split_of_dvd hp hd
  have h3 := residue_three hs
  have hodd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left (by omega)
  exact ⟨by omega, hs⟩

end CubicPrimeWitnesses
end
