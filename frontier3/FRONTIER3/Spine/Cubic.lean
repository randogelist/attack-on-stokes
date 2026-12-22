import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 4000000
noncomputable section
namespace FRONTIER3

/-! E01. A cubic residue count and its two finite projections. -/

def cubicRoots (F : Type*) [Field F] [Fintype F] [DecidableEq F] : Finset F :=
  Finset.univ.filter (fun x : F => x ^ 3 = 2)

/-- Two distinct roots force a third, namely -a-b. -/
theorem root_count {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0) :
    (cubicRoots F).card = 0 ∨ (cubicRoots F).card = 1 ∨ (cubicRoots F).card = 3 := by
  by_cases ha : ∃ a : F, a ^ 3 = 2
  · obtain ⟨a, ha⟩ := ha
    by_cases hb : ∃ b : F, b ^ 3 = 2 ∧ a ≠ b
    · obtain ⟨b, hb, hab⟩ := hb
      have prod : (a-b) * (a^2 + a*b + b^2) = 0 := by linear_combination ha - hb
      have eq := (mul_eq_zero.mp prod).resolve_left (sub_ne_zero.mpr hab)
      have nz (x : F) (hx : x^3 = 2) : x ≠ 0 := by
        intro he
        rw [he, zero_pow (by decide : 3 ≠ 0)] at hx
        exact h2 hx.symm
      let c := -a-b
      have hac : a ≠ c := by
        intro hc
        dsimp [c] at hc
        have he : b = -2*a := by linear_combination hc
        rw [he] at eq
        apply mul_ne_zero h3 (pow_ne_zero 2 (nz a ha))
        linear_combination eq
      have hbc : b ≠ c := by
        intro hc
        dsimp [c] at hc
        have he : a = -2*b := by linear_combination hc
        rw [he] at eq
        apply mul_ne_zero h3 (pow_ne_zero 2 (nz b hb))
        linear_combination eq
      have fact (x : F) : (x-a)*(x-b)*(x-c) = x^3 - 2 := by
        dsimp [c]
        linear_combination (a - x) * eq - ha
      have hs : cubicRoots F = {a,b,c} := by
        ext x
        simp only [cubicRoots, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_insert, Finset.mem_singleton]
        rw [← sub_eq_zero, ← fact x]
        simp only [mul_eq_zero, sub_eq_zero, or_assoc]
      have hA : a ∉ ({b,c} : Finset F) := by simp [hab, hac]
      have hB : b ∉ ({c} : Finset F) := by simp [hbc]
      refine Or.inr (Or.inr ?_)
      rw [hs, Finset.card_insert_of_notMem hA, Finset.card_insert_of_notMem hB,
        Finset.card_singleton]
    · have hs : cubicRoots F = {a} := by
        ext x
        simp only [cubicRoots, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_singleton]
        constructor
        · intro hx
          by_contra hne
          exact hb ⟨x, hx, Ne.symm hne⟩
        · intro hx
          rw [hx]
          exact ha
      exact Or.inr (Or.inl (by rw [hs, Finset.card_singleton]))
  · have hs : cubicRoots F = ∅ := by
      ext x
      simp [cubicRoots, show x ^ 3 ≠ 2 from fun hx => ha ⟨x,hx⟩]
    exact Or.inl (by rw [hs]; simp)

def cubic (p : ℕ) : ℤ :=
  if hp : p.Prime then
    letI : Fact p.Prime := ⟨hp⟩
    1 - ((cubicRoots (ZMod p)).card : ℤ)
  else 0

def LocalLaw (d : ℕ → ℤ) : Prop :=
  d 2 = 0 ∧ d 3 = 0 ∧ ∀ p : ℕ, p.Prime → 3 < p →
    d p = -2 ∨ d p = 0 ∨ d p = 1

theorem cubicLaw : LocalLaw cubic := by
  refine ⟨by decide, by decide, ?_⟩
  intro p hp hgt
  letI : Fact p.Prime := ⟨hp⟩
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro hz
    have hd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using hz)
    have := Nat.le_of_dvd (by decide : 0 < 2) hd
    omega
  have h3 : (3 : ZMod p) ≠ 0 := by
    intro hz
    have hd : p ∣ 3 := (ZMod.natCast_eq_zero_iff 3 p).mp (by simpa using hz)
    exact (not_le_of_gt hgt) (Nat.le_of_dvd (by decide : 0 < 3) hd)
  simp only [cubic, dif_pos hp]
  rcases root_count (F := ZMod p) h2 h3 with hz | hz | hz <;> norm_num [hz]

def primes (m : ℕ) : Finset ℕ := (Finset.Icc 2 (m^2)).filter Nat.Prime
def D (d : ℕ → ℤ) (m : ℕ) : ℚ := ∑ p ∈ primes m, (d p : ℚ)
def T (d : ℕ → ℤ) (m : ℕ) : ℚ := ∑ p ∈ primes m, (d p : ℚ)^2
def e (m : ℕ) : ℚ := if 2 ≤ m then 1 else 0

def localE (d : ℕ → ℤ) (p : ℕ) : ℚ :=
  if p = 3 then 1 else if d p = 0 then 0 else 2
def localL (d : ℕ → ℤ) (p : ℕ) : ℚ :=
  if p = 3 then 1 else if d p = -2 then 6 else 0
def E (d : ℕ → ℤ) (m : ℕ) : ℚ := ∑ p ∈ primes m, localE d p
def L (d : ℕ → ℤ) (m : ℕ) : ℚ := ∑ p ∈ primes m, localL d p

theorem localRows (d : ℕ → ℤ) (hd : LocalLaw d) (p : ℕ) (hp : p.Prime) :
    localE d p = (d p : ℚ)^2 + (d p : ℚ) + (if p = 3 then 1 else 0) ∧
    localL d p = (d p : ℚ)^2 - (d p : ℚ) + (if p = 3 then 1 else 0) := by
  by_cases h3 : p = 3
  · subst p
    norm_num [localE, localL, hd.2.1]
  have hv : d p = -2 ∨ d p = 0 ∨ d p = 1 := by
    by_cases h2 : p = 2
    · subst p
      exact Or.inr (Or.inl hd.1)
    have := hp.two_le
    exact hd.2.2 p hp (by omega)
  rcases hv with he | he | he <;> norm_num [localE, localL, h3, he]

theorem correction (m : ℕ) : (∑ p ∈ primes m, if p = 3 then (1 : ℚ) else 0) = e m := by
  have hm : 3 ≤ m^2 ↔ 2 ≤ m := by
    constructor
    · intro h
      by_contra hn
      have : m = 0 ∨ m = 1 := by omega
      rcases this with rfl | rfl <;> norm_num at h
    · intro h
      rw [pow_two]
      exact le_trans (by decide : 3 ≤ 2*2) (Nat.mul_le_mul h h)
  rw [Finset.sum_ite_eq' (primes m) 3 (fun _ => (1 : ℚ))]
  simp [primes, e, Nat.prime_three, hm, show (2 : ℕ) ≤ 3 by decide]

theorem reconstruct (d : ℕ → ℤ) (hd : LocalLaw d) (m : ℕ) :
    E d m = T d m + D d m + e m ∧ L d m = T d m - D d m + e m := by
  rw [← correction m]
  unfold E L T D
  simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  constructor
  · exact Finset.sum_congr rfl fun p hp => (localRows d hd p (Finset.mem_filter.mp hp).2).1
  · exact Finset.sum_congr rfl fun p hp => (localRows d hd p (Finset.mem_filter.mp hp).2).2

end FRONTIER3
end
