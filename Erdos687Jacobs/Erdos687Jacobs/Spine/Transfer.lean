import Erdos687Jacobs.Spine.CRT
import Mathlib.Data.Real.Basic
import Mathlib.NumberTheory.Primorial
import Mathlib.NumberTheory.PrimeCounting

open Nat
open scoped Function

namespace Erdos687Jacobs.Spine

/-- The exact Jacobsthal bound interface used by the external
OpenAI Math result. This remains an explicit CX input in this package. -/
def IsJacobsthalBound (k m : ℕ) : Prop :=
  ∀ n : ℕ, 0 < n → n.primeFactors.card ≤ k →
    ∀ t : ℤ, ∃ i : ℕ, i < m ∧ (t + i).natAbs.Coprime n

/-- Quadratic Jacobsthal input, kept explicit rather than hidden as an axiom. -/
def JacobsthalQuadratic : Prop :=
  ∃ C : ℝ, 0 < C ∧
    ∀ k : ℕ, 0 < k →
      ∃ m : ℕ, IsJacobsthalBound k m ∧ (m : ℝ) ≤ C * (k : ℝ) ^ 2

/-- For every assignment of one forbidden residue at each prime up to x,
there is a survivor in a uniformly bounded initial interval. The bound is
quadratic in the number of primes. This is the finite covering transfer
needed for Erdős problem 687. -/
theorem quadraticCoveringTransfer (hJ : JacobsthalQuadratic) :
    ∃ C : ℝ, 0 < C ∧
      ∀ x : ℕ, 2 ≤ x →
        ∀ a : ℕ → ℕ,
          ∃ m : ℕ, (m : ℝ) ≤ C * (Nat.primeCounting x : ℝ) ^ 2 ∧
            ∃ i : ℕ, i < m ∧
              ∀ p ∈ primesLE x, i % p ≠ a p % p := by
  rcases hJ with ⟨C, hCpos, hC⟩
  refine ⟨C, hCpos, ?_⟩
  intro x hx a
  have hk : 0 < Nat.primeCounting x := by
    rw [← primesLE_card_eq_primeCounting]
    exact Finset.card_pos.mpr ⟨2, mem_primesLE.mpr ⟨hx, prime_two⟩⟩
  rcases hC (Nat.primeCounting x) hk with ⟨m, hm, hmbound⟩
  have hω : (primorial x).primeFactors.card ≤ Nat.primeCounting x := by
    rw [primeFactors_primorial, primesLE_card_eq_primeCounting]
  obtain ⟨t, ht⟩ := crtShift x a
  obtain ⟨i, hi, hcop⟩ :=
    hm (primorial x) (primorial_pos x) hω (t : ℤ)
  have hcop' : Coprime (t + i) (primorial x) := by
    have hnat := hcop
    rw [Int.natAbs_add_of_nonneg (by positivity) (by positivity)] at hnat
    simpa using hnat
  refine ⟨m, hmbound, i, hi, ?_⟩
  intro p hp hbad
  let hpP := prime_of_mem_primesLE hp
  have hp0 : 0 < p := hpP.pos
  have hres : ((p - a p % p) % p + a p % p) % p = 0 := by
    let r := a p % p
    have hr : r < p := Nat.mod_lt _ hp0
    by_cases hr0 : r = 0
    · simp [r, hr0]
    · have hsublt : p - r < p := Nat.sub_lt hp0 (Nat.pos_of_ne_zero hr0)
      change ((p - r) % p + r) % p = 0
      rw [Nat.mod_eq_of_lt hsublt]
      rw [Nat.sub_add_cancel (Nat.le_of_lt hr), Nat.mod_self]
  have hsum : (t + i) % p = 0 := by
    calc
      (t + i) % p = ((t % p) + (i % p)) % p := Nat.add_mod _ _ _
      _ = ((p - a p % p) % p + a p % p) % p := by
        rw [ht p hp, hbad]
      _ = 0 := hres
  have hdiv : p ∣ t + i := Nat.dvd_iff_mod_eq_zero.mpr hsum
  have hpdiv : p ∣ primorial x :=
    hpP.dvd_primorial_iff.mpr (le_of_mem_primesLE hp)
  have hgcd : p ∣ Nat.gcd (t + i) (primorial x) := Nat.dvd_gcd hdiv hpdiv
  change Nat.gcd (t + i) (primorial x) = 1 at hcop'
  rw [hcop'] at hgcd
  exact hpP.not_dvd_one hgcd

end Erdos687Jacobs.Spine
