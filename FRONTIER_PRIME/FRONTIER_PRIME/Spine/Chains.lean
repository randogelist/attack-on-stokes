import Mathlib
import PrimeRootDecomposition

/-!
# Root chains and the two-step prime pattern

The index in `node` starts two steps after the root. This lets a single
injective parametrization count all nodes of depth at least two.
-/

namespace FrontierPrime

open PrimeSeedAdmissibility

def node (z : PrimeRoot × ℕ) : ℕ :=
  primeChain z.1.val (z.2 + 2)

theorem node_injective : Function.Injective node := by
  intro x y heq
  obtain ⟨hr, hn⟩ :=
    prime_root_chain_unique x.1.property y.1.property (x.2 + 2) (y.2 + 2) heq
  exact Prod.ext (Subtype.ext hr) (Nat.add_right_cancel hn)

def deep (q : ℕ) : Prop :=
  ∃ t : ℕ, Nat.Prime t ∧ 3 ≤ t ∧ primeStep (primeStep t) = q

theorem node_deep (z : PrimeRoot × ℕ) : deep (node z) := by
  have ht := primeChain_invariant z.1.property.1 z.1.property.2.1 z.2
  exact ⟨primeChain z.1.val z.2, ht.1, ht.2, rfl⟩

theorem step_form {r : ℕ} (hp : Nat.Prime r) (hr : 3 ≤ r) :
    ∃ a : ℕ, 2 ≤ a ∧ 2 ∣ a ∧ primeStep r = a * r + 1 := by
  have hs := MERSENNE_SEED_CANONICAL_PRIME_SUCCESSOR hp hr
  obtain ⟨k, hk⟩ := hs.progression
  have htwo : 2 ≤ primeStep r := hs.prime.two_le
  have hpos : 0 < k := by
    by_contra h
    have hz : k = 0 := by omega
    rw [hz, Nat.mul_zero] at hk
    omega
  refine ⟨2 * k, by omega, ⟨k, rfl⟩, ?_⟩
  calc
    primeStep r = primeStep r - 1 + 1 := by omega
    _ = 2 * r * k + 1 := by rw [hk]
    _ = 2 * k * r + 1 := by ring

theorem step_le_chain {r h : ℕ} (hp : Nat.Prime r) (hr : 3 ≤ r) (hh : 1 ≤ h) :
    primeStep r ≤ primeChain r h := by
  have hm : StrictMono (primeChain r) :=
    strictMono_nat_of_lt_succ (primeChain_step_gt hp hr)
  change primeChain r 1 ≤ primeChain r h
  exact hm.monotone hh

theorem deep_forms {q : ℕ} (h : deep q) :
    ∃ t a b : ℕ, 3 ≤ t ∧ Nat.Prime t ∧ 2 ≤ a ∧ 2 ∣ a ∧ 2 ≤ b ∧ 2 ∣ b ∧
      Nat.Prime (a * t + 1) ∧ Nat.Prime (b * (a * t + 1) + 1) ∧
      b * (a * t + 1) + 1 = q := by
  obtain ⟨t, hp, ht, hq⟩ := h
  obtain ⟨a, ha, hea, hfirst⟩ := step_form hp ht
  have hp₁ := primeStep_prime hp
  have ht₁ : 3 ≤ primeStep t := ht.trans (primeStep_gt hp).le
  obtain ⟨b, hb, heb, hsecond⟩ := step_form hp₁ ht₁
  have hp₂ := primeStep_prime hp₁
  rw [hsecond, hfirst] at hp₂ hq
  rw [hfirst] at hp₁
  exact ⟨t, a, b, ht, hp, ha, hea, hb, heb, hp₁, hp₂, hq⟩

end FrontierPrime
