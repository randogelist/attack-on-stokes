import Zeta7Spine.L1RNG.RationalProfile_uncompiled
import Zeta7Spine.L1RNG.MatrixSieve_uncompiled
import Mathlib.Algebra.BigOperators.Option

/-!
E03. Separate finite raw seeds from interpreted mathematical generators.
A registry fixes the semantics of finite codes before sampling. The
registry type is an interface; no concrete executable decoder is asserted.
An exceptional bucket is mandatory: every actual small prime has one tag.
-/

set_option autoImplicit false
noncomputable section
open scoped BigOperators

namespace Zeta7Spine.L1RNG

structure DecodedSeed (s : Seed) where
  family : MomentFamily
  scales : ℕ → Prop
  bucket : ℕ → ℕ → Option s.profile.Index
  rankTerms : ℕ → ℕ → List (ℕ × ℕ)

/-- A fixed interpreter, not an existentially chosen family after a hit. -/
abbrev Registry := (s : Seed) → Option (DecodedSeed s)

namespace DecodedSeed

def bound {s : Seed} (d : DecodedSeed s) (k p : ℕ) : ℕ :=
  rankBudget (d.rankTerms k p)

def bucketPrimes {s : Seed} (d : DecodedSeed s) (k : ℕ)
    (tag : Option s.profile.Index) : Finset ℕ :=
  (d.family.smallPrimes k).filter (fun p => d.bucket k p = tag)

def bucketMass {s : Seed} (d : DecodedSeed s) (k : ℕ)
    (tag : Option s.profile.Index) : ℝ :=
  ∑ p ∈ d.bucketPrimes k tag, Real.log (p : ℝ)

def bucketCost {s : Seed} (d : DecodedSeed s) (k : ℕ)
    (tag : Option s.profile.Index) : ℝ :=
  ∑ p ∈ d.bucketPrimes k tag,
    (d.family.cost k p : ℝ) * Real.log (p : ℝ)

theorem bucket_mem_small {s : Seed} (d : DecodedSeed s)
    (k p : ℕ) (tag : Option s.profile.Index)
    (hp : p ∈ d.bucketPrimes k tag) : p ∈ d.family.smallPrimes k :=
  (Finset.mem_filter.mp hp).1

/-- Exact partition: every actual prime is charged once, even if exceptional. -/
theorem total_cost {s : Seed} (d : DecodedSeed s) (k : ℕ) :
    Real.log (d.family.smallDenominator k : ℝ) =
      d.bucketCost k none + ∑ i : s.profile.Index, d.bucketCost k (some i) := by
  classical
  have hmaps : ∀ p ∈ d.family.smallPrimes k,
      d.bucket k p ∈ (Finset.univ : Finset s.profile.Index).insertNone := by
    intro p hp
    cases d.bucket k p <;> simp
  have h := Finset.sum_fiberwise_of_maps_to
    (g := d.bucket k) hmaps
    (fun p => (d.family.cost k p : ℝ) * Real.log (p : ℝ))
  change (∑ tag ∈ (Finset.univ : Finset s.profile.Index).insertNone,
      d.bucketCost k tag) =
    ∑ p ∈ d.family.smallPrimes k,
      (d.family.cost k p : ℝ) * Real.log (p : ℝ) at h
  rw [Finset.sum_insertNone] at h
  rw [d.family.log_smallDenominator k]
  exact h.symm

/-- A local rank-budget certificate and a height bound imply the
weighted prime-window estimate for one regular bucket. -/
theorem bucket_cost_le {s : Seed} (d : DecodedSeed s) (k : ℕ)
    (i : s.profile.Index)
    (hlocal : ∀ p ∈ d.bucketPrimes k (some i),
      d.family.cost k p ≤ d.bound k p)
    (hheight : ∀ p ∈ d.bucketPrimes k (some i),
      (d.bound k p : ℝ) ≤ (k : ℝ) * (s.profile.height i : ℝ)) :
    d.bucketCost k (some i) ≤
      ((k : ℝ) * (s.profile.height i : ℝ)) * d.bucketMass k (some i) := by
  unfold bucketCost bucketMass
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro p hp
  have hle : (d.family.cost k p : ℝ) ≤ (d.bound k p : ℝ) := by
    exact_mod_cast (hlocal p hp)
  exact mul_le_mul_of_nonneg_right (hle.trans (hheight p hp))
    (d.family.log_prime_nonneg k p (d.bucket_mem_small k p (some i) hp))

end DecodedSeed

end Zeta7Spine.L1RNG
