import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.NumberTheory.PrimeCounting

open Nat
open scoped Function

namespace Erdos687Jacobs.Spine

/-- A simultaneous shift turns each forbidden residue into divisibility
by the corresponding prime. Residues are normalized modulo the prime. -/
theorem crtShift (x : ℕ) (a : ℕ → ℕ) :
    ∃ t : ℕ, ∀ p ∈ primesLE x,
      t % p = (p - a p % p) % p := by
  have hpair : Set.Pairwise (primesLE x : Set ℕ) (Coprime on id) := by
    intro p hp q hq hpq
    exact (coprime_primes (prime_of_mem_primesLE hp)
      (prime_of_mem_primesLE hq)).mpr hpq
  let crt := chineseRemainderOfFinset
    (fun p : ℕ => p - a p % p) id (primesLE x)
    (by
      intro p hp
      exact (prime_of_mem_primesLE hp).ne_zero)
    hpair
  exact ⟨crt.1, fun p hp => crt.2 p hp⟩

end Erdos687Jacobs.Spine
