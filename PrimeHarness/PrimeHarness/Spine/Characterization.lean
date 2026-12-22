import PrimeHarness.Spine.Schedule

/-!
A target can be any proposition. Its mathematical interpretation is
independent of how the checker computes or how primes are scheduled.
-/
set_option autoImplicit false

namespace PrimeHarness

/-- The goal validates every level. Failure has a persistent obstruction.
This need not make adjacent finite Boolean outcomes monotone. -/
structure Characterizes (H : Harness) (Goal : Prop) : Prop where
  levels : Goal → H.AllValid
  obstruction : ¬ Goal → ∃ D : ℕ, ∀ d : ℕ, D ≤ d → ¬ H.Valid d

namespace Characterizes

variable {H : Harness} {Goal : Prop} (A : Characterizes H Goal)

include A

theorem cofinal_iff : Cofinal H.check ↔ Goal := by
  constructor
  · intro h
    by_contra hn
    obtain ⟨D, bad⟩ := A.obstruction hn
    obtain ⟨d, M, hd, ht⟩ := h D
    exact bad d hd (H.sound d M ht)
  · intro hg D
    obtain ⟨B, hB⟩ := H.eventual D (A.levels hg D)
    exact ⟨D, B, le_rfl, hB B le_rfl⟩

theorem all_iff : H.AllValid ↔ Goal := by
  refine ⟨?_, A.levels⟩
  intro hv
  by_contra hn
  obtain ⟨D, bad⟩ := A.obstruction hn
  exact bad D le_rfl (hv D)

theorem one_prime_iff : OnePrime H.check ↔ Goal :=
  H.one_prime_iff.trans A.all_iff

theorem fixed_base_iff {p : ℕ} (hp : 2 ≤ p) :
    (∀ d, HaltsTrue H.check p d) ↔ Goal :=
  (H.fixed_base_iff hp).trans A.all_iff

theorem prime_each_iff : PrimeEach H.check ↔ Goal :=
  H.prime_each_iff.trans A.all_iff

theorem prime_input_iff :
    (∀ D : ℕ, ∃ p : ℕ, D ≤ primeLevel p ∧ primeInput H.check p = true) ↔ Goal := by
  change PrimePasses H.check primeLevel ↔ Goal
  constructor
  · intro h
    exact A.cofinal_iff.mp (primePasses_cofinal h)
  · intro hg
    exact positive_passes H (A.levels hg)

theorem persistent_failure (hn : ¬ Goal) :
    ∃ D : ℕ, ∀ d : ℕ, D ≤ d → ∀ M : ℕ, H.check d M = false := by
  obtain ⟨D, bad⟩ := A.obstruction hn
  refine ⟨D, ?_⟩
  intro d hd M
  cases h : H.check d M with
  | false => rfl
  | true => exact (bad d hd (H.sound d M h)).elim

end Characterizes
end PrimeHarness
