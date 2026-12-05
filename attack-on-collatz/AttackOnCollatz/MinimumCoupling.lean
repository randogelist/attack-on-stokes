import AttackOnCollatz.PrefixIdentities

set_option autoImplicit false
noncomputable section

namespace AttackOnCollatz

theorem iterate_add (a b n : ℕ) :
    iterate (a + b) n = iterate b (iterate a n) := by
  induction a generalizing n with
  | zero => simp [iterate]
  | succ a ih =>
      rw [Nat.succ_add]
      change iterate (a + b) (step n) = iterate b (iterate a (step n))
      exact ih (step n)

theorem orbitMinimum_attained (n : ℕ) :
    ∃ t : ℕ, iterate t n = orbitMinimum n := by
  classical
  unfold orbitMinimum
  exact Nat.find_spec _

theorem orbitMinimum_le_iterate (t n : ℕ) :
    orbitMinimum n ≤ iterate t n := by
  classical
  unfold orbitMinimum
  exact Nat.find_min' _ ⟨t, rfl⟩

theorem orbitMinimum_le_tail (j n : ℕ) :
    orbitMinimum n ≤ orbitMinimum (iterate j n) := by
  obtain ⟨t, ht⟩ := orbitMinimum_attained (iterate j n)
  rw [← ht, ← iterate_add]
  exact orbitMinimum_le_iterate (j + t) n

/-- A prefix above a barrier cannot contain the minimum if the orbit later
reaches at most the barrier. This is about the actual infinite orbit. -/
theorem orbitMinimum_eq_tail_of_barrier (n j M : ℕ)
    (hprefix : ∀ t < j, M < iterate t n)
    (hmin : orbitMinimum n ≤ M) :
    orbitMinimum n = orbitMinimum (iterate j n) := by
  apply le_antisymm (orbitMinimum_le_tail j n)
  obtain ⟨t, ht⟩ := orbitMinimum_attained n
  have hj : j ≤ t := by
    by_contra hn
    have hp := hprefix t (by omega)
    rw [ht] at hp
    omega
  have hsplit : j + (t - j) = t := by omega
  have ht' : iterate (t - j) (iterate j n) = orbitMinimum n := by
    rw [← iterate_add, hsplit, ht]
  rw [← ht']
  exact orbitMinimum_le_iterate (t - j) (iterate j n)

/-- Early coalescence preserves actual minima once both minima are below the
prefix barrier. Balanced odd counts are not needed for this implication;
they are only used by the quantitative residue-coalescence estimate. -/
theorem orbitMinimum_eq_of_merge_of_barrier (n m j M : ℕ)
    (hmerge : iterate j n = iterate j m)
    (hn : ∀ t < j, M < iterate t n)
    (hm : ∀ t < j, M < iterate t m)
    (hnMin : orbitMinimum n ≤ M) (hmMin : orbitMinimum m ≤ M) :
    orbitMinimum n = orbitMinimum m := by
  rw [orbitMinimum_eq_tail_of_barrier n j M hn hnMin,
      orbitMinimum_eq_tail_of_barrier m j M hm hmMin, hmerge]

theorem prefix_above_of_scale (n t M : ℕ) (h : 2 ^ t * M < n) :
    M < iterate t n := by
  by_contra hn
  have hh : iterate t n ≤ M := by omega
  have hle := Nat.mul_le_mul_left (2 ^ t) hh
  have hlower := iterate_lower t n
  omega

/-- A wholly finite sufficient test for equality of actual minima. -/
theorem orbitMinimum_eq_of_finite_witness (n m j M a b : ℕ)
    (hmerge : iterate j n = iterate j m)
    (hn : ∀ t < j, 2 ^ t * M < n)
    (hm : ∀ t < j, 2 ^ t * M < m)
    (ha : iterate a n ≤ M) (hb : iterate b m ≤ M) :
    orbitMinimum n = orbitMinimum m :=
  orbitMinimum_eq_of_merge_of_barrier n m j M hmerge
    (fun t ht => prefix_above_of_scale n t M (hn t ht))
    (fun t ht => prefix_above_of_scale m t M (hm t ht))
    ((orbitMinimum_le_iterate a n).trans ha)
    ((orbitMinimum_le_iterate b m).trans hb)

end AttackOnCollatz
