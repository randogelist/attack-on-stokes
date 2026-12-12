import BKQRH_ODD_ZETA_IRRATIONALITY.Spine.PrimePairs

/-!
# Growth of the BKQR prime weight

The subprogression of primes congruent to one modulo the product of the
odd order and the factorial has unbounded elements. Each such element
contributes at least one half. No prime counting asymptotic is needed.
-/

noncomputable section

open Filter

namespace BKQ

theorem primeWeight_ge_half (k p : ℕ) (hp : 1 < p) (hd : oddOrder k ∣ p - 1) :
    1 / 2 ≤ primeWeight k p := by
  have hg : (2 : ℝ) ≤ oddOrder k := by
    exact_mod_cast (show 2 ≤ oddOrder k by unfold oddOrder; omega)
  have hv : 1 ≤ padicValNat (oddOrder k) (p - 1) :=
    (wholeBase_iff k 1 (p - 1) (by omega)).mp (by simpa only [pow_one] using hd)
  have he : 5 * padicValNat (oddOrder k) (p - 1) ≠ 0 := by omega
  have hpow := hg.trans (le_self_pow₀ (by linarith : 1 ≤ (oddOrder k : ℝ)) he)
  have hdiv := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2) hpow
  unfold primeWeight
  linarith only [hdiv]

theorem primeWindow_mono (j : ℕ) {X Y : ℕ} (h : X ≤ Y) :
    primeWindow j X ⊆ primeWindow j Y := by
  intro p hp
  obtain ⟨hr, hcond⟩ := Finset.mem_filter.mp hp
  have hx := Finset.mem_range.mp hr
  exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hcond⟩

theorem pairMass_mono (k j : ℕ) : Monotone (pairMass k j) := by
  intro X Y h
  unfold pairMass
  exact Finset.sum_le_sum_of_subset_of_nonneg (primeWindow_mono j h)
    (fun p _ _ => primeWeight_nonneg k p)

/-- Every cutoff admits a later prime that adds at least half a unit of mass. -/
theorem pairMass_step (k j X : ℕ) :
    ∃ p > X, 1 / 2 + pairMass k j X ≤ pairMass k j p := by
  have hq : oddOrder k * (j + 1).factorial ≠ 0 :=
    mul_ne_zero (by unfold oddOrder; omega) (Nat.factorial_ne_zero _)
  obtain ⟨p, hp, hXp, hmod⟩ := Nat.exists_prime_gt_modEq_one X hq
  have hd : oddOrder k * (j + 1).factorial ∣ p - 1 := hmod.symm.dvd'
  have hg : oddOrder k ∣ p - 1 := (dvd_mul_right _ _).trans hd
  have hj : (j + 1).factorial ∣ p - 1 := (dvd_mul_left _ _).trans hd
  have hmem : p ∈ primeWindow j p :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hp, hj⟩
  have hnew : p ∉ primeWindow j X := by
    intro h
    have := Finset.mem_range.mp (Finset.mem_filter.mp h).1
    omega
  have hsub : insert p (primeWindow j X) ⊆ primeWindow j p :=
    Finset.insert_subset_iff.mpr ⟨hmem, primeWindow_mono j hXp.le⟩
  refine ⟨p, hXp, ?_⟩
  calc
    1 / 2 + pairMass k j X ≤ primeWeight k p + pairMass k j X :=
      add_le_add (primeWeight_ge_half k p hp.one_lt hg) le_rfl
    _ = ∑ q ∈ insert p (primeWindow j X), primeWeight k q := by
      simp only [Finset.sum_insert hnew, pairMass]
    _ ≤ pairMass k j p := by
      unfold pairMass
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun q _ _ => primeWeight_nonneg k q)

/-- The denominator tends to infinity for every fixed order and progression. -/
theorem pairMass_atTop (k j : ℕ) : Tendsto (pairMass k j) atTop atTop := by
  have h : ∀ n : ℕ, ∃ X : ℕ, (n : ℝ) / 2 ≤ pairMass k j X := by
    intro n
    induction n with
    | zero =>
      refine ⟨0, ?_⟩
      rw [Nat.cast_zero, zero_div]
      unfold pairMass
      exact Finset.sum_nonneg fun p _ => primeWeight_nonneg k p
    | succ n ih =>
      obtain ⟨X, hX⟩ := ih
      obtain ⟨p, _, hp⟩ := pairMass_step k j X
      refine ⟨p, ?_⟩
      rw [Nat.cast_succ]
      linarith only [hX, hp]
  refine tendsto_atTop.2 fun b => ?_
  obtain ⟨n, hn⟩ := exists_nat_gt (2 * b)
  obtain ⟨X, hX⟩ := h n
  filter_upwards [eventually_ge_atTop X] with Y hY
  exact le_trans (by linarith only [hn, hX] : b ≤ pairMass k j X) (pairMass_mono k j hY)

end BKQ

end
