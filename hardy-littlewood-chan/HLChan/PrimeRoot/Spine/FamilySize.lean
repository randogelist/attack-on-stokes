import HLChan.PrimeRoot.Spine.TranslateRoster
import HLChan.PrimeRoot.Spine.Power

/-!
The full admissible families are nested, unlike the padded lists of
representatives. All k-subsets of the shifts congruent to 1 modulo the
product of the primes up to k are admissible.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section

open scoped Classical BigOperators

namespace MasterPackage.HardyLittlewood.PrimeRoot

theorem family_mono (k : ℕ) {U V : ℕ} (h : U ≤ V) : family k U ⊆ family k V := by
  intro D hD
  obtain ⟨hp, had⟩ := Finset.mem_filter.mp hD
  obtain ⟨hs, hc⟩ := Finset.mem_powersetCard.mp hp
  refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨?_, hc⟩, had⟩
  intro d hd
  obtain ⟨hl, hu⟩ := Finset.mem_Icc.mp (hs hd)
  exact Finset.mem_Icc.mpr ⟨hl, hu.trans h⟩

private theorem residue_pool (k U W : ℕ) (hw : 0 < W)
    (hdiv : ∀ p ∈ smallPrimes k, p ∣ W) :
    (U / W).choose k ≤ (family k U).card := by
  let f (i : ℕ) := 1 + i * W
  let A := (Finset.range (U / W)).image f
  have hinj : Function.Injective f := by
    intro i j h
    unfold f at h
    exact mul_right_cancel₀ hw.ne' (Nat.add_left_cancel h)
  have hc : A.card = U / W := by
    unfold A
    rw [Finset.card_image_of_injective _ hinj, Finset.card_range]
  have hs : A ⊆ Finset.Icc 1 U := by
    intro d hd
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hd
    have hu : (i + 1) * W ≤ U :=
      (Nat.le_div_iff_mul_le hw).mp (Finset.mem_range.mp hi)
    rw [add_mul, one_mul] at hu
    change 1 + i * W ∈ Finset.Icc 1 U
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hsub : A.powersetCard k ⊆ family k U := by
    intro D hD
    obtain ⟨hd, hk⟩ := Finset.mem_powersetCard.mp hD
    refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨hd.trans hs, hk⟩, ?_⟩
    intro p hp
    have hp2 := (Finset.mem_filter.mp hp).2.two_le
    have hsingle : D.image (fun d => d % p) ⊆ ({1} : Finset ℕ) := by
      intro r hr
      obtain ⟨d, hdm, rfl⟩ := Finset.mem_image.mp hr
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (hd hdm)
      have hz : i * W % p = 0 := Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_right (hdiv p hp) i)
      change (1 + i * W) % p ∈ ({1} : Finset ℕ)
      rw [Finset.mem_singleton, Nat.add_mod, hz, Nat.add_zero, Nat.mod_mod]
      exact Nat.mod_eq_of_lt (by omega)
    have hle := Finset.card_le_card hsingle
    rw [Finset.card_singleton] at hle
    exact lt_of_le_of_lt hle (show 1 < p by omega)
  have h := Finset.card_le_card hsub
  rwa [Finset.card_powersetCard, hc] at h

private theorem choose_lower (m k : ℕ) :
    (m - k) ^ k ≤ k.factorial * m.choose k := by
  rw [← Nat.descFactorial_eq_factorial_mul_choose]
  induction k with
  | zero => simp
  | succ k ih =>
    have hl : m - (k + 1) ≤ m - k := by omega
    have h := Nat.mul_le_mul hl ((Nat.pow_le_pow_left hl k).trans ih)
    simpa only [Nat.descFactorial_succ, pow_succ, Nat.mul_comm] using h

/-- An explicit natural-number version with multiplier (4W)^k k!. -/
theorem family_size_nat (k : ℕ) (hk : 2 ≤ k) (U : ℕ) (hu : firstWidth k ≤ U) :
    U ^ k ≤ ((4 * (∏ p ∈ smallPrimes k, p)) ^ k * k.factorial) * (family k U).card := by
  let W := ∏ p ∈ smallPrimes k, p
  let m := U / W
  have hw : 0 < W := Finset.prod_pos fun _ h => (Finset.mem_filter.mp h).2.pos
  have hdiv (p : ℕ) (hp : p ∈ smallPrimes k) : p ∣ W :=
    Finset.dvd_prod_of_mem (fun j : ℕ => j) hp
  have hmk : 2 * k ≤ m := (Nat.le_div_iff_mul_le hw).mpr hu
  have hm : m + 1 ≤ 4 * (m - k) := by omega
  have hU : U ≤ 4 * W * (m - k) := by
    calc
      _ ≤ (m + 1) * W := ((Nat.div_lt_iff_lt_mul hw).mp (Nat.lt_succ_self m)).le
      _ ≤ 4 * (m - k) * W := Nat.mul_le_mul_right W hm
      _ = _ := by ring
  have hb : (m - k) ^ k ≤ k.factorial * (family k U).card :=
    (choose_lower m k).trans (Nat.mul_le_mul_left _ (residue_pool k U W hw hdiv))
  calc
    _ ≤ (4 * W * (m - k)) ^ k := Nat.pow_le_pow_left hU k
    _ = (4 * W) ^ k * (m - k) ^ k := mul_pow _ _ _
    _ ≤ (4 * W) ^ k * (k.factorial * (family k U).card) := Nat.mul_le_mul_left _ hb
    _ = _ := (Nat.mul_assoc _ _ _).symm

theorem family_size (k : ℕ) (hk : 2 ≤ k) :
    ∃ K : ℝ, 0 < K ∧ ∀ U : ℕ, firstWidth k ≤ U →
      (U : ℝ) ^ k ≤ K * ((family k U).card : ℝ) := by
  let W := ∏ p ∈ smallPrimes k, p
  have hw : 0 < W := Finset.prod_pos fun _ h => (Finset.mem_filter.mp h).2.pos
  have hf := Nat.factorial_pos k
  refine ⟨(((4 * W) ^ k * k.factorial : ℕ) : ℝ), by positivity, ?_⟩
  intro U hu
  unfold W
  exact_mod_cast family_size_nat k hk U hu

end MasterPackage.HardyLittlewood.PrimeRoot
