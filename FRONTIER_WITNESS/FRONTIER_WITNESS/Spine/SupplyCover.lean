import FRONTIER_WITNESS.Spine.SupplySetup

/-! Transform failures of the two conditions defining a screened root
into a union of explicit prime-pair sets and a finite image. -/

noncomputable section
open Filter Finset PrimeSeedAdmissibility
open scoped BigOperators Classical

namespace FrontierWitness.Cell

def slow (S : Finset ℕ) (X : ℝ) : Finset ℕ :=
  (Icc 1 (forwardLimit X)).biUnion (nextPair S)

def viaLarge (S : Finset ℕ) (X : ℝ) (q : ℕ) (N : ℝ) : Finset ℕ :=
  (Icc 1 (backwardLimit X q N)).biUnion (prevPair S q)

def viaSmall (N : ℝ) : Finset ℕ :=
  (Icc 1 ⌊N⌋₊).image primeStep

theorem small_charge {N : ℝ} (hn : 0 ≤ N) : ((viaSmall N).card : ℝ) ≤ N := by
  have hc : (viaSmall N).card ≤ ⌊N⌋₊ := by
    unfold viaSmall
    exact Finset.card_image_le.trans (by simp [Nat.card_Icc])
  exact (Nat.cast_le.mpr hc).trans (Nat.floor_le hn)

theorem slow_charge {S : Finset ℕ} {X N : ℝ} {q : ℕ}
    (hn : 0 < N) (hp : PairBounds S X q N) :
    ((slow S X).card : ℝ) ≤ N := by
  let G := forwardLimit X
  have hcard : (slow S X).card ≤ ∑ a ∈ Icc 1 G, (nextPair S a).card :=
    Finset.card_biUnion_le
  calc
    _ ≤ ∑ a ∈ Icc 1 G, ((nextPair S a).card : ℝ) := by exact_mod_cast hcard
    _ ≤ ∑ _a ∈ Icc 1 G, N / ((G : ℝ) + 1) := Finset.sum_le_sum hp.1
    _ = (G : ℝ) * (N / ((G : ℝ) + 1)) := by
      simp [Finset.sum_const, nsmul_eq_mul, Nat.card_Icc]
    _ ≤ N := by
      rw [← mul_div_assoc, div_le_iff₀ (by positivity), mul_add, mul_one, mul_comm (G : ℝ) N]
      exact le_add_of_nonneg_right hn.le

theorem large_charge {S : Finset ℕ} {X N : ℝ} {q : ℕ}
    (hn : 0 < N) (hp : PairBounds S X q N) :
    ((viaLarge S X q N).card : ℝ) ≤ N := by
  let K := backwardLimit X q N
  let W := N / (1 + Real.log (K : ℝ))
  have hd : 0 < 1 + Real.log (K : ℝ) := by linarith [Real.log_natCast_nonneg K]
  have hw : 0 < W := div_pos hn hd
  have hh : (∑ m ∈ Icc 1 K, (m : ℝ)⁻¹) ≤ 1 + Real.log (K : ℝ) := by
    simpa only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
      using harmonic_le_one_add_log K
  have hcard : (viaLarge S X q N).card ≤ ∑ m ∈ Icc 1 K, (prevPair S q m).card :=
    Finset.card_biUnion_le
  calc
    _ ≤ ∑ m ∈ Icc 1 K, ((prevPair S q m).card : ℝ) := by exact_mod_cast hcard
    _ ≤ ∑ m ∈ Icc 1 K, W * (m : ℝ)⁻¹ := Finset.sum_le_sum hp.2
    _ = W * ∑ m ∈ Icc 1 K, (m : ℝ)⁻¹ := (Finset.mul_sum _ _ _).symm
    _ ≤ W * (1 + Real.log (K : ℝ)) := mul_le_mul_of_nonneg_left hh hw.le
    _ = N := div_mul_cancel₀ _ hd.ne'

theorem slow_cover {r : ℕ} {S : Finset ℕ} {X : ℝ}
    (hr : r ∈ S) (hp : r.Prime) (h3 : 3 ≤ r) (hu : (r : ℝ) ≤ 2 * X)
    (hbad : (primeStep r : ℝ) ≤ (r : ℝ) * Real.sqrt (Real.log r)) :
    r ∈ slow S X := by
  obtain ⟨k, hk, hstep⟩ := primeStep_eq_two_mul_add_one hp h3
  have hr0 : (0 : ℝ) < r := by exact_mod_cast hp.pos
  have hc : ((2 * k : ℕ) : ℝ) ≤ Real.sqrt (Real.log (2 * X)) := by
    apply le_of_mul_le_mul_right _ hr0
    calc
      _ = ((2 * k * r : ℕ) : ℝ) := (Nat.cast_mul _ _).symm
      _ ≤ (primeStep r : ℝ) := by exact_mod_cast (show 2 * k * r ≤ primeStep r by omega)
      _ ≤ _ := hbad.trans (by
        rw [mul_comm (Real.sqrt _)]
        exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (Real.log_le_log hr0 hu)) hr0.le)
  have hnext : Nat.Prime (2 * k * r + 1) := by
    rw [← hstep]
    exact primeStep_prime hp
  exact Finset.mem_biUnion.mpr
    ⟨2 * k, Finset.mem_Icc.mpr ⟨by omega, (Nat.le_floor_iff (Real.sqrt_nonneg _)).mpr hc⟩,
      Finset.mem_filter.mpr ⟨hr, hnext⟩⟩

/-- Only the finitely many prime divisors of M could fail the coprimality
test, regardless of k. Bounding all successors up to M avoids factorization. -/
def oldBound (M : ℕ) : ℝ := (((Icc 1 M).sum primeStep : ℕ) : ℝ)

theorem prev_cover {r s M k : ℕ} {S : Finset ℕ} {X N : ℝ}
    (hM : 0 < M) (ho : oldBound M ≤ X) (hn : 0 < N)
    (hr : r ∈ S) (h3 : 3 ≤ r) (hl : X < (r : ℝ)) (hu : (r : ℝ) ≤ 2 * X)
    (hm : r ≡ 1 [MOD M^k]) (hs : s.Prime) (hs3 : 3 ≤ s) (hstep : primeStep s = r) :
    r ∈ viaSmall N ∪ viaLarge S X (M^k) N := by
  apply Finset.mem_union.mpr
  by_cases hsmall : s ≤ ⌊N⌋₊
  · exact Or.inl (Finset.mem_image.mpr
      ⟨s, mem_Icc.mpr ⟨by omega, hsmall⟩, hstep⟩)
  right
  have hlarge : N < (s : ℝ) := Nat.lt_of_floor_lt (lt_of_not_ge hsmall)
  have hc : ¬s ∣ M^k := by
    intro hd
    have hsM := Nat.le_of_dvd hM (hs.dvd_of_dvd_pow hd)
    have hmem : s ∈ Icc 1 M := mem_Icc.mpr ⟨by omega, hsM⟩
    have hsum : primeStep s ≤ (Icc 1 M).sum primeStep :=
      Finset.single_le_sum (f := primeStep) (fun _ _ => Nat.zero_le _) hmem
    rw [hstep] at hsum
    have hrbound : (r : ℝ) ≤ oldBound M := Nat.cast_le.mpr hsum
    exact (not_le_of_gt hl) (hrbound.trans ho)
  have hpred : s ∣ r - 1 := by
    rw [← hstep]
    exact (prime_factor_order_and_pred_dvd hs (primeStep_prime hs) (primeStep_dvd s)).2
  have hprod : s * M^k ∣ r - 1 :=
    (hs.coprime_iff_not_dvd.mpr hc).mul_dvd_of_dvd_of_dvd hpred hm.symm.dvd'
  obtain ⟨m, hmfac⟩ := hprod
  have heq : M^k * m * s + 1 = r := by
    calc
      _ = s * M^k * m + 1 := by ring
      _ = _ := by rw [← hmfac]; omega
  have hmpos : 1 ≤ m := by
    by_contra hb
    have : m = 0 := by omega
    rw [this, mul_zero, zero_mul] at heq
    omega
  have hmle : m ≤ backwardLimit X (M^k) N := by
    have hq : (0 : ℝ) < (M^k : ℕ) := by exact_mod_cast pow_pos hM k
    have hrpos : (0 : ℝ) ≤ r := Nat.cast_nonneg r
    have hx : 0 ≤ X := by linarith only [hrpos, hu]
    unfold backwardLimit
    apply (Nat.le_floor_iff (by positivity)).mpr
    apply (le_div_iff₀ (mul_pos hq hn)).mpr
    calc
      (m : ℝ) * (((M^k : ℕ) : ℝ) * N)
          = ((M^k : ℕ) : ℝ) * m * N := by ring
      _ ≤ ((M^k : ℕ) : ℝ) * m * s := mul_le_mul_of_nonneg_left hlarge.le (by positivity)
      _ ≤ (r : ℝ) := by exact_mod_cast (show M^k * m * s ≤ r by omega)
      _ ≤ _ := hu
  exact Finset.mem_biUnion.mpr ⟨m, Finset.mem_Icc.mpr ⟨hmpos, hmle⟩,
    Finset.mem_filter.mpr ⟨hr, s, hs, heq⟩⟩

/-- A finite sufficient condition, independent of the analytic inputs. -/
theorem exists_good {M k : ℕ} {X N y z : ℝ}
    (hM : 0 < M) (ho : oldBound M ≤ X) (hn : 0 < N)
    (hy : 0 ≤ y) (hxy : X ≤ y) (hyz : y ≤ z) (hz : z ≤ 2 * X)
    (hc : 3 * N < ((band (M^k) y z).card : ℝ))
    (hp : PairBounds (band (M^k) y z) X (M^k) N) :
    ∃ r : ℕ, good (M^k) r ∧ y < (r : ℝ) ∧ (r : ℝ) ≤ z := by
  let S := band (M^k) y z
  let A := viaSmall N
  let B := viaLarge S X (M^k) N
  let C := slow S X
  by_contra hnex
  have hsub : S ⊆ A ∪ B ∪ C := by
    intro r hr
    obtain ⟨h3, hyr, hrz, hpr, hm⟩ := (mem_band hy hyz).mp hr
    by_cases hroot : IsPrimeRoot r
    · apply Finset.mem_union.mpr
      right
      apply slow_cover hr hpr h3 (hrz.trans hz)
      exact le_of_not_gt (fun h => hnex ⟨r, ⟨hroot, hm, h⟩, hyr, hrz⟩)
    · apply Finset.mem_union.mpr
      left
      obtain ⟨s, hs, hs3, hsstep⟩ := (show IsPrimeNonroot r from
        (oddPrime_root_or_nonroot hpr h3).resolve_left hroot).2.2
      exact prev_cover hM ho hn hr h3 (hxy.trans_lt hyr) (hrz.trans hz) hm hs hs3 hsstep
  have hu : S.card ≤ A.card + B.card + C.card :=
    (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
      (Nat.add_le_add (Finset.card_union_le _ _) (Nat.le_refl _)))
  have hu' : (S.card : ℝ) ≤ (A.card : ℝ) + (B.card : ℝ) + (C.card : ℝ) := by exact_mod_cast hu
  have ha : (A.card : ℝ) ≤ N := small_charge hn.le
  have hb : (B.card : ℝ) ≤ N := large_charge hn hp
  have hc' : (C.card : ℝ) ≤ N := slow_charge hn hp
  change 3 * N < (S.card : ℝ) at hc
  linarith only [hc, hu', ha, hb, hc']

end FrontierWitness.Cell
end
