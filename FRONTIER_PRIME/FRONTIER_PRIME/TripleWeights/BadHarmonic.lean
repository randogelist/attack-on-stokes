import FRONTIER_PRIME.Spine.ThreeForms

/-!
# A harmonic lower bound after avoiding the bad primes

Removing multiples of a prime p loses at most 1/p of the harmonic sum
that survived the earlier deletions. The estimate holds at every cutoff.
-/

set_option autoImplicit false

noncomputable section
namespace FrontierPrime.TW

private def harmonicMass (s : Finset ℕ) : ℝ := ∑ n ∈ s, 1 / (n : ℝ)

private def avoidPrimes (K : ℕ) (s : Finset ℕ) : Finset ℕ :=
  (Finset.Icc 1 K).filter (fun n => ∀ p ∈ s, ¬ p ∣ n)

private theorem harmonicMass_lower (K : ℕ) :
    Real.log ((K : ℝ) + 1) ≤ harmonicMass (Finset.Icc 1 K) := by
  have hstep (x : ℝ) (hx : 0 < x) :
      Real.log (x + 1) - Real.log x ≤ 1 / x := by
    have hx' : 0 < x + 1 := by positivity
    have h := Real.log_le_sub_one_of_pos (div_pos hx' hx)
    have he : (x + 1) / x - 1 = 1 / x := by field_simp <;> ring
    rw [Real.log_div hx'.ne' hx.ne', he] at h
    exact h
  induction K with
  | zero =>
      rw [Finset.Icc_eq_empty_of_lt (by decide : (0 : ℕ) < 1)]
      simp [harmonicMass]
  | succ k ih =>
      have he : Finset.Icc 1 k.succ = insert k.succ (Finset.Icc 1 k) := by
        ext i
        simp only [Finset.mem_insert, Finset.mem_Icc]
        omega
      have hn : k.succ ∉ Finset.Icc 1 k := by simp
      unfold harmonicMass at ih ⊢
      rw [he, Finset.sum_insert hn, Nat.cast_succ]
      linarith only [ih, hstep ((k : ℝ) + 1) (by positivity)]

/-- Every excluded number is a multiple of an earlier survivor. -/
private theorem multiples_mass (K : ℕ) (s : Finset ℕ) (p : ℕ) (hp : 0 < p) :
    (p : ℝ) * harmonicMass ((avoidPrimes K s).filter (fun n => p ∣ n)) ≤
      harmonicMass (avoidPrimes K s) := by
  have hp' : 0 < (p : ℝ) := by exact_mod_cast hp
  have hinj : Set.InjOn (fun i : ℕ => p * i) (avoidPrimes K s) := by
    intro i _ j _ hij
    exact mul_left_cancel₀ hp.ne' hij
  have hsub : (avoidPrimes K s).filter (fun n => p ∣ n) ⊆
      (avoidPrimes K s).image (fun i => p * i) := by
    intro n hn
    obtain ⟨hn', hdiv⟩ := Finset.mem_filter.mp hn
    obtain ⟨i, rfl⟩ := hdiv
    unfold avoidPrimes at hn'
    obtain ⟨hr, hsafe⟩ := Finset.mem_filter.mp hn'
    obtain ⟨hpos, hle⟩ := Finset.mem_Icc.mp hr
    have hd : i ∣ p * i := ⟨p, Nat.mul_comm p i⟩
    have hi : i ∈ Finset.Icc 1 K :=
      Finset.mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos hd hpos, (Nat.le_of_dvd hpos hd).trans hle⟩
    refine Finset.mem_image.mpr ⟨i, ?_, rfl⟩
    unfold avoidPrimes
    exact Finset.mem_filter.mpr ⟨hi, fun r hr' hri => hsafe r hr' (dvd_trans hri hd)⟩
  unfold harmonicMass
  calc
    _ ≤ (p : ℝ) * ∑ n ∈ (avoidPrimes K s).image (fun i => p * i), 1 / (n : ℝ) :=
      mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum_of_subset_of_nonneg hsub (by intros; positivity)) hp'.le
    _ = _ := by
      rw [Finset.sum_image hinj, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      unfold avoidPrimes at hi
      have hi' : 0 < i := (Finset.mem_Icc.mp (Finset.mem_filter.mp hi).1).1
      have hi0 : 0 < (i : ℝ) := by exact_mod_cast hi'
      rw [Nat.cast_mul]
      field_simp <;> ring

private theorem delete_prime (K : ℕ) (s : Finset ℕ) (p : ℕ) (hp : 0 < p) :
    ((p - 1 : ℕ) : ℝ) * harmonicMass (avoidPrimes K s) ≤
      (p : ℝ) * harmonicMass (avoidPrimes K (insert p s)) := by
  have he : (avoidPrimes K s).filter (fun n => ¬ p ∣ n) =
      avoidPrimes K (insert p s) := by
    ext n
    simp only [avoidPrimes, Finset.mem_filter, Finset.forall_mem_insert]
    tauto
  have hsplit : harmonicMass ((avoidPrimes K s).filter (fun n => p ∣ n)) +
      harmonicMass (avoidPrimes K (insert p s)) = harmonicMass (avoidPrimes K s) := by
    rw [← he]
    exact Finset.sum_filter_add_sum_filter_not (avoidPrimes K s)
      (fun n => p ∣ n) (fun n => 1 / (n : ℝ))
  have hmul := congrArg (fun x : ℝ => (p : ℝ) * x) hsplit
  rw [Nat.cast_sub (show 1 ≤ p from hp), Nat.cast_one]
  linarith only [hmul, multiples_mass K s p hp]

private theorem avoid_product (K : ℕ) (s : Finset ℕ) (hs : ∀ p ∈ s, 0 < p) :
    (∏ p ∈ s, ((p - 1 : ℕ) : ℝ)) * harmonicMass (Finset.Icc 1 K) ≤
      (∏ p ∈ s, (p : ℝ)) * harmonicMass (avoidPrimes K s) := by
  induction s using Finset.induction_on with
  | empty => simp [avoidPrimes]
  | @insert p s hp ih =>
      have hp0 := hs p (Finset.mem_insert_self _ _)
      have hs' : ∀ r ∈ s, 0 < r := fun r hr => hs r (Finset.mem_insert_of_mem hr)
      rw [Finset.prod_insert hp, Finset.prod_insert hp]
      calc
        _ = ((p - 1 : ℕ) : ℝ) *
            ((∏ r ∈ s, ((r - 1 : ℕ) : ℝ)) * harmonicMass (Finset.Icc 1 K)) := by ring
        _ ≤ ((p - 1 : ℕ) : ℝ) *
            ((∏ r ∈ s, (r : ℝ)) * harmonicMass (avoidPrimes K s)) :=
          mul_le_mul_of_nonneg_left (ih hs') (by positivity)
        _ = (∏ r ∈ s, (r : ℝ)) *
            (((p - 1 : ℕ) : ℝ) * harmonicMass (avoidPrimes K s)) := by ring
        _ ≤ (∏ r ∈ s, (r : ℝ)) *
            ((p : ℝ) * harmonicMass (avoidPrimes K (insert p s))) :=
          mul_le_mul_of_nonneg_left (delete_prime K s p hp0)
            (Finset.prod_nonneg (by intros; positivity))
        _ = _ := by ring

private theorem coprime_mass (K m : ℕ) (hm : 0 < m) :
    harmonicMass (avoidPrimes K m.primeFactors) ≤
      harmonicMass ((Finset.Icc 1 K).filter (fun n => Nat.Coprime n m)) := by
  unfold harmonicMass
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (by intros; positivity)
  intro n hn
  unfold avoidPrimes at hn
  obtain ⟨hI, ha⟩ := Finset.mem_filter.mp hn
  have hn0 : 0 < n := (Finset.mem_Icc.mp hI).1
  refine Finset.mem_filter.mpr ⟨hI, (Nat.disjoint_primeFactors hn0.ne' hm.ne').mp ?_⟩
  exact Finset.disjoint_left.mpr fun p hp hp' => ha p hp' (Nat.dvd_of_mem_primeFactors hp)

/-- Avoiding every prime divisor of m costs at most m / φ(m). -/
theorem bad_harmonic (K m : ℕ) (hm : 0 < m) :
    Real.log ((K : ℝ) + 1) ≤ ((m : ℝ) / (m.totient : ℝ)) *
      ∑ n ∈ (Finset.Icc 1 K).filter (fun n => Nat.Coprime n m), 1 / (n : ℝ) := by
  have ht : 0 < (m.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hm
  have hb : 0 < ∏ p ∈ m.primeFactors, ((p - 1 : ℕ) : ℝ) := by
    refine Finset.prod_pos fun p hp => ?_
    exact_mod_cast Nat.sub_pos_of_lt (Nat.prime_of_mem_primeFactors hp).one_lt
  have he := congrArg (fun n : ℕ => (n : ℝ)) (Nat.totient_mul_prod_primeFactors m)
  simp only [Nat.cast_mul, Nat.cast_prod] at he
  have hs := avoid_product K m.primeFactors (fun _ hp => Nat.pos_of_mem_primeFactors hp)
  refine (harmonicMass_lower K).trans ?_
  rw [div_mul_eq_mul_div, le_div_iff₀ ht]
  refine le_of_mul_le_mul_left ?_ hb
  calc
    _ = (m.totient : ℝ) * ((∏ p ∈ m.primeFactors, ((p - 1 : ℕ) : ℝ)) *
          harmonicMass (Finset.Icc 1 K)) := by ring
    _ ≤ (m.totient : ℝ) * ((∏ p ∈ m.primeFactors, (p : ℝ)) *
          harmonicMass (avoidPrimes K m.primeFactors)) :=
      mul_le_mul_of_nonneg_left hs ht.le
    _ = (∏ p ∈ m.primeFactors, ((p - 1 : ℕ) : ℝ)) *
          ((m : ℝ) * harmonicMass (avoidPrimes K m.primeFactors)) := by
      rw [← mul_assoc, he]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (coprime_mass K m hm) (by positivity)) hb.le

end FrontierPrime.TW
end
