import KTheta6N.Spine.P3High

/-!
Candidate complementary-pole harmonic congruence and cancellation.
This file has not been compiled and does not prove a coefficient bound.
-/

namespace KTheta.Phase4Harmonic

open scoped BigOperators

noncomputable section

/-- For complementary positive indices below p, the pair of reciprocal
fifth powers is p-divisible.  This is the local algebra needed when pairing
terms of a fifth harmonic sum. -/
theorem reciprocal_fifth_pair_depth (p a b : ℕ) [Fact p.Prime]
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hap : a < p) (hbp : b < p)
    (hab : a + b = p) :
    Apery.VG p (1 / (a : ℚ)^5 + 1 / (b : ℚ)^5) 1 := by
  have haQ : (a : ℚ) ≠ 0 := by exact_mod_cast (by omega : a ≠ 0)
  have hbQ : (b : ℚ) ≠ 0 := by exact_mod_cast (by omega : b ≠ 0)
  have habQ : (a : ℚ) + (b : ℚ) = (p : ℚ) := by exact_mod_cast hab
  have hp : Apery.VG p ((a : ℚ) + (b : ℚ)) 1 := by
    rw [habQ]
    simpa only [zpow_one, Int.cast_one] using Apery.VG.primePow (p := p) (1 : ℤ)
  have hi : Apery.VG p (((a : ℤ)^4 - (a : ℤ)^3*(b : ℤ) +
      (a : ℤ)^2*(b : ℤ)^2 - (a : ℤ)*(b : ℤ)^3 + (b : ℤ)^4 : ℤ) : ℚ) 0 :=
    Apery.VG.intCast _
  have hnum : Apery.VG p ((a : ℚ)^5 + (b : ℚ)^5) 1 := by
    have h := hp.mul hi
    have he : (a : ℚ)^5 + (b : ℚ)^5 =
        ((a : ℚ) + (b : ℚ)) *
          (((a : ℤ)^4 - (a : ℤ)^3*(b : ℤ) +
            (a : ℤ)^2*(b : ℤ)^2 - (a : ℤ)*(b : ℤ)^3 + (b : ℤ)^4 : ℤ) : ℚ) := by
      push_cast
      ring
    rw [he]
    simpa only [add_zero] using h
  have hia : Apery.VG p ((a : ℚ)⁻¹ ^ 5) 0 := by
    simpa using (Phase3High.inverse_below_prime p a ha hap).pow 5
  have hib : Apery.VG p ((b : ℚ)⁻¹ ^ 5) 0 := by
    simpa using (Phase3High.inverse_below_prime p b hb hbp).pow 5
  have hprod : Apery.VG p (((a : ℚ)^5 + (b : ℚ)^5) *
      ((a : ℚ)⁻¹ ^ 5) * ((b : ℚ)⁻¹ ^ 5)) 1 := by
    simpa only [add_zero] using (hnum.mul hia).mul hib
  have he : 1 / (a : ℚ)^5 + 1 / (b : ℚ)^5 =
      ((a : ℚ)^5 + (b : ℚ)^5) * ((a : ℚ)⁻¹ ^ 5) * ((b : ℚ)⁻¹ ^ 5) := by
    field_simp [haQ, hbQ] <;> ring
  rw [he]
  exact hprod

/-- If a finite sum is unchanged by an index reflection and every reflected
pair is p-divisible, then the sum is p-divisible for an odd prime. The finite
sum-reindexing equality remains an explicit hypothesis of this general lemma. -/
theorem finite_sum_of_reflected_pairs {ι : Type*} (p : ℕ) [Fact p.Prime]
    (hp2 : 2 < p) (s : Finset ι) (f : ι → ℚ) (r : ι → ι)
    (hreflect : (∑ i ∈ s, f (r i)) = ∑ i ∈ s, f i)
    (hpair : ∀ i ∈ s, Apery.VG p (f i + f (r i)) 1) :
    Apery.VG p (∑ i ∈ s, f i) 1 := by
  have hsum := Apery.VG.sum s hpair
  have he : (∑ i ∈ s, (f i + f (r i))) =
      2 * (∑ i ∈ s, f i) := by
    rw [Finset.sum_add_distrib, hreflect]
    ring
  rw [he] at hsum
  have htwo := Phase3High.inverse_below_prime p 2 (by omega) hp2
  have h := htwo.mul hsum
  have hz : ((2 : ℚ)⁻¹) * (2 * (∑ i ∈ s, f i)) = ∑ i ∈ s, f i := by ring
  simpa only [Nat.cast_ofNat, zero_add, hz] using h

/-- Reflection preserves the sum over a finite set contained in [0,p]
and closed under k ↦ p-k. -/
theorem reflected_sum (p : ℕ) (s : Finset ℕ) (f : ℕ → ℚ)
    (hbound : ∀ k ∈ s, k ≤ p) (hmem : ∀ k ∈ s, p-k ∈ s) :
    (∑ k ∈ s, f (p-k)) = ∑ k ∈ s, f k := by
  apply Finset.sum_bij (fun k _ => p-k)
  · intro k hk
    exact hmem k hk
  · intro a ha b hb hab
    have ha' := hbound a ha
    have hb' := hbound b hb
    omega
  · intro k hk
    refine ⟨p-k, hmem k hk, ?_⟩
    have hk' := hbound k hk
    omega
  · intro k hk
    rfl

/-- Any reflection-closed finite collection of nonzero residues has a
p-divisible reciprocal fifth-power sum. The construction of the reflected
range needed for the complementary harmonic difference is still separate. -/
theorem reflected_fifth_sum_depth (p : ℕ) [Fact p.Prime] (hp2 : 2 < p)
    (s : Finset ℕ)
    (hrange : ∀ k ∈ s, 1 ≤ k ∧ k < p)
    (hmem : ∀ k ∈ s, p-k ∈ s) :
    Apery.VG p (∑ k ∈ s, 1 / (k : ℚ)^5) 1 := by
  apply finite_sum_of_reflected_pairs p hp2 s (fun k => 1 / (k : ℚ)^5)
    (fun k => p-k)
  · apply reflected_sum p s (fun k : ℕ => 1 / (k : ℚ)^5)
    · intro k hk
      exact (hrange k hk).2.le
    · exact hmem
  · intro k hk
    have hk1 := (hrange k hk).1
    have hkp := (hrange k hk).2
    have hpk1 : 1 ≤ p-k := by omega
    have hpkp : p-k < p := by omega
    have hsum : k + (p-k) = p := by omega
    exact reciprocal_fifth_pair_depth p k (p-k) hk1 hpk1 hkp hpkp hsum

/-- A complementary interval has a p-divisible reciprocal fifth sum. -/
theorem symmetric_interval_fifth_depth (p L U : ℕ) [Fact p.Prime]
    (hp2 : 2 < p) (hL : 1 ≤ L) (hU : U < p) (hends : L+U=p) :
    Apery.VG p (∑ k ∈ Finset.Icc L U, 1 / (k : ℚ)^5) 1 := by
  apply reflected_fifth_sum_depth p hp2 (Finset.Icc L U)
  · intro k hk
    have hk' := Finset.mem_Icc.mp hk
    omega
  · intro k hk
    have hk' := Finset.mem_Icc.mp hk
    apply Finset.mem_Icc.mpr
    omega

/-- Complementary harmonic indices satisfy the exact p-adic congruence
required by the Phase 3 pole-value cancellation theorem. -/
theorem harmonic5_complement_depth (p a b : ℕ) [Fact p.Prime]
    (hp2 : 2 < p) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hap : a < p) (hbp : b < p) (hab : a+b=p) :
    Apery.VG p (Family.harmonic5 a - Family.harmonic5 b -
      1 / (a : ℚ)^5) 1 := by
  let f : ℕ → ℚ := fun k => 1 / (k : ℚ)^5
  have hs0 (m : ℕ) : Finset.Ioc 0 m = Finset.Icc 1 m := by
    ext k
    simp only [Finset.mem_Ioc, Finset.mem_Icc]
    omega
  have hsucc : Family.harmonic5 a = Family.harmonic5 (a-1) + f a := by
    have h := Finset.sum_Icc_succ_top (a := 1) (b := a-1) (by omega) f
    have ha' : a-1+1=a := by omega
    rw [ha'] at h
    exact h
  by_cases hab' : a ≤ b
  · have hset : Finset.Ioc (a-1) b = Finset.Icc a b := by
      ext k
      simp only [Finset.mem_Ioc, Finset.mem_Icc]
      omega
    have hsplit := Finset.sum_Ioc_consecutive f (m := 0) (n := a-1) (k := b)
      (by omega) (by omega)
    rw [hs0, hset, hs0] at hsplit
    have hmiddle := symmetric_interval_fifth_depth p a b hp2 ha hbp hab
    have he : Family.harmonic5 a - Family.harmonic5 b - 1 / (a : ℚ)^5 =
        -(∑ k ∈ Finset.Icc a b, f k) := by
      change Family.harmonic5 a - Family.harmonic5 b - f a = _
      change Family.harmonic5 (a-1) + (∑ k ∈ Finset.Icc a b, f k) =
        Family.harmonic5 b at hsplit
      linarith
    rw [he]
    exact hmiddle.neg
  · have hset : Finset.Ioc b (a-1) = Finset.Icc (b+1) (a-1) := by
      ext k
      simp only [Finset.mem_Ioc, Finset.mem_Icc]
      omega
    have hsplit := Finset.sum_Ioc_consecutive f (m := 0) (n := b) (k := a-1)
      (by omega) (by omega)
    rw [hs0, hset, hs0] at hsplit
    have hends : b+1+(a-1)=p := by omega
    have hmiddle := symmetric_interval_fifth_depth p (b+1) (a-1) hp2
      (by omega) (by omega) hends
    have he : Family.harmonic5 a - Family.harmonic5 b - 1 / (a : ℚ)^5 =
        ∑ k ∈ Finset.Icc (b+1) (a-1), f k := by
      change Family.harmonic5 a - Family.harmonic5 b - f a = _
      change Family.harmonic5 b + (∑ k ∈ Finset.Icc (b+1) (a-1), f k) =
        Family.harmonic5 (a-1) at hsplit
      linarith
    rw [he]
    exact hmiddle

/-- Complementary low pole values cancel coefficientwise modulo p without
an additional harmonic-congruence hypothesis. -/
theorem poleValue_pair_depth (n p a b : ℕ) [Fact p.Prime]
    (hn : 2 ≤ n) (hp : 3*n < p)
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hap : a < p) (hbp : b < p)
    (hab : a+b=p) :
    Apery.GV p (Apery.poleValue a - Apery.poleValue b) 1 := by
  apply Phase3High.poleValue_pair_of_harmonic_congruence n p a b hn hp ha hb hap hbp hab
  apply harmonic5_complement_depth p a b (by omega) ha hb hap hbp hab

end
end KTheta.Phase4Harmonic
