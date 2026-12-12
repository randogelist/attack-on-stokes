import KTheta6N.Spine.TAssemble

/-!
# Actual unpaired tail pole integrality

Candidate proof bodies for external Lean 4.33.0. No local Lean execution,
kernel audit, or unconditional tail theorem is claimed. They use the concrete
retained poles and the concrete normalized residue denominator. The global
pair/singleton partition and polynomial-moment bound are still separate.
-/

open Polynomial Finset Filter
open scoped BigOperators

namespace KTheta.Large.HighLate
noncomputable section

/-- Every factor of an unpaired retained pole denominator is a p-unit.
The condition is absence of the *actual* complementary retained pole,
not the stronger restriction p > 16n. -/
theorem inverse_residueDen_of_unpaired (n p a : ℕ) [Fact p.Prime]
    (hp : 8*n < p) (ha : a ∈ Family.poles n)
    (hnopair : p-a ∉ Family.poles n) :
    Apery.VG p (Middle.residueDen n a)⁻¹ 0 := by
  classical
  have ha' := Finset.mem_Icc.mp ha
  have ha0 : 0 < a := by omega
  have hap : a < p := by omega
  have hprod := Apery.VG.prod (p := p) ((Family.poles n).erase a)
    (f := fun b : ℕ => (Family.node a - Family.node b)⁻¹)
    (r := fun _ : ℕ => (0 : ℚ)) (by
      intro b hb
      have hb' := Finset.mem_erase.mp hb
      have hb'' := Finset.mem_Icc.mp hb'.2
      have hneq : a ≠ b := Ne.symm hb'.1
      have hnot : a+b ≠ p := by
        intro hab
        have heq : p-a=b := by omega
        apply hnopair
        rw [heq]
        exact hb'.2
      exact Phase9Tail.node_difference_unit p a b ha0 (by omega) hap
        (by omega) hneq hnot)
  simpa only [Middle.residueDen, Finset.prod_inv_distrib,
    Finset.sum_const_zero] using hprod

/-- The exact unpaired residue has nonnegative valuation. -/
theorem residue_integral_of_unpaired (n p a : ℕ) [Fact p.Prime]
    (hp : 8*n < p) (ha : a ∈ Family.poles n)
    (hnopair : p-a ∉ Family.poles n) :
    Apery.VG p (Family.residue n a) 0 := by
  have hnum : Apery.VG p ((Family.D n ^ 4).eval (Family.node a)) 0 :=
    Apery.VG.eval (Phase6Tail.numerator_gauss_integral p n)
      (by simpa using Phase5Tail.node_power_integral p a 1)
  have hden := inverse_residueDen_of_unpaired n p a hp ha hnopair
  have h := hnum.mul hden
  simpa only [Family.residue, Middle.residueDen, Polynomial.eval_pow,
    div_eq_mul_inv, zero_add] using h

/-- The full affine pole contribution of an unpaired index is integral.
This handles only unpaired indices in the extended range. The existing
Phase9Tail.complementary_moment_pair requires the stronger 12*n < p. -/
theorem moment_integral_of_unpaired (n p a k : ℕ) [Fact p.Prime]
    (hn : 2 ≤ n) (hp : 8*n < p) (ha : a ∈ Family.poles n)
    (hnopair : p-a ∉ Family.poles n) :
    Apery.GV p
      (C (Family.residue n a * Family.node a ^ k) * Apery.poleValue a) 0 := by
  have ha' := Finset.mem_Icc.mp ha
  have hr := residue_integral_of_unpaired n p a hp ha hnopair
  have hw : Apery.VG p (Family.residue n a * Family.node a ^ k) 0 := by
    simpa only [zero_add] using hr.mul (Phase5Tail.node_power_integral p a k)
  simpa only [zero_add] using
    (Apery.GV.C_mul hw
      (CustomHigh.lowPole_integral n p a hn (by omega) (by omega) (by omega)))

/-- At primes above the pole range, the only positive multiples of `p - 1`
that can occur in the quotient moment range are the first two. -/
theorem moment_even_multiple_cases (n p e : ℕ) (hn : 2 ≤ n)
    (hp : 8*n < p) (he : e ≤ 9*n)
    (hdiv : p-1 ∣ 2*(e+1)) :
    2*(e+1) = p-1 ∨ 2*(e+1) = 2*(p-1) := by
  obtain ⟨k, hk⟩ := hdiv
  have hm0 : 0 < 2*(e+1) := by omega
  have hm3 : 2*(e+1) < 3*(p-1) := by omega
  have hk0 : 0 < k := by
    by_contra h
    have hkz : k = 0 := by omega
    simp [hkz] at hk
  have hk2 : k ≤ 2 := by
    by_contra h
    have hm := Nat.mul_le_mul_left (p-1) (show 3 ≤ k by omega)
    nlinarith [hk]
  have hcases : k = 1 ∨ k = 2 := by omega
  rcases hcases with hk1 | hk2
  · left
    simpa [hk1] using hk
  · right
    simpa [hk2, Nat.mul_comm] using hk

/-- For primes above the full pole range, the Bernoulli quotient moments
are p-integral throughout the frozen quotient degree range. -/
theorem boundedMoment_above_eight (n p e : ℕ) [Fact p.Prime]
    (hn : 2 ≤ n) (hp : 8*n < p) (he : e ≤ 9*n) :
    Apery.VG p (Family.moment e) 0 := by
  have h2 : Apery.VG p ((2 : ℚ)⁻¹) 0 :=
    Phase3High.inverse_below_prime p 2 (by omega) (by omega)
  have h3 : Apery.VG p ((3 : ℚ)⁻¹) 0 :=
    Phase3High.inverse_below_prime p 3 (by omega) (by omega)
  have h24 : Apery.VG p ((24 : ℚ)⁻¹) 0 := by
    have heq24 : (24 : ℚ)⁻¹ = ((2 : ℚ)⁻¹)^3 * ((3 : ℚ)⁻¹) := by norm_num
    rw [heq24]
    simpa only [mul_zero, zero_add] using (h2.pow 3).mul h3
  have hsign : Apery.VG p ((-1 : ℚ)^e) 0 := by
    simpa using (Apery.VG.intCast (p := p) (-1)).pow e
  have hfac3 : Apery.VG p (((2*e+5 : ℕ) : ℚ)) 0 := Apery.VG.natCast _
  have heq : 2*(e+1)=2*e+2 := by omega
  by_cases hd : p-1 ∣ 2*(e+1)
  · have hm := moment_even_multiple_cases n p e hn hp he hd
    have hb := TailNext.Bernoulli.bernoulli_lower_bound p e
    rw [heq] at hb
    rcases hm with hm | hm
    · have hfac1eq : 2*e+3=p := by omega
      have hfac1 : Apery.VG p (((2*e+3 : ℕ) : ℚ)) 1 := by
        rw [hfac1eq]
        simpa only [zpow_one, Int.cast_one] using Apery.VG.primePow (p := p) (1 : ℤ)
      have hfac2 : Apery.VG p (((2*e+4 : ℕ) : ℚ)) 0 := Apery.VG.natCast _
      have h := ((((hsign.mul hb).mul hfac1).mul hfac2).mul hfac3).mul h24
      simpa only [Family.moment, div_eq_mul_inv, zero_add, add_zero,
        neg_add_cancel] using h
    · have hfac2eq : 2*e+4 = 2*p := by omega
      have hfac1 : Apery.VG p (((2*e+3 : ℕ) : ℚ)) 0 := Apery.VG.natCast _
      have hfac2 : Apery.VG p (((2*e+4 : ℕ) : ℚ)) 1 := by
        rw [hfac2eq, Nat.cast_mul]
        have h := (Apery.VG.natCast (p := p) 2).mul
          (Apery.VG.primePow (p := p) (1 : ℤ))
        simpa only [zpow_one, Int.cast_one, zero_add] using h
      have h := ((((hsign.mul hb).mul hfac1).mul hfac2).mul hfac3).mul h24
      simpa only [Family.moment, div_eq_mul_inv, zero_add, add_zero,
        neg_add_cancel] using h
  · have hb := TailNext.Bernoulli.bernoulli_integral_of_not_dvd p e hd
    rw [heq] at hb
    have hfac1 : Apery.VG p (((2*e+3 : ℕ) : ℚ)) 0 := Apery.VG.natCast _
    have hfac2 : Apery.VG p (((2*e+4 : ℕ) : ℚ)) 0 := Apery.VG.natCast _
    have h := ((((hsign.mul hb).mul hfac1).mul hfac2).mul hfac3).mul h24
    simpa only [Family.moment, div_eq_mul_inv, zero_add, add_zero] using h

/-- The strengthened moment estimate is uniform for all sufficiently large n. -/
theorem boundedMoments_above_eight :
    ∀ᶠ n : ℕ in Filter.atTop, ∀ p : ℕ, p.Prime → 8*n < p →
      ∀ e : ℕ, e ≤ 9*n → Apery.VG p (Family.moment e) 0 := by
  filter_upwards [Filter.eventually_ge_atTop (2:ℕ)] with n hn
  intro p hp htail e he
  letI : Fact p.Prime := ⟨hp⟩
  exact boundedMoment_above_eight n p e hn htail he

/-- The actual monic quotient has p-integral polynomial moment throughout
p > 8n; this does not assert integrality of the retained pole sum. -/
theorem quotientMoment_above_eight (n p k : ℕ) [Fact p.Prime]
    (hn : 2 ≤ n) (hp : 8*n < p) (hk : k ≤ 12*n) :
    Apery.VG p (Family.polyMoment (Family.quotient n k)) 0 := by
  apply TailNext.Assembly.polyMoment_integral_of_support p (Family.quotient n k)
  · exact TailNext.Quotient.quotient_gauss n k p
  · intro e he
    have hd := TailNext.Quotient.quotient_degree_le n k (by omega) hk
    have hedeg : e ≤ (Family.quotient n k).natDegree := by
      by_contra hgt
      have hz : (Family.quotient n k).coeff e = 0 :=
        Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      exact (Polynomial.mem_support_iff.mp he) hz
    exact boundedMoment_above_eight n p e hn hp (by omega)

/-- A tail prime has no fixed retained pole under a ↦ p-a. -/
theorem no_fixed_pole (n p a : ℕ) [Fact p.Prime]
    (hn : 2 ≤ n) (hp : 8*n < p) (ha : a ∈ Family.poles n) :
    a ≠ p-a := by
  have ha' := Finset.mem_Icc.mp ha
  have hp2 : 2 < p := by omega
  intro he
  have hd : 2 ∣ p := ⟨a, by omega⟩
  have h := (Fact.out : p.Prime).eq_one_or_self_of_dvd 2 hd
  omega

/-- The involution sends the chosen lower representative to the upper one. -/
theorem lower_complement_mem (n p a : ℕ) (hp : 8*n < p)
    (ha : a ∈ Advance.Tail.lowerPairs n p) : p-a ∈ Advance.Tail.upperPairs n p := by
  simp only [Advance.Tail.lowerPairs, Finset.mem_filter] at ha
  have ha' := Finset.mem_Icc.mp ha.1
  have he : p-(p-a)=a := by omega
  simp only [Advance.Tail.upperPairs, Finset.mem_filter]
  refine ⟨ha.2.1, ?_, ?_⟩
  · simpa only [he] using ha.1
  · simpa only [he] using ha.2.2

/-- The same involution maps upper representatives back to lower ones. -/
theorem upper_complement_mem (n p a : ℕ) (hp : 8*n < p)
    (ha : a ∈ Advance.Tail.upperPairs n p) : p-a ∈ Advance.Tail.lowerPairs n p := by
  simp only [Advance.Tail.upperPairs, Finset.mem_filter] at ha
  have ha' := Finset.mem_Icc.mp ha.1
  have he : p-(p-a)=a := by omega
  simp only [Advance.Tail.lowerPairs, Finset.mem_filter]
  refine ⟨ha.2.1, ?_, ?_⟩
  · simpa only [he] using ha.1
  · simpa only [he] using ha.2.2

/-- Partition and reindex the actual frozen pole sum. -/
theorem split_poles (n p k : ℕ) [Fact p.Prime]
    (hn : 2 ≤ n) (hp : 8*n < p) :
    (∑ a ∈ Family.poles n, Advance.Tail.momentTerm n k a) =
      (∑ a ∈ Advance.Tail.singles n p, Advance.Tail.momentTerm n k a) +
      ∑ a ∈ Advance.Tail.lowerPairs n p, (Advance.Tail.momentTerm n k a + Advance.Tail.momentTerm n k (p-a)) := by
  classical
  have hset : Family.poles n = Advance.Tail.singles n p ∪ (Advance.Tail.lowerPairs n p ∪ Advance.Tail.upperPairs n p) := by
    ext a
    simp only [Advance.Tail.singles, Advance.Tail.lowerPairs, Advance.Tail.upperPairs, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro ha
      by_cases hc : p-a ∈ Family.poles n
      · have hne := no_fixed_pole n p a hn hp ha
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact Or.inr (Or.inl ⟨ha, hc, hlt⟩)
        · exact Or.inr (Or.inr ⟨ha, hc, hgt⟩)
      · exact Or.inl ⟨ha, hc⟩
    · intro ha
      rcases ha with h | h | h <;> exact h.1
  have hdis1 : Disjoint (Advance.Tail.singles n p) (Advance.Tail.lowerPairs n p ∪ Advance.Tail.upperPairs n p) := by
    apply Finset.disjoint_left.mpr
    intro a ha hb
    simp only [Advance.Tail.singles, Advance.Tail.lowerPairs, Advance.Tail.upperPairs, Finset.mem_union, Finset.mem_filter] at *
    rcases hb with hb | hb <;> exact ha.2 hb.2.1
  have hdis2 : Disjoint (Advance.Tail.lowerPairs n p) (Advance.Tail.upperPairs n p) := by
    apply Finset.disjoint_left.mpr
    intro a ha hb
    simp only [Advance.Tail.lowerPairs, Advance.Tail.upperPairs, Finset.mem_filter] at *
    omega
  have hbij : (∑ a ∈ Advance.Tail.lowerPairs n p, Advance.Tail.momentTerm n k (p-a)) =
      ∑ a ∈ Advance.Tail.upperPairs n p, Advance.Tail.momentTerm n k a := by
    apply Finset.sum_bij (fun a _ => p-a)
    · intro a ha
      exact lower_complement_mem n p a hp ha
    · intro a ha b hb he
      have ha' := Finset.mem_Icc.mp (Finset.mem_filter.mp ha).1
      have hb' := Finset.mem_Icc.mp (Finset.mem_filter.mp hb).1
      omega
    · intro a ha
      refine ⟨p-a, upper_complement_mem n p a hp ha, ?_⟩
      have ha' := Finset.mem_Icc.mp (Finset.mem_filter.mp ha).1
      omega
    · intro a ha
      rfl
  rw [hset, Finset.sum_union hdis1, Finset.sum_union hdis2,
    Finset.sum_add_distrib, hbij] <;> ring


/-- Integral retained sum in the range above all poles, conditional only on
the paired pole contribution.  The existing Phase9 pair theorem is stated
only for `12*n < p`; it cannot simply be applied here. -/
theorem retained_sum_of_pairs (n p k : ℕ) [Fact p.Prime]
    (hn : 2 ≤ n) (hp : 8*n < p)
    (hpair : ∀ a ∈ Advance.Tail.lowerPairs n p,
      Apery.GV p (Advance.Tail.momentTerm n k a +
        Advance.Tail.momentTerm n k (p-a)) 0) :
    Apery.GV p (∑ a ∈ Family.poles n, Advance.Tail.momentTerm n k a) 0 := by
  rw [split_poles n p k hn hp]
  apply Apery.GV.add
  · apply Apery.GV.sum
    intro a ha
    have ha' := Finset.mem_filter.mp ha
    exact moment_integral_of_unpaired n p a k hn hp ha'.1 ha'.2
  · apply Apery.GV.sum
    intro a ha
    exact hpair a ha

/-- The actual pencil is integral in the late high band once its paired
residue terms are integral.  This is not an unconditional band theorem. -/
theorem pencil_integral_of_pairs (n p : ℕ) [Fact p.Prime]
    (hn : 2 ≤ n) (hp : 8*n < p)
    (hpair : ∀ k ≤ 12*n, ∀ a ∈ Advance.Tail.lowerPairs n p,
      Apery.GV p (Advance.Tail.momentTerm n k a +
        Advance.Tail.momentTerm n k (p-a)) 0) :
    ∀ i j : Fin (6*n), Apery.GV p (Family.pencil n i j) 0 := by
  intro i j
  rw [TailFrontier.pencil_split]
  have hk : i.val+j.val ≤ 12*n := by
    have hi := i.isLt
    have hj := j.isLt
    omega
  apply (Apery.GV.C (quotientMoment_above_eight n p (i.val+j.val) hn hp hk)).add
  exact retained_sum_of_pairs n p (i.val+j.val) hn hp (hpair _ hk)

end
end KTheta.Large.HighLate
