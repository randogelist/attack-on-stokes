import KTheta6N.Spine.FTail

/-!
Candidate tail-prime pairing of the actual retained poles. The paired and
singleton integrality results are already in the audited baseline. The full
sum below is uncompiled and remains subject to the user's native Lean audit.
This file does not prove the polynomial Bernoulli moment bound.
-/

namespace KTheta.Advance.Tail
open Polynomial Finset
open scoped BigOperators
noncomputable section

def momentTerm (n k a : ℕ) : ℚ[X] :=
  C (Family.residue n a * Family.node a ^ k) * Apery.poleValue a

def singles (n p : ℕ) : Finset ℕ :=
  (Family.poles n).filter (fun a => p-a ∉ Family.poles n)

def lowerPairs (n p : ℕ) : Finset ℕ :=
  (Family.poles n).filter (fun a => p-a ∈ Family.poles n ∧ a < p-a)

def upperPairs (n p : ℕ) : Finset ℕ :=
  (Family.poles n).filter (fun a => p-a ∈ Family.poles n ∧ p-a < a)

/-- A tail prime has no fixed retained pole under a ↦ p-a. -/
theorem no_fixed_pole (n p a : ℕ) [Fact p.Prime]
    (hn : 2 ≤ n) (hp : 12*n < p) (ha : a ∈ Family.poles n) :
    a ≠ p-a := by
  have ha' := Finset.mem_Icc.mp ha
  have hp2 : 2 < p := by omega
  intro he
  have hd : 2 ∣ p := ⟨a, by omega⟩
  have h := (Fact.out : p.Prime).eq_one_or_self_of_dvd 2 hd
  omega

/-- The involution sends the chosen lower representative to the upper one. -/
theorem lower_complement_mem (n p a : ℕ) (hp : 12*n < p)
    (ha : a ∈ lowerPairs n p) : p-a ∈ upperPairs n p := by
  simp only [lowerPairs, Finset.mem_filter] at ha
  have ha' := Finset.mem_Icc.mp ha.1
  have he : p-(p-a)=a := by omega
  simp only [upperPairs, Finset.mem_filter]
  refine ⟨ha.2.1, ?_, ?_⟩
  · simpa only [he] using ha.1
  · simpa only [he] using ha.2.2

/-- The same involution maps upper representatives back to lower ones. -/
theorem upper_complement_mem (n p a : ℕ) (hp : 12*n < p)
    (ha : a ∈ upperPairs n p) : p-a ∈ lowerPairs n p := by
  simp only [upperPairs, Finset.mem_filter] at ha
  have ha' := Finset.mem_Icc.mp ha.1
  have he : p-(p-a)=a := by omega
  simp only [lowerPairs, Finset.mem_filter]
  refine ⟨ha.2.1, ?_, ?_⟩
  · simpa only [he] using ha.1
  · simpa only [he] using ha.2.2

/-- Partition and reindex the actual frozen pole sum. -/
theorem split_poles (n p k : ℕ) [Fact p.Prime]
    (hn : 2 ≤ n) (hp : 12*n < p) :
    (∑ a ∈ Family.poles n, momentTerm n k a) =
      (∑ a ∈ singles n p, momentTerm n k a) +
      ∑ a ∈ lowerPairs n p, (momentTerm n k a + momentTerm n k (p-a)) := by
  classical
  have hset : Family.poles n = singles n p ∪ (lowerPairs n p ∪ upperPairs n p) := by
    ext a
    simp only [singles, lowerPairs, upperPairs, Finset.mem_union, Finset.mem_filter]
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
  have hdis1 : Disjoint (singles n p) (lowerPairs n p ∪ upperPairs n p) := by
    apply Finset.disjoint_left.mpr
    intro a ha hb
    simp only [singles, lowerPairs, upperPairs, Finset.mem_union, Finset.mem_filter] at *
    rcases hb with hb | hb <;> exact ha.2 hb.2.1
  have hdis2 : Disjoint (lowerPairs n p) (upperPairs n p) := by
    apply Finset.disjoint_left.mpr
    intro a ha hb
    simp only [lowerPairs, upperPairs, Finset.mem_filter] at *
    omega
  have hbij : (∑ a ∈ lowerPairs n p, momentTerm n k (p-a)) =
      ∑ a ∈ upperPairs n p, momentTerm n k a := by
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

/-- Every complete retained pole sum is p-integral in the whole tail,
including the collision strip 12n < p ≤ 16n. -/
theorem retained_sum_integral (n p k : ℕ) [Fact p.Prime]
    (hn : 2 ≤ n) (hp : 12*n < p) :
    Apery.GV p (∑ a ∈ Family.poles n, momentTerm n k a) 0 := by
  rw [split_poles n p k hn hp]
  apply Apery.GV.add
  · exact TailFrontier.singleton_sum_integral n p k hn hp
  · apply Apery.GV.sum
    intro a ha
    have ha' := Finset.mem_filter.mp ha
    have haI := Finset.mem_Icc.mp ha'.1
    have hbI := Finset.mem_Icc.mp ha'.2.1
    have hab : a+(p-a)=p := by omega
    have hne : a ≠ p-a := by omega
    exact Phase9Tail.complementary_moment_pair n p a (p-a) k hn hp
      (by omega) (by omega) haI.2 hbI.2 hab hne

/-- Given the explicit polynomial-part integrality, the audited determinant
and scale bridges prove the full tail coefficient input. -/
theorem tailCoefficients_of_polynomial_moments
    (hpoly : ∀ᶠ n : ℕ in Filter.atTop, ∀ p : ℕ, p.Prime → 12*n < p →
      ∀ k ≤ 12*n, Apery.VG p (Family.polyMoment (Family.quotient n k)) 0) :
    CustomChain.TailCoefficients := by
  apply P2High.tail_coefficients_of_raw
  filter_upwards [hpoly, Filter.eventually_ge_atTop (2 : ℕ)] with n hn hn2
  intro p hp htail
  letI : Fact p.Prime := ⟨hp⟩
  apply P2High.delta_integral_of_pencil n p
  intro i j
  rw [TailFrontier.pencil_split]
  apply (Apery.GV.C (hn p hp htail (i.val+j.val) (by
    have hi := i.isLt
    have hj := j.isLt
    omega))).add
  exact retained_sum_integral n p (i.val+j.val) hn2 htail

end
end KTheta.Advance.Tail
