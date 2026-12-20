import FRONTIER_PRIME.SplitWeights.Basis
import FRONTIER_PRIME.SplitWeights.Fiber
import FRONTIER_PRIME.TripleWeights.BadHarmonic

/-! A logarithmic lower bound from ordinary harmonic sums. Every integer
coprime to m contributes to exactly one allowed prime support. -/

noncomputable section
namespace FrontierPrime.SW
open FrontierPrime.TW
set_option autoImplicit false

private theorem support_of_coprime {J m n : ℕ} (hm : 0 < m)
    (hn : n ∈ (Finset.Icc 1 J).filter (fun k => Nat.Coprime k m)) :
    n.primeFactors ∈ family m J := by
  obtain ⟨hi,hc⟩ := Finset.mem_filter.mp hn
  obtain ⟨hn1,hnJ⟩ := Finset.mem_Icc.mp hi
  have hn0 : 0 < n := hn1
  have hdis := (Nat.disjoint_primeFactors hn0.ne' hm.ne').mpr hc
  refine mem_family.mpr ⟨?_, (Nat.le_of_dvd hn0 (Nat.prod_primeFactors_dvd n)).trans hnJ⟩
  intro p hp
  have hpr := Nat.prime_of_mem_primeFactors hp
  exact ⟨hpr, fun hdiv => Finset.disjoint_left.mp hdis hp
    (Nat.mem_primeFactors.mpr ⟨hpr, hdiv, hm.ne'⟩)⟩

theorem harmonic_le_splitMass (J m : ℕ) (hm : 0 < m) (he : 2 ∣ m) :
    (∑ n ∈ (Finset.Icc 1 J).filter (fun k => Nat.Coprime k m), 1 / (n : ℝ))
      ≤ splitMass m J := by
  let I := (Finset.Icc 1 J).filter (fun k => Nat.Coprime k m)
  have hmap : ∀ n ∈ I, n.primeFactors ∈ family m J :=
    fun _ hn => support_of_coprime hm hn
  calc
    _ = ∑ s ∈ family m J, ∑ n ∈ I.filter (fun k => k.primeFactors = s), 1 / (n : ℝ) :=
      (Finset.sum_fiberwise_of_maps_to hmap
        (fun n => 1 / (n : ℝ))).symm
    _ ≤ splitMass m J := by
      unfold splitMass
      refine Finset.sum_le_sum fun s hs => ?_
      have hg := (mem_family.mp hs).1
      refine le_trans ?_ (single_fiber_le J s fun p hp =>
        ⟨(hg p hp).1, good_gt_two hg he p hp⟩)
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (by intros; positivity)
      intro n hn
      obtain ⟨hi,hns⟩ := Finset.mem_filter.mp hn
      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hi).1,hns⟩

/-- Uniform in every even positive multiplier, with no bound on its size. -/
theorem split_mass_bound (J m : ℕ) (hm : 0 < m) (he : 2 ∣ m) :
    Real.log ((J : ℝ)+1) ≤ ((m : ℝ) / (m.totient : ℝ)) * splitMass m J :=
  (bad_harmonic J m hm).trans
    (mul_le_mul_of_nonneg_left (harmonic_le_splitMass J m hm he) (by positivity))

end FrontierPrime.SW
end
