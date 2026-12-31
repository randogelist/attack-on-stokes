import CollatzDeltaOne.PotentialImprovement.Spine.Directed

namespace CollatzDeltaOne.PotentialImprovement

theorem adaptiveSound {ι : Type*} (S : Finset ι)
    (P : ℕ) (d b c : ι → ℕ) (D s g J : ι → ℝ)
    (I : ℝ) (hP : 0 < P)
    (hd : ∀ i ∈ S, (d i : ℝ)/P ≤ D i)
    (hb : ∀ i ∈ S, (b i : ℝ)/P ≤ s i)
    (hc : ∀ i ∈ S, (c i : ℝ)/P ≤ g i)
    (ht : ∀ i ∈ S, D i*s i+D i^2*g i/2 ≤ J i)
    (hpartition : (∑ i ∈ S, J i) ≤ I) :
    (∑ i ∈ S, (integerLower P (d i) (b i) (c i) : ℝ)/P) ≤ I := by
  apply (globalCertificate S P d b c D s g hP hd hb hc).trans
  exact (Finset.sum_le_sum ht).trans hpartition

end CollatzDeltaOne.PotentialImprovement
