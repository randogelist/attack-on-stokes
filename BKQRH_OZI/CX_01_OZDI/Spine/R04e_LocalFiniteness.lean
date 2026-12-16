import CX_01_OZDI.Spine.R04d_BundledCoordinate

noncomputable section
namespace CX01OZDI

-- Candidate proofs; no elaboration performed.
theorem coordinate_zero_outside_rep (h : OZDI.Statement) (i : Index)
    (a : Kodd) (p q : Poly) (hq : evalP q ≠ 0)
    (he : fractionValue p q = (a : ℂ))
    (hp : i ∉ p.vars) (hqv : i ∉ q.vars) :
    coordinateDerivation h i a = 0 := by
  apply Subtype.ext
  change (nativeCoordinate i a : ℂ) = 0
  rw [nativeCoordinate_of_rep h i a p q hq he]
  simp [fractionPartial, MvPolynomial.pderiv_eq_zero_of_not_mem_vars hp,
    MvPolynomial.pderiv_eq_zero_of_not_mem_vars hqv]

theorem coordinate_finite_support (h : OZDI.Statement) (a : Kodd) :
    (Function.support (fun i : Index => coordinateDerivation h i a)).Finite := by
  classical
  obtain ⟨p,q,hq,he⟩ := native_fraction_exists a
  apply (p.vars ∪ q.vars).finite_toSet.subset
  intro i hi
  change i ∈ p.vars ∪ q.vars
  by_contra hn
  have hp : i ∉ p.vars := fun hm => hn (Finset.mem_union.mpr (Or.inl hm))
  have hqv : i ∉ q.vars := fun hm => hn (Finset.mem_union.mpr (Or.inr hm))
  exact hi (coordinate_zero_outside_rep h i a p q hq he hp hqv)

-- Ambient weighted action; finite support makes finsum appropriate.
def weightedCoordinate (h : OZDI.Statement) (w : Index → Kodd) (a : Kodd) : Kodd :=
  ∑ᶠ i, w i * coordinateDerivation h i a

theorem weightedCoordinate_finite_support (h : OZDI.Statement)
    (w : Index → Kodd) (a : Kodd) :
    (Function.support (fun i : Index => w i * coordinateDerivation h i a)).Finite := by
  apply (coordinate_finite_support h a).subset
  intro i hi
  change coordinateDerivation h i a ≠ 0
  intro hz
  exact hi (by simp [hz])

-- Next: prove weightedCoordinate additivity, Leibniz and rational linearity
-- using finsum_eq_sum_of_support_subset over a common finite support.
-- Then bundle as Derivation and specialize to shifted nativeJet weights.
end CX01OZDI
