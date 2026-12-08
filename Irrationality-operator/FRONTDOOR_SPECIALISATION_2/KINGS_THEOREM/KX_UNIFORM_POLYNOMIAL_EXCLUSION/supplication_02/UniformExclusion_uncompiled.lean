import FRONTDOOR_SPECIALISATION_2.KINGS_THEOREM.KX_UNIFORM_POLYNOMIAL_EXCLUSION.supplication_01.PolynomialCountability_uncompiled

/-! Prepared conditional construction; no native verification is claimed. -/
noncomputable section

namespace NumberTheory.FrontdoorSpecialisation2.Kings

open NumberTheory.FrontdoorSpecialisation2
open scoped BigOperators

/-- Countable union of complex polynomial zero fibers, mapped to real parameters.
The use of the full code family makes the exceptional set independent of σ. -/
theorem kx05_exclusion_from_fibers (K : Type*) [Field K] [Algebra K ℂ] [Countable K]
    (hAdmit : FullCodeAdmission) (hFib : KX04) : UniformAlgebraicIndependence K := by
  classical
  letI : Countable (MvPolynomial DirichletLIndex K) := kx05_polynomial_countable K
  intro b hb
  let Bad : Set (FullCode b) :=
    ⋃ p : {p : MvPolynomial DirichletLIndex K // p ≠ 0},
      zeroFiber b (MvPolynomial.map (algebraMap K ℂ) p.val)
  have hBad : Bad.Countable := by
    dsimp [Bad]
    exact Set.countable_iUnion (fun p =>
      hFib b hb _ (kx05_coefficient_map_ne_zero K p.val p.property))
  let E : Set ℝ := (fun c : FullCode b => NumberTheory.Frontdoor.value b c.val) '' Bad
  have hE : E.Countable := hBad.image _
  have hsub : E ⊆ NumberTheory.Frontdoor.H b 1 := by
    rintro x ⟨c, _, rfl⟩
    exact ⟨c.val, c.property, rfl⟩
  refine ⟨E, hE, hsub, ?_⟩
  intro σ hs ht c hc
  let d : FullCode b := ⟨c.val, hAdmit b σ hb hs ht c.val c.property⟩
  have hd : d ∉ Bad := by
    intro hd'
    exact hc ⟨d, hd', rfl⟩
  rw [algebraicIndependent_iff]
  intro P hP
  by_contra hne
  apply hd
  apply Set.mem_iUnion.mpr
  refine ⟨⟨P, hne⟩, ?_⟩
  change MvPolynomial.eval (dirichletLSeries b 1 d)
    (MvPolynomial.map (algebraMap K ℂ) P) = 0
  rw [MvPolynomial.eval_map]
  exact hP

end NumberTheory.FrontdoorSpecialisation2.Kings
