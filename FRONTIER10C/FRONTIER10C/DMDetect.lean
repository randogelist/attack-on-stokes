import Mathlib

/-!
Derivations detect transcendence in characteristic zero.
The extension step uses base change for Kähler differentials along
a formally étale map. No finiteness hypothesis on the fields is needed.
-/

set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace FRONTIER10C.DTA

/-- An A-valued derivation extends to every formally étale A-algebra. -/
theorem extend_derivation_of_formallyEtale
    {R A : Type*} (B : Type*) [CommRing R] [CommRing A] [CommRing B]
    [Algebra R A] [Algebra A B] [Algebra R B] [IsScalarTower R A B]
    [Algebra.FormallyEtale A B] (d : Derivation R A A) :
    ∃ D : Derivation R B B, ∀ a : A, D (algebraMap A B a) = algebraMap A B (d a) := by
  let h := KaehlerDifferential.isBaseChange_of_formallyEtale R A B
  let g := (Algebra.linearMap A B).comp d.liftKaehlerDifferential
  refine ⟨(h.lift g).compDer (KaehlerDifferential.D R B), fun a => ?_⟩
  change h.lift g (KaehlerDifferential.D R B (algebraMap A B a)) = _
  rw [← KaehlerDifferential.map_D R R A B, h.lift_eq]
  change algebraMap A B (d.liftKaehlerDifferential (KaehlerDifferential.D R A a)) = _
  rw [Derivation.liftKaehlerDifferential_comp_D]

variable {E F : Type*} [Field E] [Field F] [Algebra E F] [CharZero E]

open scoped IntermediateField.algebraAdjoinAdjoin in
/-- Extend any polynomial derivation in the coordinates of a transcendence
basis to the ambient field, retaining its action on all polynomials. -/
theorem extend_basis_derivation {ι : Type*} {v : ι → F} (hv : IsTranscendenceBasis E v)
    (p : Derivation E (MvPolynomial ι E) (MvPolynomial ι E)) :
    ∃ D : Derivation E F F, ∀ P : MvPolynomial ι E,
      D (MvPolynomial.aeval v P) = MvPolynomial.aeval v (p P) := by
  let A := Algebra.adjoin E (Set.range v)
  let B := IntermediateField.adjoin E (Set.range v)
  haveI : Algebra.IsAlgebraic B F := hv.isAlgebraic_field
  haveI : Algebra.FormallyEtale A B :=
    Algebra.FormallyEtale.of_isLocalization (nonZeroDivisors A)
  haveI : Algebra.FormallyEtale B F := Algebra.FormallyEtale.of_isSeparable B F
  haveI : Algebra.FormallyEtale A F := Algebra.FormallyEtale.comp A B F
  let e : MvPolynomial ι E ≃ₐ[E] A := hv.1.aevalEquiv
  let u := e.toLinearMap.comp (p.toLinearMap.comp e.symm.toLinearMap)
  have hu (a b : A) : u (a * b) = a • u b + b • u a := by
    change e (p (e.symm (a * b))) = a * e (p (e.symm b)) + b * e (p (e.symm a))
    simp only [map_mul, Derivation.leibniz, smul_eq_mul, map_add, AlgEquiv.apply_symm_apply]
  let d : Derivation E A A := Derivation.mk' u hu
  obtain ⟨D, hD⟩ := extend_derivation_of_formallyEtale F d
  refine ⟨D, fun P => ?_⟩
  change D (algebraMap A F (e P)) = algebraMap A F (e (p P))
  rw [hD]
  change algebraMap A F (e (p (e.symm (e P)))) = _
  rw [AlgEquiv.symm_apply_apply]

/-- A partial derivative at one transcendence-basis coordinate. -/
theorem exists_basis_coordinate_derivation {ι : Type*} {v : ι → F}
    (hv : IsTranscendenceBasis E v) (i : ι) :
    ∃ d : Derivation E F F, d (v i) = 1 ∧ ∀ j, j ≠ i → d (v j) = 0 := by
  obtain ⟨d, hd⟩ := extend_basis_derivation hv (MvPolynomial.pderiv i)
  refine ⟨d, ?_, ?_⟩
  · simpa only [MvPolynomial.aeval_X, MvPolynomial.pderiv_X_self, map_one] using
      hd (MvPolynomial.X i)
  · intro j hji
    simpa only [MvPolynomial.aeval_X, MvPolynomial.pderiv_X_of_ne hji, map_zero] using
      hd (MvPolynomial.X j)

variable {x : F}

/-- Every transcendental element can serve as one differential coordinate. -/
theorem exists_derivation_of_transcendental (hx : Transcendental E x) :
    ∃ d : Derivation E F F, d x = 1 := by
  have hs : AlgebraicIndepOn E id ({x} : Set F) := by
    change AlgebraicIndependent E ((↑) : ({x} : Set F) → F)
    rw [algebraicIndependent_singleton_iff ⟨x, rfl⟩]
    exact hx
  obtain ⟨s, hxs, hs⟩ := exists_isTranscendenceBasis_superset hs
  obtain ⟨d, hd, _⟩ := exists_basis_coordinate_derivation hs ⟨x, hxs (Set.mem_singleton x)⟩
  exact ⟨d, hd⟩

/-- The derivative of the minimal polynomial does not vanish at a separable root. -/
theorem transcendental_of_derivation_ne_zero (d : Derivation E F F) (hd : d x ≠ 0) :
    Transcendental E x := by
  intro hx
  have hs := PerfectField.separable_of_irreducible (minpoly.irreducible hx.isIntegral)
  have h := d.map_aeval (minpoly E x) x
  rw [minpoly.aeval, map_zero, smul_eq_mul] at h
  exact mul_ne_zero (hs.aeval_derivative_ne_zero (minpoly.aeval E x)) hd h.symm

theorem transcendental_iff_derivation_one :
    Transcendental E x ↔ ∃ d : Derivation E F F, d x = 1 := by
  refine ⟨exists_derivation_of_transcendental, ?_⟩
  rintro ⟨d, hd⟩
  exact transcendental_of_derivation_ne_zero d (by rw [hd]; exact one_ne_zero)

end FRONTIER10C.DTA
