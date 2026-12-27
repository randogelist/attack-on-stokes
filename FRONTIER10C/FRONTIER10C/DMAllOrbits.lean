import FRONTIER10C.DifferentialMeasureField

/-!
The constants of the rational jet field are exactly the rationals.
For each fixed algebraic input, this identifies the entire exceptional
set for independence over the real algebraic numbers.
-/

namespace FRONTIER10C.DTA
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 160000
open scoped Classical

/-- An algebraic element of the rational function field, if nonzero,
and its inverse are integral over the polynomial ring. Hence the element
is a polynomial unit and must come from the coefficient field. -/
theorem jet_algebraic_iff_rat (x : K) :
    IsAlgebraic ℚ x ↔ ∃ q : ℚ, x = (q : K) := by
  constructor
  · intro hx
    by_cases hz : x = 0
    · exact ⟨0, by simp [hz]⟩
    have hp : IsIntegral RingPoly x := hx.isIntegral.tower_top
    have hq : IsIntegral RingPoly x⁻¹ := hx.inv.isIntegral.tower_top
    obtain ⟨p, hp'⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral hp
    obtain ⟨q, hq'⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral hq
    have hpq : p * q = 1 := by
      apply IsFractionRing.injective RingPoly K
      rw [map_mul, hp', hq', mul_inv_cancel₀ hz, map_one]
    have hu : IsUnit p := isUnit_iff_dvd_one.mpr ⟨q, hpq.symm⟩
    obtain ⟨r, _, hpr⟩ := MvPolynomial.isUnit_iff_eq_C_of_isReduced.mp hu
    rw [hpr] at hp'
    exact ⟨r, hp'.symm.trans (eq_ratCast
      ((algebraMap RingPoly K).comp (MvPolynomial.C : ℚ →+* RingPoly)) r)⟩
  · rintro ⟨q, rfl⟩
    exact isAlgebraic_ratCast ℚ q

/-- Vanishing of every coordinate derivative characterizes the constants. -/
theorem empty_pathField_iff_rat (x : K) :
    x ∈ pathField ∅ ↔ ∃ q : ℚ, x = (q : K) := by
  rw [mem_pathField]
  constructor
  · intro hx
    apply (jet_algebraic_iff_rat x).mp
    by_contra ht
    obtain ⟨d,hd⟩ := exists_derivation_of_transcendental (show Transcendental ℚ x from ht)
    obtain ⟨S,hS⟩ := finite_chain x
    have hz : d x = 0 := by
      rw [hS d]
      apply Finset.sum_eq_zero
      intro i _
      rw [hx i (Set.notMem_empty _), mul_zero]
    exact one_ne_zero (hd.symm.trans hz)
  · rintro ⟨q, rfl⟩ i _
    exact deriv_rat_zero (jetPartial i) q

/-- Joint independence of the full Euler and integer-dilation array,
before specializing to a real input. -/
theorem independent_tests_of_nonrat (x : K) (hx : ∀ q : ℚ, x ≠ (q : K)) :
    AlgebraicIndependent ℚ (tests x) := by
  have hn : x ∉ pathField ∅ := by
    intro h
    obtain ⟨q,hq⟩ := (empty_pathField_iff_rat x).mp h
    exact hx q hq
  exact (independent_off_pathField hn).restrictScalars
    (algebraMap ℚ (↥(pathField (∅ : Set Branch)))).injective

/-- Discharge the original proposition, with no exceptional nonrational element. -/
theorem all_orbits : AllOrbits := by
  intro t x hx
  let f : K →ₐ[ℚ] ℝ := { toRingHom := ev t, commutes' := (ev t).map_rat_algebraMap }
  exact (independent_tests_of_nonrat x hx).map' (f := f) (ev_injective t)

/-- Every individual member of the array is transcendental. -/
theorem nonrat_orbit_transcendental (t : Input) (x : K)
    (hx : ∀ q : ℚ, x ≠ (q : K)) (r : Factor) (j : ℕ) :
    Transcendental ℚ (ev t (orbit x r j)) :=
  orbit_transcendental all_orbits t x hx r j

/-- The order-zero coordinate of a rational element is rational. -/
theorem evaluated_orbit_iff (t : Input) (x : K) :
    AlgebraicIndependent ℚ (fun u : TestIndex => ev t (tests x u)) ↔
      Irrational (ev t x) := by
  constructor
  · intro hi
    apply ev_irrational t x
    intro q he
    subst x
    have h := hi.transcendental ((⟨1, le_rfl⟩ : Factor), 0)
    change Transcendental ℚ (ev t (shift (⟨1, le_rfl⟩ : Factor) (q : K))) at h
    rw [map_ratCast, map_ratCast] at h
    exact h (isAlgebraic_ratCast ℚ q)
  · intro hi
    apply all_orbits t x
    intro q he
    exact hi.ne_rat q (by rw [he, map_ratCast])

/-- The carrier condition is essential because orbitAt uses an inverse
evaluation map defined by choice outside the image. -/
theorem orbitAt_iff_irrational (t : Input) {z : ℝ} (hz : z ∈ Set.range (ev t)) :
    AlgebraicIndependent ℚ (orbitAt t z) ↔ Irrational z := by
  obtain ⟨x,rfl⟩ := hz
  rw [orbitAt_ev]
  exact evaluated_orbit_iff t x

/-- Independence persists over all real algebraic coefficients at once. -/
theorem orbitAt_over_real_algebraics_iff (t : Input) {z : ℝ}
    (hz : z ∈ Set.range (ev t)) :
    AlgebraicIndependent (↥(algebraicClosure ℚ ℝ)) (orbitAt t z) ↔ Irrational z := by
  rw [← orbitAt_iff_irrational t hz]
  exact ⟨fun h => h.restrictScalars (algebraMap ℚ (↥(algebraicClosure ℚ ℝ))).injective,
    fun h => h.algebraicClosure⟩

/-- Every input has the very same exceptional set. -/
theorem orbit_exceptional_eq_rationals (t : Input) :
    {z : ℝ | z ∈ Set.range (ev t) ∧
      ¬ AlgebraicIndependent (↥(algebraicClosure ℚ ℝ)) (orbitAt t z)} =
      Set.range (fun q : ℚ => (q : ℝ)) := by
  ext z
  constructor
  · rintro ⟨hz,hbad⟩
    by_contra h
    exact hbad ((orbitAt_over_real_algebraics_iff t hz).mpr h)
  · rintro ⟨q,rfl⟩
    have hz : (q : ℝ) ∈ Set.range (ev t) := ⟨(q : K), map_ratCast (ev t) q⟩
    exact ⟨hz, fun hi => ((orbitAt_over_real_algebraics_iff t hz).mp hi).ne_rat q rfl⟩

end
end FRONTIER10C.DTA
