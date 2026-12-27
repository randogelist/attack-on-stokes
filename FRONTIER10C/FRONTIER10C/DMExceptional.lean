import FRONTIER10C.DMOrbitField
import FRONTIER10C.DifferentialMeasure

/-!
Project any individual polynomial equation over an external coefficient
field onto one equation over a countable subfield of K. The coefficients
may be arbitrary real numbers. Countability of the coefficient field
is used only when taking a union over all polynomial tests.
-/
namespace FRONTIER10C.DTA
noncomputable section
open MvPolynomial MeasureTheory
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 4800000

/-- On the carrier, evaluation has a unique inverse. The value of this
extension away from the carrier does not enter any conclusion. -/
def orbitAt (t : Input) (z : ℝ) (u : TestIndex) : ℝ :=
  ev t (tests (Function.invFun (ev t) z) u)

theorem orbitAt_ev (t : Input) (x : K) :
    orbitAt t (ev t x) = fun u => ev t (tests x u) := by
  funext u
  unfold orbitAt
  rw [Function.leftInverse_invFun (ev_injective t) x]

section Projection
variable {L : Type*} [Field L] [Algebra L ℝ]

/-- At points defined over K, applying a K-linear functional to an evaluated
monomial only changes its coefficient. -/
private theorem project_term [Algebra K ℝ] (f : Module.Dual K ℝ)
    (v : TestIndex → K) (m : TestIndex →₀ ℕ) (c : L) :
    f (aeval (fun i => algebraMap K ℝ (v i)) (monomial m c)) =
      f (algebraMap L ℝ c) * m.prod (fun i j => v i ^ j) := by
  rw [aeval_monomial]
  have hp : m.prod (fun i j => algebraMap K ℝ (v i) ^ j) =
      algebraMap K ℝ (m.prod (fun i j => v i ^ j)) := by
    simp only [Finsupp.prod, map_prod, map_pow]
  rw [hp, mul_comm, ← Algebra.smul_def, map_smul, smul_eq_mul, mul_comm]

/-- The nonzero polynomial is chosen before the element of K is supplied.
One functional separates one nonzero coefficient. -/
theorem project_polynomial (t : Input) (P : MvPolynomial TestIndex L) (hp : P ≠ 0) :
    ∃ (B : Finset Branch) (Q : MvPolynomial TestIndex (↥(pathField (↑B)))),
      Q ≠ 0 ∧ ∀ v : TestIndex → K,
        aeval (fun u => ev t (v u)) P = 0 → aeval v Q = 0 := by
  letI : Algebra K ℝ := (ev t).toAlgebra
  obtain ⟨m,hm⟩ := MvPolynomial.exists_coeff_ne_zero hp
  have hm' : algebraMap L ℝ (coeff m P) ≠ 0 :=
    fun e => hm ((algebraMap L ℝ).injective (e.trans (map_zero _).symm))
  obtain ⟨f,hf⟩ := Module.Projective.exists_dual_eq_one K hm'
  let a : (TestIndex →₀ ℕ) → K := fun d => f (algebraMap L ℝ (coeff d P))
  choose bag hbag using (fun d => finite_pathField (a d))
  let B : Finset Branch := P.support.biUnion bag
  have ha (d : TestIndex →₀ ℕ) : a d ∈ pathField (↑B) := by
    by_cases hd : d ∈ P.support
    · apply (mem_pathField _ _).mpr
      intro i hi
      apply (mem_pathField _ _).mp (hbag d) i
      exact fun he => hi (Finset.mem_biUnion.mpr ⟨d,hd,he⟩)
    · have hzero : a d = 0 := by
        unfold a
        rw [notMem_support_iff.mp hd, map_zero, map_zero]
      rw [hzero]
      exact zero_mem _
  let b : (TestIndex →₀ ℕ) → ↥(pathField (↑B)) := fun d => ⟨a d,ha d⟩
  let Q : MvPolynomial TestIndex (↥(pathField (↑B))) :=
    ∑ d ∈ P.support, monomial d (b d)
  refine ⟨B,Q,?_,?_⟩
  · have hmem : m ∈ P.support := mem_support_iff.mpr hm
    have hc : coeff m Q = b m := by
      simp only [Q, coeff_sum, coeff_monomial, Finset.sum_ite_eq', if_pos hmem]
    intro he
    rw [he, coeff_zero] at hc
    have ha0 : (0 : K) = a m := congrArg Subtype.val hc
    exact zero_ne_one (ha0.trans hf)
  · intro v hv
    have he : f (aeval (fun u => algebraMap K ℝ (v u)) P) = 0 :=
      (congrArg f hv).trans (map_zero f)
    have hsum : f (aeval (fun u => algebraMap K ℝ (v u)) P) = aeval v Q := by
      unfold Q
      conv_lhs => rw [P.as_sum]
      rw [map_sum, map_sum, map_sum]
      apply Finset.sum_congr rfl
      intro d _
      rw [project_term, aeval_monomial] <;> rfl
    exact hsum.symm.trans he

/-- The exceptional set for a single equation lies inside the image of
one path-restricted field. The finite path set may depend on the equation. -/
theorem exceptional_subset (t : Input) (P : MvPolynomial TestIndex L) (hp : P ≠ 0) :
    ∃ B : Finset Branch,
      {z : ℝ | z ∈ Set.range (ev t) ∧ aeval (orbitAt t z) P = 0} ⊆
        ev t '' (↑(pathField (↑B)) : Set K) := by
  obtain ⟨B,Q,hQ,hproj⟩ := project_polynomial t P hp
  refine ⟨B,?_⟩
  rintro _ ⟨⟨x,rfl⟩,hz⟩
  refine ⟨x,?_,rfl⟩
  change x ∈ pathField (↑B)
  by_contra hx
  rw [orbitAt_ev] at hz
  exact hQ ((independent_off_pathField hx).eq_zero_of_aeval_eq_zero Q (hproj (tests x) hz))

theorem countable_orbit_zeros (t : Input) (P : MvPolynomial TestIndex L) (hp : P ≠ 0) :
    {z : ℝ | z ∈ Set.range (ev t) ∧ aeval (orbitAt t z) P = 0}.Countable := by
  obtain ⟨B,hB⟩ := exceptional_subset t P hp
  exact ((countable_pathField (↑B) B.countable_toSet).image (ev t)).mono hB

end Projection

/-- Countability of L is required here, after the single-equation result. -/
theorem countable_field_exceptions (L : Type*) [Field L] [Algebra L ℝ] [Countable L]
    (t : Input) :
    {z : ℝ | z ∈ Set.range (ev t) ∧ ¬ AlgebraicIndependent L (orbitAt t z)}.Countable :=
  countable_bad_jets L (orbitAt t) (countable_orbit_zeros t)

theorem ae_field_orbit_independent (L : Type*) [Field L] [Algebra L ℝ] [Countable L]
    (t : Input) (μ : Measure ℝ) [NullSingletonClass μ]
    (hμ : ∀ᵐ z ∂μ, z ∈ Set.range (ev t)) :
    ∀ᵐ z ∂μ, AlgebraicIndependent L (orbitAt t z) :=
  ae_independent_jets L (orbitAt t) hμ (countable_orbit_zeros t)

end
end FRONTIER10C.DTA
