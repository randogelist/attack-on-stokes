import Spine.PCDPhysical.AnalyticConvergence
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Polynomial.Degree.Operations

/-! PreLean: exact integer probability polynomials and prime-level
factor rigidity. The connection to primitive minimal polynomials via
Gauss's lemma is a separate paper argument, not assumed in these lemmas. -/
namespace IsingMatching.PC31Physical
open scoped BigOperators
open Polynomial

noncomputable def probabilityPolynomial (n : ℕ) : Polynomial ℤ := by
  classical
  exact ∑ A ∈ (bondEdges (n+1)).powerset,
    if boundaryConnected (n+1) A then
      X ^ A.card * (1-X) ^ ((bondEdges (n+1)).card-A.card) else 0

theorem PC31_PROBABILITY_POLYNOMIAL_EVAL (n : ℕ) (p : ℝ) :
    (probabilityPolynomial n).eval₂ (algebraMap ℤ ℝ) p = pcdBondBoxes n p := by
  classical
  unfold probabilityPolynomial
  change _ = bondW (n+1) p
  unfold bondW
  rw [Polynomial.eval₂_finset_sum]
  apply Finset.sum_congr rfl
  intro A hA
  by_cases h : boundaryConnected (n+1) A
  · simp only [h, if_true, Polynomial.eval₂_mul, Polynomial.eval₂_pow,
      Polynomial.eval₂_X, Polynomial.eval₂_sub, Polynomial.eval₂_one]
  · simp [h]

noncomputable def probabilityLevelPolynomial (n j : ℕ) : Polynomial ℤ :=
  C ((j : ℤ)+2) * probabilityPolynomial n - 1

theorem PC31_INTEGER_POLYNOMIAL_ROOT (n j : ℕ) :
    (probabilityLevelPolynomial n j).eval₂ (algebraMap ℤ ℝ)
      (pcdBoxRoot pcdBondBoxes n j) = 0 := by
  have hw := (PCD_BOND_ALL_LEVELS n j).2.1
  unfold orderedLevel at hw
  simp only [probabilityLevelPolynomial, Polynomial.eval₂_sub,
    Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_one,
    PC31_PROBABILITY_POLYNOMIAL_EVAL, hw]
  have hc : (algebraMap ℤ ℝ) ((j : ℤ)+2) = (j : ℝ)+2 := by
    push_cast
    norm_num
  rw [hc]
  field_simp <;> ring

theorem PC31_PRIME_LEVEL_FACTOR_REDUCTION {ell : ℕ} [Fact ell.Prime]
    (n j : ℕ) (hdiv : (ell : ℤ) ∣ ((j : ℤ)+2))
    (G : Polynomial ℤ) (hG : G ∣ probabilityLevelPolynomial n j) :
    (G.map (Int.castRingHom (ZMod ell))).natDegree = 0 ∧
    G.map (Int.castRingHom (ZMod ell)) ≠ 0 := by
  let f := Int.castRingHom (ZMod ell)
  have hz : f ((j : ℤ)+2) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ ell).mpr hdiv
  have hred : (probabilityLevelPolynomial n j).map f =
      (-1 : Polynomial (ZMod ell)) := by
    rw [probabilityLevelPolynomial, Polynomial.map_sub, Polynomial.map_mul,
      Polynomial.map_C, Polynomial.map_one, hz]
    simp
  obtain ⟨H, hH⟩ := hG
  have hprod : G.map f * H.map f = -1 := by
    rw [← Polynomial.map_mul, ← hH]
    exact hred
  have hne : G.map f * H.map f ≠ 0 := by rw [hprod]; simp
  have hneG := (mul_ne_zero_iff.mp hne).1
  have hneH := (mul_ne_zero_iff.mp hne).2
  have hd := congrArg (fun P : Polynomial (ZMod ell) => P.natDegree) hprod
  rw [Polynomial.natDegree_mul hneG hneH] at hd
  have hn : (-1 : Polynomial (ZMod ell)).natDegree = 0 := by simp
  rw [hn] at hd
  refine ⟨?_, hneG⟩
  change (G.map f).natDegree = 0
  omega

theorem PC31_PRIME_LEVEL_FACTOR_COEFF {ell : ℕ} [Fact ell.Prime]
    (n j k : ℕ) (hk : 0 < k) (hdiv : (ell : ℤ) ∣ ((j : ℤ)+2))
    (G : Polynomial ℤ) (hG : G ∣ probabilityLevelPolynomial n j) :
    (ell : ℤ) ∣ G.coeff k := by
  have hdeg := (PC31_PRIME_LEVEL_FACTOR_REDUCTION n j hdiv G hG).1
  have hz : (G.map (Int.castRingHom (ZMod ell))).coeff k = 0 :=
    Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ ell).mp
  simpa only [Polynomial.coeff_map, Int.coe_castRingHom] using hz

#print axioms PC31_PROBABILITY_POLYNOMIAL_EVAL
#print axioms PC31_INTEGER_POLYNOMIAL_ROOT
#print axioms PC31_PRIME_LEVEL_FACTOR_REDUCTION
#print axioms PC31_PRIME_LEVEL_FACTOR_COEFF
end IsingMatching.PC31Physical
