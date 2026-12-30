import SCHANUEL.MO438294Tangent
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.RingTheory.Localization.FractionRing

/-!
Native fraction-field Bézout and exact tangent admission receiver.
The coefficient evaluation is any injective map K[X] → L, and the
second coordinate is nonzero. No numerical admission is assumed
except in the explicitly named receiver.
-/
namespace MO438294Tangent
open Polynomial
noncomputable section

variable {K L : Type*} [Field K] [CharZero K] [Field L]

abbrev CoeffFrac (K : Type*) [Field K] := FractionRing (Polynomial K)

/-- Primitive irreducible nondivisibility survives passage to K(X)[Y]. -/
theorem fraction_coprime_of_not_dvd
    {P Q : Polynomial (Polynomial K)} (hprim : P.IsPrimitive)
    (hirr : Irreducible P) (hnd : ¬ P ∣ Q) :
    IsCoprime (P.map (algebraMap (Polynomial K) (CoeffFrac K)))
      (Q.map (algebraMap (Polynomial K) (CoeffFrac K))) := by
  have hi := (hprim.irreducible_iff_irreducible_map_fraction_map
    (K := CoeffFrac K)).mp hirr
  apply hi.coprime_iff_not_dvd.mpr
  intro hd
  exact hnd (hprim.dvd_of_fraction_map_dvd_fraction_map hd)

/-- No two polynomials coprime over the fraction field can vanish
under an injective coefficient evaluation at the same second coordinate. -/
theorem eval₂_ne_zero_of_fraction_coprime
    (f : Polynomial K →+* L) (hf : Function.Injective f) (y : L)
    {P Q : Polynomial (Polynomial K)}
    (hcop : IsCoprime (P.map (algebraMap (Polynomial K) (CoeffFrac K)))
      (Q.map (algebraMap (Polynomial K) (CoeffFrac K))))
    (hP : P.eval₂ f y = 0) : Q.eval₂ f y ≠ 0 := by
  intro hQ
  let g : CoeffFrac K →+* L := IsFractionRing.lift hf
  have hg : g.comp (algebraMap (Polynomial K) (CoeffFrac K)) = f := by
    apply RingHom.ext
    intro x
    exact IsFractionRing.lift_algebraMap hf x
  obtain ⟨A,B,hAB⟩ := hcop
  have he := congrArg (Polynomial.eval₂RingHom g y) hAB
  change (A * P.map (algebraMap (Polynomial K) (CoeffFrac K)) +
    B * Q.map (algebraMap (Polynomial K) (CoeffFrac K))).eval₂ g y =
      (1 : Polynomial (CoeffFrac K)).eval₂ g y at he
  simpa only [Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_map,
    hg, hP, hQ, Polynomial.eval₂_one, mul_zero, add_zero, zero_ne_one] using he

/-- Exact transversality at any irreducible relation in K[X][Y].
The first coordinate is transcendental (f injective) and the second
nonzero. Every irreducible relation has NONZERO exponential tangent. -/
theorem irreducible_relation_tangent_ne_zero
    (f : Polynomial K →+* L) (hf : Function.Injective f) {y : L}
    (hy : y ≠ 0) {α : K} (hα : α ≠ 0)
    {P : Polynomial (Polynomial K)} (hirr : Irreducible P)
    (hP : P.eval₂ f y = 0) :
    (expTangent α P).eval₂ f y ≠ 0 := by
  have hdeg : P.natDegree ≠ 0 := by
    intro hd
    have hc := Polynomial.eq_C_of_natDegree_eq_zero hd
    have he : f (P.coeff 0) = 0 := by
      rw [← Polynomial.eval₂_C f y, ← hc]
      exact hP
    have hz : P.coeff 0 = 0 := hf (he.trans (map_zero f).symm)
    exact hirr.ne_zero (by rw [hc, hz, map_zero])
  have hnd : ¬ P ∣ expTangent α P := by
    intro h
    obtain ⟨n,c,hmon⟩ := dvd_expTangent_only_monomial hα hirr.ne_zero h
    have hc : (Polynomial.C c : Polynomial K) ≠ 0 := by
      intro hz
      exact hirr.ne_zero (by rw [hmon, hz, Polynomial.monomial_zero_right])
    have hfc : f (Polynomial.C c) ≠ 0 := by
      intro hz
      exact hc (hf (hz.trans (map_zero f).symm))
    rw [hmon, Polynomial.eval₂_monomial] at hP
    exact (mul_ne_zero hfc (pow_ne_zero n hy)) hP
  exact eval₂_ne_zero_of_fraction_coprime f hf y
    (fraction_coprime_of_not_dvd (hirr.isPrimitive hdeg) hirr hnd) hP

/-- If the exponential tangent preserves every numerical relation, the
entire evaluation has zero kernel. Factor induction removes the need
to assume a supplied minimal irreducible relation. -/
theorem eq_zero_of_admission
    (f : Polynomial K →+* L) (hf : Function.Injective f) {y : L}
    (hy : y ≠ 0) {α : K} (hα : α ≠ 0)
    (hadm : ∀ P : Polynomial (Polynomial K), P.eval₂ f y = 0 →
      (expTangent α P).eval₂ f y = 0)
    (P : Polynomial (Polynomial K)) : P.eval₂ f y = 0 → P = 0 := by
  induction P using WfDvdMonoid.induction_on_irreducible with
  | zero => intro _; rfl
  | unit u hu =>
    intro h
    exact False.elim ((hu.map (Polynomial.eval₂RingHom f y)).ne_zero h)
  | mul a i ha hi ih =>
    intro h
    rw [Polynomial.eval₂_mul] at h
    rcases mul_eq_zero.mp h with hz | hz
    · exact False.elim
        ((irreducible_relation_tangent_ne_zero f hf hy hα hi hz) (hadm i hz))
    · exact False.elim (ha (ih hz))

/-- The arithmetic tangent condition is equivalent to injectivity of the
full bivariate evaluation; it is not an unconditional numerical proof. -/
theorem admission_iff_injective
    (f : Polynomial K →+* L) (hf : Function.Injective f) {y : L}
    (hy : y ≠ 0) {α : K} (hα : α ≠ 0) :
    (∀ P : Polynomial (Polynomial K), P.eval₂ f y = 0 →
      (expTangent α P).eval₂ f y = 0) ↔
    Function.Injective (Polynomial.eval₂RingHom f y) := by
  constructor
  · intro h
    apply (injective_iff_map_eq_zero (Polynomial.eval₂RingHom f y)).2
    exact eq_zero_of_admission f hf hy hα h
  · intro hinj P hP
    have hz : P = 0 := hinj (hP.trans (map_zero (Polynomial.eval₂RingHom f y)).symm)
    subst P
    simp [expTangent]

#print axioms fraction_coprime_of_not_dvd
#print axioms eval₂_ne_zero_of_fraction_coprime
#print axioms irreducible_relation_tangent_ne_zero
#print axioms eq_zero_of_admission
#print axioms admission_iff_injective

end
end MO438294Tangent
