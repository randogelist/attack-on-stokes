import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.FieldTheory.IsAlgClosed.Classification
import Mathlib.RingTheory.Algebraic.Basic

/-! A purely algebraic fixed-field criterion. The automorphisms here need
not be continuous, so one may apply them to finite coefficient identities
but cannot assume that they commute with an infinite sum. -/

namespace OZDI.FixedPair

/-- Extend an automorphism of any embedded domain by acting on coefficients
over a transcendence basis, then extending through the algebraic closure. -/
private theorem extend_domain_aut {S : Type} [CommRing S] [IsDomain S]
    (i : S →+* ℂ) (hi : Function.Injective i) (e : S ≃+* S) :
    ∃ σ : ℂ ≃+* ℂ, ∀ s : S, σ (i s) = i (e s) := by
  letI : Algebra S ℂ := i.toAlgebra
  letI : FaithfulSMul S ℂ := (faithfulSMul_iff_algebraMap_injective S ℂ).mpr hi
  obtain ⟨ι, v, hv⟩ := exists_isTranscendenceBasis' S ℂ
  let A := Algebra.adjoin S (Set.range v)
  letI : IsAlgClosure A ℂ := IsAlgClosed.isAlgClosure_of_transcendence_basis v hv
  let d : MvPolynomial ι S ≃ₐ[S] A := hv.1.aevalEquiv
  let g : A ≃+* A :=
    (d.symm.toRingEquiv.trans (MvPolynomial.mapEquiv ι e)).trans d.toRingEquiv
  refine ⟨IsAlgClosure.equivOfEquiv ℂ ℂ g, ?_⟩
  intro s
  have hg : g (algebraMap S A s) = algebraMap S A (e s) := by
    change d (MvPolynomial.mapEquiv ι e (d.symm (algebraMap S A s))) = _
    rw [d.symm.commutes]
    change d (MvPolynomial.mapEquiv ι e (MvPolynomial.C s)) = _
    rw [MvPolynomial.mapEquiv_apply, MvPolynomial.map_C]
    exact d.commutes (e s)
  change IsAlgClosure.equivOfEquiv ℂ ℂ g
    (algebraMap A ℂ (algebraMap S A s)) = algebraMap A ℂ (algebraMap S A (e s))
  rw [IsAlgClosure.equivOfEquiv_algebraMap, hg]

/-- Every complex number fixed by the pointwise stabilizer of a subfield
belongs to that subfield. -/
theorem mem_of_fixed (K : Subfield ℂ) (x : ℂ)
    (h : ∀ σ : ℂ ≃+* ℂ, (∀ z : ℂ, z ∈ K → σ z = z) → σ x = x) : x ∈ K := by
  by_cases hx : IsAlgebraic K x
  · let L := algebraicClosure K ℂ
    let y : L := ⟨x, mem_algebraicClosure_iff.mpr hx⟩
    have hy : y ∈ Set.range (algebraMap K L) := by
      apply (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := ↥K) y).mpr
      intro τ
      obtain ⟨σ, hσ⟩ := extend_domain_aut (algebraMap L ℂ)
        (algebraMap L ℂ).injective τ.toRingEquiv
      have hk : ∀ z : ℂ, z ∈ K → σ z = z := by
        intro z hz
        let a : K := ⟨z, hz⟩
        have ha := hσ (algebraMap K L a)
        change σ (algebraMap L ℂ (algebraMap K L a)) =
          algebraMap L ℂ (τ (algebraMap K L a)) at ha
        rw [τ.commutes] at ha
        exact ha
      apply (algebraMap L ℂ).injective
      exact (hσ y).symm.trans (h σ hk)
    obtain ⟨a, ha⟩ := hy
    have he : (a : ℂ) = x := congrArg (algebraMap L ℂ) ha
    exact he ▸ a.property
  · have hinj : Function.Injective (Polynomial.aeval (R := K) x) :=
      transcendental_iff_injective.mp hx
    let τ := Polynomial.algEquivAevalXAddC (1 : K)
    obtain ⟨σ, hσ⟩ := extend_domain_aut
      (Polynomial.aeval (R := K) x).toRingHom hinj τ.toRingEquiv
    have he (p : Polynomial K) :
        σ (Polynomial.aeval x p) = Polynomial.aeval x (τ p) := hσ p
    have hk : ∀ z : ℂ, z ∈ K → σ z = z := by
      intro z hz
      let a : K := ⟨z, hz⟩
      have ha := he (algebraMap K (Polynomial K) a)
      rw [τ.commutes, (Polynomial.aeval (R := K) x).commutes] at ha
      exact ha
    have hX : τ Polynomial.X = Polynomial.X + 1 := by
      simp [τ, Polynomial.algEquivAevalXAddC]
    have hshift := he Polynomial.X
    rw [hX, map_add, map_one, Polynomial.aeval_X, h σ hk] at hshift
    exact False.elim (one_ne_zero (show (1 : ℂ) = 0 by
      exact add_left_cancel (hshift.symm.trans (add_zero x).symm)))

end OZDI.FixedPair
