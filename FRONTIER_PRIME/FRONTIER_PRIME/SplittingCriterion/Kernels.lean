import FRONTIER_PRIME.SplittingCriterion.Comparison
import FRONTIER_PRIME.SplittingCriterion.Generators

/-! The kernel of reduction following a rational automorphism is a prime
above q. Equality of two kernels forces agreement on each integral root. -/

noncomputable section
namespace FrontierPrime.SC
open NumberField
set_option autoImplicit false

def primeOfReduction {R F : Type} [CommRing R] [Field F] (q : ℕ) [CharP F q]
    (f : R →+* F) : ↥((Ideal.span {(q : ℤ)} : Ideal ℤ).primesOver R) := by
  refine ⟨RingHom.ker f, RingHom.ker_isPrime f, ⟨?_⟩⟩
  ext z
  rw [Ideal.mem_span_singleton, Ideal.mem_under, RingHom.mem_ker]
  change (q : ℤ) ∣ z ↔ f (z : R) = 0
  rw [map_intCast, CharP.intCast_eq_zero_iff F q]

variable {K : Type} [Field K] [NumberField K]

def integralMap (σ : K ≃ₐ[ℚ] K) : 𝓞 K →+* 𝓞 K :=
  RingOfIntegers.mapRingHom σ.toAlgHom.toRingHom

/-- Injectivity is checked on each binomial separately, so a common
root of their reductions causes no loss of information. -/
theorem prime_assignment_injective {m n q : ℕ}
    [Polynomial.IsSplittingField ℚ K (kummerPolynomial m n)]
    [Fact q.Prime] {F : Type} [Field F] [CharP F q] (f : 𝓞 K →+* F)
    (hm : 2 ≤ m) (hn : 1 ≤ n) (hmq : m < q) (hnq : n < q)
    (hs : ES.splitTest m n q) :
    Function.Injective (fun σ : K ≃ₐ[ℚ] K =>
      primeOfReduction q (f.comp (integralMap σ))) := by
  intro σ τ he
  have he' : RingHom.ker (f.comp (integralMap σ)) =
      RingHom.ker (f.comp (integralMap τ)) := congrArg Subtype.val he
  have hm0 : 0 < m := by omega
  have hq : 2 < q := hm.trans_lt hmq
  refine automorphism_ext (m := m) (n := n) hm0 hn σ τ ?_ ?_
  · intro a ha
    have h := compare_root (d := 2) (q := q) f (integralMap σ) (integralMap τ) he'
      hm0 hmq (by decide) hq (by simpa only [Nat.cast_two] using hs.2.1)
      a (by simpa only [Nat.cast_two] using ha)
    exact congrArg (fun z : 𝓞 K => (z : K)) h
  · intro a ha
    have h := compare_root (d := 1) (q := q) (k := n) f (integralMap σ) (integralMap τ) he'
      hn hnq (by decide) (by omega) (by simpa only [Nat.cast_one] using hs.2.2)
      a (by simpa only [Nat.cast_one] using ha)
    exact congrArg (fun z : 𝓞 K => (z : K)) h

end FrontierPrime.SC
end
