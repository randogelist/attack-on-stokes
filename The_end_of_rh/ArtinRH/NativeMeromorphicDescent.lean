import TheEndOfRH.Endpoints.ArtinRH.Statement
import TheEndOfRH.Endpoints.FiniteHeckeGRH.Statement
import Mathlib.Analysis.Meromorphic.Order
import Mathlib.Analysis.Complex.Basic

set_option autoImplicit false
noncomputable section

open Filter
open scoped BigOperators Topology

namespace TheEndOfRH

/-- Meromorphic finite-image Artin functions, in a represented family.
Literal Artin arithmetic realization remains a separate obligation. -/
structure NativeArtinMeromorphicFamily where
  Object : Type
  value : Object → ℂ → ℂ
  meromorphic : ∀ L : Object,
    MeromorphicOn (value L) {ρ : ℂ | InCriticalStrip ρ}

/-- Genuine native local-order endpoint. Zero order excludes both a zero
and a pole of the meromorphic germ at the point. -/
def NATIVE_ARTIN_RH (A : NativeArtinMeromorphicFamily) : Prop :=
  ∀ L : A.Object, ∀ ρ : ℂ, InCriticalStrip ρ →
    ρ.re ≠ (1 : ℝ) / 2 → meromorphicOrderAt (A.value L) ρ = 0

/-- Brauer induction and Artin formalism supply a finite product of
integer powers of Hecke L-functions. Use equality of punctured germs,
not totalized division at individual singular points. The signed
local-order identity is NOT assumed in this interface. -/
structure BrauerGermFactorization
    (H : StripLFamily) (A : NativeArtinMeromorphicFamily) where
  count : A.Object → ℕ
  factors : (L : A.Object) → Fin (count L) → H.Object
  exponent : (L : A.Object) → Fin (count L) → ℤ
  local_factorization : ∀ L ρ, InCriticalStrip ρ →
    A.value L =ᶠ[𝓝[≠] ρ]
      (∏ i : Fin (count L), (H.value (factors L i)) ^ (exponent L i))

private theorem criticalStrip_isOpen :
    IsOpen {ρ : ℂ | InCriticalStrip ρ} := by
  exact (isOpen_lt continuous_const Complex.continuous_re).inter
    (isOpen_lt Complex.continuous_re continuous_const)

private theorem analyticAt_hecke
    (H : StripLFamily) (L : H.Object) {ρ : ℂ} (hs : InCriticalStrip ρ) :
    AnalyticAt ℂ (H.value L) ρ :=
  ((H.holomorphic L).analyticOnNhd criticalStrip_isOpen) ρ hs

/-- AX12-native: a zero-free holomorphic Hecke factor has native
meromorphic order zero at every off-line point in the strip. -/
theorem HECKE_NATIVE_ORDER_ZERO
    (H : StripLFamily) (h : FINITE_HECKE_GRH H)
    (L : H.Object) (ρ : ℂ) (hs : InCriticalStrip ρ)
    (hoff : ρ.re ≠ (1 : ℝ) / 2) :
    meromorphicOrderAt (H.value L) ρ = 0 := by
  have ha := analyticAt_hecke H L hs
  have hn : H.value L ρ ≠ 0 := by
    intro hz
    exact hoff (h L ρ (show H.marked.nontrivialZero L ρ from ⟨hs, hz⟩))
  rw [ha.meromorphicOrderAt_eq, ha.analyticOrderAt_eq_zero.mpr hn]
  simp

/-- Downward Artin transport using native Mathlib meromorphic order.
All integer powers, including negative powers, are covered. -/
theorem FINITE_HECKE_TO_NATIVE_ARTIN
    (H : StripLFamily) (A : NativeArtinMeromorphicFamily)
    (P : BrauerGermFactorization H A)
    (h : FINITE_HECKE_GRH H) : NATIVE_ARTIN_RH A := by
  intro L ρ hs hoff
  have hm (i : Fin (P.count L)) :
      MeromorphicAt (H.value (P.factors L i)) ρ :=
    (analyticAt_hecke H (P.factors L i) hs).meromorphicAt
  have hz (i : Fin (P.count L)) :
      meromorphicOrderAt ((H.value (P.factors L i)) ^ (P.exponent L i)) ρ = 0 := by
    rw [meromorphicOrderAt_zpow (hm i),
      HECKE_NATIVE_ORDER_ZERO H h (P.factors L i) ρ hs hoff, mul_zero]
  have hprod :
      meromorphicOrderAt
        (∏ i : Fin (P.count L), (H.value (P.factors L i)) ^ (P.exponent L i)) ρ = 0 := by
    rw [meromorphicOrderAt_prod
      (fun i _ => (hm i).zpow (P.exponent L i))]
    exact Finset.sum_eq_zero (fun i _ => hz i)
  exact (meromorphicOrderAt_congr (P.local_factorization L ρ hs)).trans hprod

/-- Exact compatibility with the earlier signed-integer endpoint.
This is a readout of native orders, not an Artin RH assumption. -/
structure NativeArtinOrderReadout
    (A : ArtinOrderFamily) (B : NativeArtinMeromorphicFamily) where
  embed : A.Object → B.Object
  exact_order : ∀ L ρ, InCriticalStrip ρ →
    (A.signedOrder L ρ : WithTop ℤ) =
      meromorphicOrderAt (B.value (embed L)) ρ

/-- The native-order theorem supplies the original Artin endpoint. -/
theorem NATIVE_ARTIN_TO_SIGNED_ARTIN
    (A : ArtinOrderFamily) (B : NativeArtinMeromorphicFamily)
    (R : NativeArtinOrderReadout A B) (h : NATIVE_ARTIN_RH B) :
    FINITE_IMAGE_ARTIN_RH A := by
  intro L ρ hs hn
  by_contra hoff
  have heq : (A.signedOrder L ρ : WithTop ℤ) = 0 :=
    (R.exact_order L ρ hs).trans (h (R.embed L) ρ hs hoff)
  apply hn
  exact_mod_cast heq

/-- Receiving theorem for the existing family-tree Artin declaration,
without the old assumed signed Brauer identity. -/
theorem FINITE_HECKE_TO_SIGNED_ARTIN_OF_GERMS
    (H : StripLFamily) (A : ArtinOrderFamily)
    (B : NativeArtinMeromorphicFamily)
    (P : BrauerGermFactorization H B)
    (R : NativeArtinOrderReadout A B)
    (h : FINITE_HECKE_GRH H) : FINITE_IMAGE_ARTIN_RH A :=
  NATIVE_ARTIN_TO_SIGNED_ARTIN A B R (FINITE_HECKE_TO_NATIVE_ARTIN H B P h)

end TheEndOfRH
