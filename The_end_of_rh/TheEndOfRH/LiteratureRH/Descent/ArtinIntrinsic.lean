import TheEndOfRH.LiteratureRH.Descent.ProviderRH07
import TheEndOfRH.LiteratureRH.Descent.ProviderRH07Euler

set_option autoImplicit false
noncomputable section
namespace TheEndOfRH.LiteratureRH.Descent.ArtinIntrinsic
open CanonicalProviders ProviderRH07 ProviderRH07Euler

variable {H : StripLFamily} {B : NativeArtinMeromorphicFamily}

def orders (B : NativeArtinMeromorphicFamily) : ArtinOrderFamily where
  Object := B.Object
  signedOrder := fun L s => (meromorphicOrderAt (B.value L) s).untop₀

private theorem sumCast {n : ℕ} (f : Fin n → ℤ) (S : Finset (Fin n)) :
    ((∑ i ∈ S, f i : ℤ) : WithTop ℤ) = ∑ i ∈ S, (f i : WithTop ℤ) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, WithTop.coe_add, ih]

theorem finite (P : BrauerGermFactorization H B) (L : B.Object)
    (s : ℂ) (hs : InCriticalStrip s) : meromorphicOrderAt (B.value L) s ≠ ⊤ := by
  let f (i : Fin (P.count L)) : ℤ :=
    P.exponent L i * (meromorphicOrderAt (H.value (P.factors L i)) s).untop₀
  have he : ((∑ i, f i : ℤ) : WithTop ℤ) = meromorphicOrderAt (B.value L) s := by
    have hm (i : Fin (P.count L)) := (analytic H (P.factors L i) s hs).meromorphicAt
    rw [sumCast, meromorphicOrderAt_congr (P.local_factorization L s hs),
      meromorphicOrderAt_prod (fun i _ => (hm i).zpow (P.exponent L i))]
    apply Finset.sum_congr rfl
    intro i _
    unfold f
    rw [meromorphicOrderAt_zpow (hm i), WithTop.coe_mul,
      WithTop.coe_untop₀_of_ne_top (finiteOrder H _ s hs)]
  rw [← he]
  simp

def readout (P : BrauerGermFactorization H B) : NativeArtinOrderReadout (orders B) B where
  embed := fun L => L
  exact_order := fun L s hs => WithTop.coe_untop₀_of_ne_top (finite P L s hs)

def supply (E : Euler H B) : BrauerOrderSupply H (orders B) :=
  brauer (factorization E) (readout (factorization E))

theorem descent (F : RHFamilyData) (E : Euler F.finiteHecke B)
    (h : Nonempty B.Object) (hu : UNIVERSAL_RH (root F)) : CX_RH07 (orders B) :=
  ⟨h, FINITE_HECKE_TO_SIGNED_ARTIN_OF_GERMS _ _ _ (factorization E)
    (readout (factorization E))
    (restrictRH (canonicalFiniteHeckeCover literalDirichletFamily F) hu)⟩

theorem matched (F : RHFamilyData) (E : Euler F.finiteHecke B)
    (eq : F.artin = orders B) (h : Nonempty B.Object) (hu : UNIVERSAL_RH (root F)) :
    CX_RH07 F.artin := by
  rw [eq]
  exact descent F E h hu

#print axioms finite
#print axioms supply
#print axioms matched
end TheEndOfRH.LiteratureRH.Descent.ArtinIntrinsic
