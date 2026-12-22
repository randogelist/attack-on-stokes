import TheEndOfRH.LiteratureRH.Descent.ArtinJoint
import TheEndOfRH.LiteratureRH.Descent.ProviderRH07

set_option autoImplicit false
noncomputable section
namespace TheEndOfRH.LiteratureRH.Descent.ArtinPositive
open CanonicalProviders ProviderRH07 ProviderRH08 ProviderRH07Euler ArtinJoint

variable {F : RHFamilyData} {A : ArtinHolomorphyData} {B : NativeArtinMeromorphicFamily}

theorem order_nonneg (H : StripLFamily) (L : H.Object) (s : ℂ) (hs : InCriticalStrip s) :
    0 ≤ (meromorphicOrderAt (H.value L) s).untop₀ := by
  have hn := (analytic H L s hs).meromorphicOrderAt_nonneg
  apply WithTop.coe_le_coe.mp
  rw [WithTop.coe_zero, WithTop.coe_untop₀_of_ne_top (finiteOrder H L s hs)]
  exact hn

def Positive (D : Realization F A B) (E : Euler F.finiteHecke B) : Prop :=
  ∀ L, A.irreducibleNontrivial L → ∀ i, 0 ≤ E.exponent (D.readout.embed (D.index L)) i

theorem noPoles (D : Realization F A B) (E : Euler F.finiteHecke B) (hp : Positive D E) :
    NoPoles D := by
  intro L hL s hs
  rw [(brauer (factorization E) D.readout).signed_identity (D.index L) s hs]
  apply Finset.sum_nonneg
  intro i _
  exact mul_nonneg (hp L hL i)
    (order_nonneg F.finiteHecke (E.factors (D.readout.embed (D.index L)) i) s hs)

theorem entire (D : Realization F A B) (E : Euler F.finiteHecke B) (hp : Positive D E) :
    CX_RH08 A :=
  (entire_iff D).mpr (noPoles D E hp)

def providers (D : Realization F A B) (E : Euler F.finiteHecke B) (hp : Positive D E) :
    BrauerOrderSupply F.finiteHecke F.artin × ArtinRegularitySupply (root F) A := by
  let P := brauer (factorization E) D.readout
  refine ⟨P, provider D P ?_⟩
  intro L hL s hs
  apply noPoles D E hp L hL s
  unfold InCriticalStrip
  rw [hs]
  norm_num

#print axioms entire
#print axioms providers
end TheEndOfRH.LiteratureRH.Descent.ArtinPositive
