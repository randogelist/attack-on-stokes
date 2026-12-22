import TheEndOfRH.LiteratureRH.Descent.DirichletPrimitiveOrders
import TheEndOfRH.LiteratureRH.Descent.ArtinProviders

set_option autoImplicit false
noncomputable section
namespace TheEndOfRH.LiteratureRH.Descent.ArtinPrimitiveCancellation
open LanglandsAssembly DirichletAllLevels DirichletPrimitiveOrders ProviderRH08

variable {B : NativeArtinMeromorphicFamily} {F : RHFamilyData} {A : ArtinHolomorphyData}

def Grouped (P : BrauerGermFactorization allLevels B) (b : B.Object) : Prop :=
  ∃ key : Fin (P.count b) → Fin (P.count b),
    (∀ i, prim (P.factors b i) = prim (P.factors b (key i))) ∧
    ∀ j, 0 ≤ ∑ i, if key i = j then P.exponent b i else 0

theorem nonnegative (P : BrauerGermFactorization allLevels B) (b : B.Object)
    (h : Grouped P b) (s : ℂ) (hs : InCriticalStrip s) :
    0 ≤ meromorphicOrderAt (B.value b) s := by
  obtain ⟨key, same, net⟩ := h
  have he := (ArtinIntrinsic.readout P).exact_order b s hs
  change ((ArtinIntrinsic.orders B).signedOrder b s : WithTop ℤ) =
    meromorphicOrderAt (B.value b) s at he
  rw [← he, ← WithTop.coe_zero, WithTop.coe_le_coe, (primitiveSupply P).signed_identity b s hs]
  let v := fun i => (meromorphicOrderAt (prim (P.factors b i)).value s).untop₀
  refine ArtinCancellation.regroup (P.exponent b) v key ?_ net ?_
  · intro i
    unfold v
    rw [same i]
  · intro i
    exact ArtinPositive.order_nonneg ProviderRH10.family (prim (P.factors b i)) s hs

theorem entire (D : Realization F A B) (P : BrauerGermFactorization allLevels B)
    (h : ∀ L, A.irreducibleNontrivial L → Grouped P (D.readout.embed (D.index L))) :
    CX_RH08 A := by
  apply (ArtinJoint.entire_iff D).mpr
  intro L hL s hs
  have hn := nonnegative P _ (h L hL) s hs
  rw [← D.readout.exact_order (D.index L) s hs, ← WithTop.coe_zero, WithTop.coe_le_coe] at hn
  exact hn

def provider (U : UniversalCompletedLFamily) (D : Realization F A B)
    (P : BrauerGermFactorization allLevels B)
    (h : ∀ L, A.irreducibleNontrivial L → Grouped P (D.readout.embed (D.index L))) :
    ArtinRegularitySupply U A :=
  ArtinProviders.ofEntire U (entire D P h)

#print axioms nonnegative
#print axioms entire
#print axioms provider
end TheEndOfRH.LiteratureRH.Descent.ArtinPrimitiveCancellation
