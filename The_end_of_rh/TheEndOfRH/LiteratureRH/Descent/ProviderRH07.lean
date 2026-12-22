import TheEndOfRH.LiteratureRH.Descent.ProviderRH06
import ArtinRH.NativeMeromorphicDescent

set_option autoImplicit false
noncomputable section
namespace TheEndOfRH.LiteratureRH.Descent.ProviderRH07
open CanonicalProviders

variable {H : StripLFamily} {A : ArtinOrderFamily} {B : NativeArtinMeromorphicFamily}

theorem analytic (H : StripLFamily) (L : H.Object) :
    AnalyticOnNhd ℂ (H.value L) {s | InCriticalStrip s} :=
  (H.holomorphic L).analyticOnNhd
    ((isOpen_lt continuous_const Complex.continuous_re).inter
      (isOpen_lt Complex.continuous_re continuous_const))

theorem finiteOrder (H : StripLFamily) (L : H.Object) (s : ℂ) (hs : InCriticalStrip s) :
    meromorphicOrderAt (H.value L) s ≠ ⊤ := by
  have hc : Convex ℝ {z : ℂ | InCriticalStrip z} :=
    (convex_halfSpace_gt Complex.reLm.isLinear 0).inter
      (convex_halfSpace_lt Complex.reLm.isLinear 1)
  obtain ⟨z, hz, hn⟩ := H.nonzero L
  have ha := analytic H L
  have h0 := (ha z hz).analyticOrderAt_eq_zero.mpr hn
  have ht := ha.analyticOrderAt_ne_top_of_isPreconnected hc.isPreconnected hz hs
    (by rw [h0]; simp)
  rw [(ha s hs).meromorphicOrderAt_eq]
  obtain ⟨n, hn'⟩ := ENat.ne_top_iff_exists.mp ht
  simp [← hn']

private theorem sumCast {n : ℕ} (f : Fin n → ℤ) (S : Finset (Fin n)) :
    ((∑ i ∈ S, f i : ℤ) : WithTop ℤ) = ∑ i ∈ S, (f i : WithTop ℤ) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, WithTop.coe_add, ih]

def brauer (P : BrauerGermFactorization H B) (R : NativeArtinOrderReadout A B) :
    BrauerOrderSupply H A where
  heckeOrder := fun T s => (meromorphicOrderAt (H.value T) s).untop₀
  order_readout := by
    intro T s hs hn
    by_contra h
    have ha := analytic H T s hs
    apply hn
    rw [ha.meromorphicOrderAt_eq, ha.analyticOrderAt_eq_zero.mpr h]
    simp
  count := fun L => P.count (R.embed L)
  factor := fun L => P.factors (R.embed L)
  exponent := fun L => P.exponent (R.embed L)
  signed_identity := by
    intro L s hs
    apply WithTop.coe_injective
    rw [R.exact_order L s hs, meromorphicOrderAt_congr (P.local_factorization _ s hs)]
    have hm (i : Fin (P.count (R.embed L))) :=
      (analytic H (P.factors (R.embed L) i) s hs).meromorphicAt
    rw [meromorphicOrderAt_prod (fun i _ => (hm i).zpow (P.exponent (R.embed L) i)), sumCast]
    apply Finset.sum_congr rfl
    intro i _
    rw [meromorphicOrderAt_zpow (hm i), WithTop.coe_mul,
      WithTop.coe_untop₀_of_ne_top (finiteOrder H _ s hs)]

theorem descent (F : RHFamilyData) (P : BrauerGermFactorization F.finiteHecke B)
    (R : NativeArtinOrderReadout F.artin B) (hu : UNIVERSAL_RH (root F)) :
    CX_RH07 F.artin ↔ Nonempty F.artin.Object :=
  artin_iff F (brauer P R) hu

#print axioms finiteOrder
#print axioms brauer
#print axioms descent
end TheEndOfRH.LiteratureRH.Descent.ProviderRH07
