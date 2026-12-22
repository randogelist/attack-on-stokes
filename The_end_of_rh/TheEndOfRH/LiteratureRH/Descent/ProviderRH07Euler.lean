import ArtinRH.NativeMeromorphicDescent
import TheEndOfRH.LiteratureRH.Descent.CanonicalProviders

set_option autoImplicit false
noncomputable section
namespace TheEndOfRH.LiteratureRH.Descent.ProviderRH07Euler
open Filter CanonicalProviders
open scoped Topology

theorem germs {f g : ℂ → ℂ} (hf : MeromorphicOn f Set.univ)
    (hg : MeromorphicOn g Set.univ) (e : ∀ s : ℂ, 1 < s.re → f s = g s)
    (z : ℂ) : f =ᶠ[𝓝[≠] z] g := by
  have hd : MeromorphicOn (f - g) Set.univ := fun x hx => (hf x hx).sub (hg x hx)
  have ht : meromorphicOrderAt (f - g) 2 = ⊤ := by
    apply meromorphicOrderAt_eq_top_iff.mpr
    have ho : IsOpen {s : ℂ | 1 < s.re} := isOpen_lt continuous_const Complex.continuous_re
    have h2 : (2 : ℂ) ∈ {s : ℂ | 1 < s.re} := by change 1 < (2 : ℂ).re; norm_num
    filter_upwards [mem_nhdsWithin_of_mem_nhds (ho.mem_nhds h2)] with s hs
    exact sub_eq_zero.mpr (e s hs)
  have hz : meromorphicOrderAt (f - g) z = ⊤ := by
    by_contra hn
    exact hd.meromorphicOrderAt_ne_top_of_isPreconnected isPreconnected_univ
      (Set.mem_univ z) (Set.mem_univ 2) hn ht
  filter_upwards [meromorphicOrderAt_eq_top_iff.mp hz] with s hs
  exact sub_eq_zero.mp hs

variable {H : StripLFamily} {B : NativeArtinMeromorphicFamily}

structure Euler (H : StripLFamily) (B : NativeArtinMeromorphicFamily) where
  count : B.Object → ℕ
  factors : (L : B.Object) → Fin (count L) → H.Object
  exponent : (L : B.Object) → Fin (count L) → ℤ
  artin : ∀ L, MeromorphicOn (B.value L) Set.univ
  hecke : ∀ L i, MeromorphicOn (H.value (factors L i)) Set.univ
  agreement : ∀ L (s : ℂ), 1 < s.re → B.value L s =
    (∏ i : Fin (count L), (H.value (factors L i)) ^ (exponent L i)) s

def factorization (E : Euler H B) : BrauerGermFactorization H B where
  count := E.count
  factors := E.factors
  exponent := E.exponent
  local_factorization := by
    intro L z _
    apply germs (E.artin L) _ (E.agreement L) z
    intro s hs
    exact MeromorphicAt.prod (fun i _ => (E.hecke L i s hs).zpow (E.exponent L i))

theorem signed (F : RHFamilyData) (E : Euler F.finiteHecke B)
    (R : NativeArtinOrderReadout F.artin B) (h : Nonempty F.artin.Object)
    (hu : UNIVERSAL_RH (root F)) : CX_RH07 F.artin :=
  ⟨h, FINITE_HECKE_TO_SIGNED_ARTIN_OF_GERMS _ _ _ (factorization E) R
    (restrictRH (canonicalFiniteHeckeCover literalDirichletFamily F) hu)⟩

#print axioms germs
#print axioms factorization
#print axioms signed
end TheEndOfRH.LiteratureRH.Descent.ProviderRH07Euler
