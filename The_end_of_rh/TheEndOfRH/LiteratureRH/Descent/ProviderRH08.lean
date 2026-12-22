import TheEndOfRH.LiteratureRH.Descent.CanonicalProviders
import ArtinRH.NativeMeromorphicDescent
import Mathlib.Analysis.Meromorphic.NormalForm

set_option autoImplicit false
noncomputable section
namespace TheEndOfRH.LiteratureRH.Descent.ProviderRH08
open CanonicalProviders

theorem regular {f : ℂ → ℂ} (h : MeromorphicOn f Set.univ) (s : ℂ)
    (ho : 0 ≤ meromorphicOrderAt f s) :
    DifferentiableAt ℂ (toMeromorphicNFOn f Set.univ) s := by
  have hn := meromorphicNFOn_toMeromorphicNFOn f Set.univ s (Set.mem_univ s)
  apply AnalyticAt.differentiableAt
  apply hn.meromorphicOrderAt_nonneg_iff_analyticAt.mp
  rw [meromorphicOrderAt_congr (h.toMeromorphicNFOn_eq_self_on_nhdsNE (Set.mem_univ s))]
  exact ho

theorem preserve {f : ℂ → ℂ} (h : MeromorphicOn f Set.univ) (s : ℂ)
    (ha : AnalyticAt ℂ f s) : toMeromorphicNFOn f Set.univ s = f s := by
  rw [toMeromorphicNFOn_eq_toMeromorphicNFAt h (Set.mem_univ s),
    toMeromorphicNFAt_eq_self.2 ha.meromorphicNFAt]

structure Realization (F : RHFamilyData) (A : ArtinHolomorphyData)
    (B : NativeArtinMeromorphicFamily) where
  witness : ∃ L, A.irreducibleNontrivial L
  index : A.Object → F.artin.Object
  readout : NativeArtinOrderReadout F.artin B
  globalMeromorphic : ∀ L, A.irreducibleNontrivial L →
    MeromorphicOn (B.value (readout.embed (index L))) Set.univ
  euler : ∀ L, A.irreducibleNontrivial L → ∀ s : ℂ, 1 < s.re →
    AnalyticAt ℂ (B.value (readout.embed (index L))) s ∧
    B.value (readout.embed (index L)) s = A.eulerValue L s
  exterior : ∀ L, A.irreducibleNontrivial L → ∀ s : ℂ, ¬ InCriticalStrip s →
    0 ≤ meromorphicOrderAt (B.value (readout.embed (index L))) s

variable {F : RHFamilyData} {A : ArtinHolomorphyData} {B : NativeArtinMeromorphicFamily}

def Line (D : Realization F A B) : Prop :=
  ∀ L, A.irreducibleNontrivial L → ∀ s : ℂ, s.re = (1 : ℝ) / 2 →
    0 ≤ F.artin.signedOrder (D.index L) s

def provider (D : Realization F A B) (P : BrauerOrderSupply F.finiteHecke F.artin)
    (hl : Line D) : ArtinRegularitySupply (root F) A where
  value := fun L => toMeromorphicNFOn (B.value (D.readout.embed (D.index L))) Set.univ
  nontrivial := D.witness
  agreement := by
    intro L hL s hs
    obtain ⟨ha, he⟩ := D.euler L hL s hs
    exact (preserve (D.globalMeromorphic L hL) s ha).trans he
  offStripRegular := fun L hL s hs =>
    regular (D.globalMeromorphic L hL) s (D.exterior L hL s hs)
  badPointCover := by
    intro L hL s hs hb
    apply artinSupport F P (D.index L) s hs
    intro hz
    apply hb
    apply regular (D.globalMeromorphic L hL)
    rw [← D.readout.exact_order _ s hs, hz]
    simp
  lineRegular := by
    intro L hL s hs
    have hstrip : InCriticalStrip s := by unfold InCriticalStrip; rw [hs]; norm_num
    apply regular (D.globalMeromorphic L hL)
    rw [← D.readout.exact_order _ s hstrip, ← WithTop.coe_zero, WithTop.coe_le_coe]
    exact hl L hL s hs

#print axioms regular
#print axioms preserve
#print axioms provider
end TheEndOfRH.LiteratureRH.Descent.ProviderRH08
