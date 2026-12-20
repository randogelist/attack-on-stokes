import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWX03BlockExample
import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWXHeckeTwist
import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHCanonical
import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHInfrastructure.Spine.Artin

/-!
# Literal translated characters, Dirichlet blocks and their virtual products

This application is independent of the selected family declaration. The
virtual products are explicit meromorphic functions. No identification
with a particular Artin representation is assumed or asserted.
-/

set_option autoImplicit false
noncomputable section

namespace Secondgen.Admission.OddURH.Infrastructure

open Filter LanglandsAssembly TheEndOfRH
open scoped Topology

theorem twists_line : UNIVERSAL_RH WX01.twistedCharacters.marked := by
  intro T s hs
  obtain ⟨P, hp⟩ := WX01.conductor_cover T s hs
  obtain ⟨d, w, hw, he⟩ := (WX01.twisted_mark_iff hs.1).mp ⟨P, hp⟩
  have hw' : InCriticalStrip w := by
    rw [InCriticalStrip, he]
    exact hs.1
  exact he.symm.trans (literal_dirichlet_line d w ⟨hw', hw⟩)

theorem blocks_line {H : StripLFamily} (M : WX03.BlockModel H) :
    UNIVERSAL_RH H.marked := by
  intro L s hs
  have hz : (∏ i, (M.labels L i).value s) = 0 := (M.value L hs.1).symm.trans hs.2
  obtain ⟨i, _, hi⟩ := Finset.prod_eq_zero_iff.mp hz
  let a := M.labels L i
  let T : WX01.DirichletTwist := ⟨a.q, a.nz, a.χ, 0⟩
  apply twists_line T s
  refine ⟨hs.1, ?_⟩
  change T.value s = 0
  change a.value s = 0 at hi
  simpa [WX01.DirichletTwist.value, WX01.twistPoint, T, WX03.Label.value] using hi

def virtualProducts (H : StripLFamily) {n : ℕ} (e : Fin n → ℤ) :
    NativeArtinMeromorphicFamily where
  Object := Fin n → H.Object
  value L := ∏ i : Fin n, (H.value (L i)) ^ (e i)
  meromorphic := by
    intro L
    apply MeromorphicOn.prod
    intro i _ z hz
    exact (WX05.strip_analytic H (L i) z hz).meromorphicAt.zpow (e i)

def virtualSamples (H : StripLFamily) {n : ℕ} (e : Fin n → ℤ) :
    BrauerSamples H (virtualProducts H e) where
  count _ := n
  factors L := (show Fin n → H.Object from L)
  exponent _ := e
  samples := by
    intro L
    refine ⟨(1/2:ℂ), by norm_num [InCriticalStrip], ?_⟩
    apply Eventually.frequently
    filter_upwards with z
    rfl

theorem block_quotients {H : StripLFamily} (M : WX03.BlockModel H)
    {n : ℕ} (e : Fin n → ℤ) :
    NATIVE_ARTIN_RH (virtualProducts H e) :=
  (virtualSamples H e).native (blocks_line M)

/-- Any partition of the four characters at level five into two pairs,
with arbitrary signed exponents and cancellations between the rows. -/
theorem pairs_five (p : Fin 2 × Fin 2 ≃ WX03.Pairs.G)
    (e : Fin 2 → ℤ) (s : ℂ) (hs : InCriticalStrip s) (hoff : s.re ≠ (1:ℝ)/2) :
    meromorphicOrderAt (∏ i : Fin 2, (WX03.Pairs.row p i) ^ (e i)) s = 0 :=
  block_quotients (WX03.Pairs.model p) e (fun i => i) s hs hoff

#print axioms twists_line
#print axioms blocks_line
#print axioms block_quotients
#print axioms pairs_five

end Secondgen.Admission.OddURH.Infrastructure

end
