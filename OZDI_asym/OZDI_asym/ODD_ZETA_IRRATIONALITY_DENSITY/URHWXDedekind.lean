import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWXDedekindEuler
import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWXTrivial
import Mathlib.Analysis.Analytic.IsolatedZeros

/-!
# WX-02 / WX-I02. From real Euler samples to the selected Hecke cover

For each represented field, allow the matching Hecke object to vary in
a finite set at real arguments approaching 2 from above. One object then
works throughout the strip. Its continuation need only be regular on an
open connected region linking 2 to the strip and avoiding 1.

`selected_h2` still takes an arithmetic realization in the fixed family.
The family-data declaration alone supplies no such match.
-/

set_option autoImplicit false
noncomputable section

namespace Secondgen.Admission.OddURH.WX02

open Filter LanglandsAssembly TheEndOfRH TheEndOfRH.RHAxioms
open scoped Topology

variable {K : Type} [Field K] [NumberField K] {H : StripLFamily}

/-- The set of omitted places and the finite set of candidates are fixed
before sampling. Only values in the convergence region are compared. -/
def EulerSamples (H : StripLFamily) (Q : Finset (Place K)) (U : Set ℂ) : Prop :=
  ∃ A : Finset H.Object,
    (∀ L ∈ A, DifferentiableOn ℂ (H.value L) U) ∧
    ∃ᶠ r : ℝ in 𝓝[>] (2 : ℝ), ∃ L ∈ A, HasProd (localFactor Q r) (H.value L r)

/-- With a unitary Euler expansion at the real arguments it suffices to
attain the majorant in modulus once. The selected candidate is explicit. -/
theorem EulerSamples.of_one_value {Q : Finset (Place K)} {U : Set ℂ}
    (L : H.Object) (hd : DifferentiableOn ℂ (H.value L) U)
    {a : Place K → ℂ} (ha : ∀ v ∉ Q, ‖a v‖ ≤ 1)
    (hp : ∀ r : ℝ, 2 ≤ r → HasProd (twistedFactor Q a r) (H.value L r))
    (he : ‖H.value L 2‖ = ‖NumberField.dedekindZeta K 2 * correction Q 2‖) :
    EulerSamples H Q U := by
  have hp2 : HasProd (twistedFactor Q a 2) (H.value L 2) := by simpa using hp 2 le_rfl
  have hm := one_value ha hp2 he
  refine ⟨{L}, by simpa using hd, ?_⟩
  apply Eventually.frequently
  refine eventually_nhdsWithin_of_forall fun r hr => ?_
  refine ⟨L, Finset.mem_singleton_self _, ?_⟩
  rw [← hm]
  exact hp r (show 2 < r from hr).le

private theorem real_approach :
    Tendsto (fun r : ℝ => (r : ℂ)) (𝓝[>] (2 : ℝ)) (𝓝[≠] (2 : ℂ)) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · exact (Complex.continuous_ofReal.tendsto (2 : ℝ)).mono_left nhdsWithin_le_nhds
  · refine eventually_nhdsWithin_of_forall fun r hr => ?_
    exact fun he => (show 2 < r from hr).ne' (Complex.ofReal_injective he)

/-- A single candidate agrees with the corrected continuation, including
at points not in the half-plane of absolute convergence. -/
theorem EulerSamples.identify {Q : Finset (Place K)} {U : Set ℂ}
    (h : EulerSamples H Q U) (D : DedekindContinuation K)
    (ho : IsOpen U) (hc : IsPreconnected U) (ht : (2 : ℂ) ∈ U) (hp : (1 : ℂ) ∉ U) :
    ∃ L : H.Object, DifferentiableOn ℂ (H.value L) U ∧
      Set.EqOn (H.value L) (fun s => D.value s * correction Q s) U := by
  obtain ⟨A, hd, hm⟩ := h
  obtain ⟨L, hL, he⟩ := (frequently_exists_finset A).mp hm
  have hu : U ⊆ ({1}ᶜ : Set ℂ) := fun s hs heq => hp ((show s = 1 from heq) ▸ hs)
  have ha : DifferentiableOn ℂ (fun s => D.value s * correction Q s) U :=
    (D.holomorphic.mono hu).mul (correction_entire Q).differentiableOn
  refine ⟨L, hd L hL, ((hd L hL).analyticOnNhd ho).eqOn_of_preconnected_of_frequently_eq
    (ha.analyticOnNhd ho) hc ht ?_⟩
  apply real_approach.frequently
  have hr : ∀ᶠ r : ℝ in 𝓝[>] (2 : ℝ), 2 < r := self_mem_nhdsWithin
  refine (he.and_eventually hr).mono ?_
  rintro r ⟨hprod, hgt⟩
  have hs : 1 < (r : ℂ).re := one_lt_two.trans hgt
  exact (hprod.unique (trivial_euler Q hs)).trans
    (congrArg (fun z => z * correction Q r) (D.euler_agreement r hs).symm)

/-- Without deletions and with punctured-plane regularity the sample
test is equivalent to the original full-value supplier. -/
def FullSamples (H : StripLFamily) : Prop :=
  ∀ (K : Type) [Field K] [NumberField K], Nonempty (DedekindContinuation K) →
    EulerSamples H (∅ : Finset (Place K)) ({1}ᶜ : Set ℂ)

theorem full_samples_iff (H : StripLFamily) : FullSamples H ↔ TrivialHeckeValues H := by
  constructor
  · intro h K f nf hK
    obtain ⟨D⟩ := hK
    have hc : IsPreconnected ({1}ᶜ : Set ℂ) :=
      (isConnected_compl_singleton_of_one_lt_rank (by simp) (1 : ℂ)).isPreconnected
    obtain ⟨L, hd, he⟩ := (h K ⟨D⟩).identify D isOpen_compl_singleton hc
      (by norm_num) (by simp)
    refine ⟨L, hd, fun s hs => ?_⟩
    have hn : s ≠ 1 := by
      intro heq
      rw [heq, Complex.one_re] at hs
      exact lt_irrefl _ hs
    simpa only [correction, Finset.prod_empty, mul_one, D.euler_agreement s hs] using he hn
  · intro h K f nf hK
    obtain ⟨L, hd, he⟩ := h K hK
    refine ⟨{L}, by simpa using hd, ?_⟩
    apply Eventually.frequently
    refine eventually_nhdsWithin_of_forall fun r hr => ?_
    have hs : 1 < (r : ℂ).re := one_lt_two.trans (show 2 < r from hr)
    refine ⟨L, Finset.mem_singleton_self _, ?_⟩
    rw [he _ hs]
    simpa only [correction, Finset.prod_empty, mul_one] using
      trivial_euler (∅ : Finset (Place K)) hs

theorem cover_of_full_samples (h : FullSamples H) :
    ZeroCover (dedekindMarked literalDedekindFamily) H.marked :=
  literalCoverOfTrivialValues ((full_samples_iff H).mp h)

/-- The weaker normalization may omit any fixed finite set of places.
The region and the omitted set may depend on the represented field. -/
def EulerRealization (H : StripLFamily) : Prop :=
  ∀ (K : Type) [Field K] [NumberField K], Nonempty (DedekindContinuation K) →
    ∃ (Q : Finset (Place K)) (U : Set ℂ), IsOpen U ∧ IsPreconnected U ∧
      (2 : ℂ) ∈ U ∧ (1 : ℂ) ∉ U ∧ {s | InCriticalStrip s} ⊆ U ∧ EulerSamples H Q U

theorem FullSamples.realization (h : FullSamples H) : EulerRealization H := by
  intro K f nf hK
  exact ⟨∅, {1}ᶜ, isOpen_compl_singleton,
    (isConnected_compl_singleton_of_one_lt_rank (by simp) (1 : ℂ)).isPreconnected,
    by norm_num, by simp, fun _ hs => strip_avoids_pole hs, h K hK⟩

/-- The witness is independent of ρ. Any presentation of d works because
the conclusion is stated on d.val itself. -/
theorem EulerRealization.witness (h : EulerRealization H) (d : LiteralDedekindValue) :
    ∃ L : H.Object, ∀ ρ : ℂ, InCriticalStrip ρ → (H.value L ρ = 0 ↔ d.val ρ = 0) := by
  obtain ⟨K, f, nf, D, hd⟩ := d.property
  let _ : Field K := f
  let _ : NumberField K := nf
  obtain ⟨Q, U, ho, hc, ht, hp, hu, hm⟩ := h K ⟨D⟩
  obtain ⟨L, _, he⟩ := hm.identify D ho hc ht hp
  refine ⟨L, fun ρ hρ => ?_⟩
  have hval : H.value L ρ = D.value ρ * correction Q ρ := he (hu hρ)
  rw [hval, hd, mul_eq_zero, or_iff_left (correction_ne_zero Q hρ.1)]

theorem EulerRealization.sector (h : EulerRealization H) :
    ZeroCover trivialHeckeSector.marked H.marked := by
  intro d ρ hz
  change LiteralDedekindValue at d
  change InCriticalStrip ρ ∧ d.val ρ = 0 at hz
  obtain ⟨L, he⟩ := h.witness d
  exact ⟨L, hz.1, (he ρ hz.1).mpr hz.2⟩

/-- The selected H-02 type, with the remaining supplier visible. -/
theorem selected_h2 (h : EulerRealization selectedFamilies.hecke) :
    ZeroCover (dedekindMarked literalDedekindFamily) selectedFamilies.hecke.marked :=
  (literalCover_iff_trivialSector selectedFamilies.hecke).mpr h.sector

def selected_providers
    (h1 : ZeroCover selectedFamilies.hecke.marked (grandMarked selectedFamilies.grand))
    (h : EulerRealization selectedFamilies.hecke)
    (h3 : FiniteHeckeDedekindProduct literalDedekindFamily selectedFamilies.finiteHecke) :
    DownwardProviders selectedFamilies where
  hecke := h1
  dedekind := selected_h2 h
  classField := h3

/-- Supply the second slot only. The other six hypotheses are unchanged. -/
theorem selected_root
    {bG fG aG : selectedFamilies.grand.Datum → ℕ → ℝ}
    {bM fM aM : selectedFamilies.motivic.marked.Object → ℕ → ℝ}
    (h1 : ZeroCover selectedFamilies.hecke.marked (grandMarked selectedFamilies.grand))
    (h : EulerRealization selectedFamilies.hecke)
    (h3 : FiniteHeckeDedekindProduct literalDedekindFamily selectedFamilies.finiteHecke)
    (h4 : ∀ g, AxisReadout (selectedFamilies.grand.nontrivialZero g) (bG g) (fG g) (aG g))
    (h5 : ∀ m, AxisReadout (selectedFamilies.motivic.marked.nontrivialZero m) (bM m) (fM m) (aM m))
    (h6 : ∀ g, ∀ J : ℕ, ∃ j ≥ J, bG g j * (fG g j - aG g j) ≤ 1)
    (h7 : ∀ m, ∀ J : ℕ, ∃ j ≥ J, bM m j * (fM m j - aM m j) ≤ 1) :
    UNIVERSAL_RH selectedUniversal :=
  selected_b_tier_root h1 (selected_h2 h) h3 h4 h5 h6 h7

#check @selected_h2
#check @selected_providers
#check @selected_root
#print axioms EulerSamples.of_one_value
#print axioms EulerSamples.identify
#print axioms full_samples_iff
#print axioms cover_of_full_samples
#print axioms FullSamples.realization
#print axioms EulerRealization.witness
#print axioms EulerRealization.sector
#print axioms selected_h2
#print axioms selected_providers
#print axioms selected_root

end Secondgen.Admission.OddURH.WX02

end
