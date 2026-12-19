import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWXRight

/-!
# The trivial Hecke sector of every represented number field

The open-strip nontriviality required by StripLFamily follows from analytic
uniqueness and the nonzero Dedekind residue. The finite product has one
factor, corresponding to the trivial extension. This construction keeps
the literal Dedekind family unchanged and makes no assertion identifying
the selected general or finite Hecke families with this sector.
-/

set_option autoImplicit false
noncomputable section

namespace Secondgen.Admission.OddURH

open Filter Set LanglandsAssembly TheEndOfRH TheEndOfRH.RHAxioms
open scoped Topology

theorem strip_avoids_pole {s : ℂ} (hs : InCriticalStrip s) : s ≠ 1 := by
  intro he
  have hh := hs.2
  rw [he, Complex.one_re] at hh
  exact lt_irrefl _ hh

/-- An identically zero strip would force a zero residue by continuation. -/
theorem continuation_nonzero_on_strip {K : Type} [Field K] [NumberField K]
    (D : DedekindContinuation K) : ∃ s : ℂ, InCriticalStrip s ∧ D.value s ≠ 0 := by
  by_contra hn
  have ho : IsOpen {s : ℂ | InCriticalStrip s} :=
    (isOpen_lt continuous_const Complex.continuous_re).inter
      (isOpen_lt Complex.continuous_re continuous_const)
  have hc : IsPreconnected ({1}ᶜ : Set ℂ) :=
    (isConnected_compl_singleton_of_one_lt_rank (by simp) (1 : ℂ)).isPreconnected
  have hm : InCriticalStrip ((1:ℂ)/2) := by norm_num [InCriticalStrip]
  have he : D.value =ᶠ[𝓝 ((1:ℂ)/2)] (fun _ => (0:ℂ)) := by
    filter_upwards [ho.mem_nhds hm] with s hs
    by_contra h
    exact hn ⟨s, hs, h⟩
  have hd : DifferentiableOn ℂ (fun _ : ℂ => (0:ℂ)) ({1}ᶜ : Set ℂ) :=
    differentiableOn_const _
  have hz : Set.EqOn D.value (fun _ => (0:ℂ)) ({1}ᶜ : Set ℂ) :=
    (D.holomorphic.analyticOnNhd isOpen_compl_singleton).eqOn_of_preconnected_of_eventuallyEq
      (hd.analyticOnNhd isOpen_compl_singleton) hc (strip_avoids_pole hm) he
  have hnz : (NumberField.dedekindZeta_residue K : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (NumberField.dedekindZeta_residue_ne_zero K)
  have ht : ∀ᶠ r : ℝ in 𝓝[>] (1:ℝ), 1 < r := self_mem_nhdsWithin
  obtain ⟨r, hr, hne⟩ := (ht.and
    ((NumberField.tendsto_sub_one_mul_dedekindZeta_nhdsGT K).eventually_ne hnz)).exists
  have hr' : 1 < (r:ℂ).re := hr
  have hnr : (r:ℂ) ≠ 1 := by
    intro h
    rw [h, Complex.one_re] at hr'
    exact lt_irrefl _ hr'
  apply hne
  rw [← D.euler_agreement _ hr', hz hnr, mul_zero]

theorem literal_holomorphic (d : LiteralDedekindValue) :
    DifferentiableOn ℂ d.val ({1}ᶜ : Set ℂ) := by
  obtain ⟨K, f, nf, D, he⟩ := d.property
  rw [← he]
  exact D.holomorphic

/-- All literal continuations, viewed as the L-values of trivial characters. -/
def trivialHeckeSector : StripLFamily where
  Object := LiteralDedekindValue
  value := fun d => d.val
  holomorphic := fun d => (literal_holomorphic d).mono fun _ hs => strip_avoids_pole hs
  nonzero := by
    intro d
    obtain ⟨K, f, nf, D, he⟩ := d.property
    let _ : Field K := f
    let _ : NumberField K := nf
    change ∃ s, InCriticalStrip s ∧ d.val s ≠ 0
    rw [← he]
    exact continuation_nonzero_on_strip D

theorem trivialSector_values : TrivialHeckeValues trivialHeckeSector := by
  intro K f nf h
  obtain ⟨D⟩ := h
  exact ⟨D.toLiteralValue, D.holomorphic, D.euler_agreement⟩

theorem trivialSector_cover :
    ZeroCover (dedekindMarked literalDedekindFamily) trivialHeckeSector.marked :=
  literalCoverOfTrivialValues trivialSector_values

theorem trivialSector_euler : HeckeEulerFactorizationSupply trivialHeckeSector := by
  intro L
  change LiteralDedekindValue at L
  obtain ⟨K, f, nf, D, he⟩ := L.property
  refine ⟨K, f, nf, ⟨⟨1, fun _ => L, ⟨0, rfl⟩, ?_⟩⟩⟩
  intro s hs
  rw [Fin.prod_univ_one]
  exact ((congrFun he s).symm.trans (D.euler_agreement s hs)).symm

def trivialSector_product :
    FiniteHeckeDedekindProduct literalDedekindFamily trivialHeckeSector :=
  productOfEuler trivialHeckeSector literal_holomorphic trivialSector_euler

theorem trivialSector_product_value (d : LiteralDedekindValue) :
    trivialSector_product.dedekindValue d = d.val := rfl

/-- The selected H-02 requires only the inclusion of these marked zeros.
The realization of trivial characters as objects of H is a stronger input. -/
theorem literalCover_iff_trivialSector (H : StripLFamily) :
    ZeroCover (dedekindMarked literalDedekindFamily) H.marked ↔
      ZeroCover trivialHeckeSector.marked H.marked := Iff.rfl

/-- H-03 with the exact literal reading reduces to a condition on only
those L which are not themselves a literal Dedekind value on the strip. -/
def ResidualProducts (H : StripLFamily) : Prop :=
  ∀ L : H.Object, (¬ ∃ d : LiteralDedekindValue,
      ∀ s, InCriticalStrip s → d.val s = H.value L s) →
    ∃ d : LiteralDedekindValue, ∃ n : ℕ, ∃ f : Fin n → H.Object,
      (∃ i, f i = L) ∧ ∀ s, InCriticalStrip s → d.val s = ∏ i, H.value (f i) s

theorem literalProduct_iff_residual (H : StripLFamily) :
    (∃ P : FiniteHeckeDedekindProduct literalDedekindFamily H,
        ∀ d : LiteralDedekindValue, P.dedekindValue d = d.val) ↔ ResidualProducts H := by
  constructor
  · intro h L _
    obtain ⟨P, hp⟩ := h
    refine ⟨P.extension L, P.count L, P.factor L, P.contains L, fun s hs => ?_⟩
    exact (congrFun (hp (P.extension L)) s).symm.trans (P.product_identity L s hs)
  · intro h
    have allL : ∀ L : H.Object, ∃ d : LiteralDedekindValue, ∃ n : ℕ,
        ∃ f : Fin n → H.Object,
          (∃ i, f i = L) ∧ ∀ s, InCriticalStrip s → d.val s = ∏ i, H.value (f i) s := by
      intro L
      by_cases hl : ∃ d : LiteralDedekindValue, ∀ s, InCriticalStrip s → d.val s = H.value L s
      · obtain ⟨d,hd⟩ := hl
        refine ⟨d, 1, fun _ => L, ⟨0, rfl⟩, fun s hs => ?_⟩
        rw [Fin.prod_univ_one]
        exact hd s hs
      · exact h L hl
    choose d n f hf using allL
    exact ⟨{
      extension := d
      dedekindValue := fun D => D.val
      count := n
      factor := f
      contains := fun L => (hf L).1
      product_identity := fun L => (hf L).2
      zero_readout := fun _ _ hs hz => ⟨hs, hz⟩
    }, fun _ => rfl⟩

/-- Only cofinally many odd matches are needed to remove a single character
product. Use the existing DAI Dirichlet-series uniqueness theorem. -/
theorem literal_of_odd_matches {K : Type} [Field K] [NumberField K]
    {D : ℂ → ℂ} (hd : CharacterProduct D)
    (he : ∃ᶠ j : ℕ in atTop, NumberField.dedekindZeta K (3+2*(j:ℂ)) = D (3+2*(j:ℂ))) :
    IsDedekindValue D := by
  have ha : ∀ s : ℂ, 1 < s.re → D s = NumberField.dedekindZeta K s := by
    intro s hs
    unfold NumberField.dedekindZeta at he ⊢
    exact (direct_series_of_sparse hd.data.1 he hs).LSeries_eq.symm
  let T : DedekindContinuation K := ⟨D, hd.data.2, ha⟩
  exact T.toLiteralValue.property

/-- An arithmetic supply stated solely on the odd sequence in the convergence
region. The product may be a different character product for every L. -/
def productOfOddMatches (H : StripLFamily)
    (odd : ∀ L : H.Object, ∃ n : ℕ, ∃ f : Fin n → H.Object,
      (∃ i, f i = L) ∧ CharacterProduct (fun s => ∏ i, H.value (f i) s) ∧
        ∃ (K : Type) (k : Field K) (nf : @NumberField K k),
          ∃ᶠ j : ℕ in atTop, @NumberField.dedekindZeta K k nf (3+2*(j:ℂ)) =
            ∏ i, H.value (f i) (3+2*(j:ℂ))) :
    FiniteHeckeDedekindProduct literalDedekindFamily H := by
  apply productOfLiteralFactors
  intro L
  obtain ⟨n,f,hf,hd,K,k,nf,he⟩ := odd L
  let _ : Field K := k
  let _ : NumberField K := nf
  exact ⟨n, f, hf, literal_of_odd_matches (K := K) hd he⟩

#print axioms continuation_nonzero_on_strip
#print axioms trivialHeckeSector
#print axioms trivialSector_cover
#print axioms trivialSector_euler
#print axioms trivialSector_product
#print axioms trivialSector_product_value
#print axioms literalCover_iff_trivialSector
#print axioms literalProduct_iff_residual
#print axioms literal_of_odd_matches
#print axioms productOfOddMatches

end Secondgen.Admission.OddURH

end
