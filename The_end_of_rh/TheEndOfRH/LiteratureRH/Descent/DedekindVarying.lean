import TheEndOfRH.LiteratureRH.Descent.DedekindPackets

/-! A single quotient germ of a genuine meromorphic Dedekind representative
forces a nonconstant factor. No nonempty list, central balance or URH is
assumed for this extraction. -/
set_option autoImplicit false
noncomputable section
namespace TheEndOfRH.LiteratureRH.Descent.DedekindVarying
open LanglandsAssembly Filter DedekindPackets DedekindEdge TheEndOfRH.RHAxioms
open scoped Topology

variable {K : Type} [Field K] [NumberField K] {f : ℂ → ℂ}
    {H : StripLFamily} {s : ℂ}

def ConstantNear (s : ℂ) (v : ℂ → ℂ) : Prop :=
  ∃ c : ℂ, ∀ᶠ z in 𝓝[≠] s, v z = c

theorem varies (e : Agrees K f) (hm : ∀ z, MeromorphicAt f z) (s : ℂ) :
    ¬ ConstantNear s f := by
  rintro ⟨c, hc⟩
  let g : ℂ → ℂ := fun z => f z - c
  have hg : MeromorphicOn g Set.univ := fun z _ => (hm z).sub (MeromorphicAt.const c z)
  have ho : meromorphicOrderAt g 1 ≠ ⊤ := by
    intro ht
    have he : f =ᶠ[𝓝[≠] (1 : ℂ)] (fun _ => c) := by
      filter_upwards [meromorphicOrderAt_eq_top_iff.mp ht] with z hz
      exact sub_eq_zero.mp hz
    have hn : 0 ≤ meromorphicOrderAt f 1 := by
      rw [meromorphicOrderAt_congr he]
      exact analyticAt_const.meromorphicOrderAt_nonneg
    rw [DedekindReflection.order_one e (hm 1)] at hn
    have hlt : ((-1 : ℤ) : WithTop ℤ) < ((0 : ℤ) : WithTop ℤ) :=
      WithTop.coe_lt_coe.mpr (by decide)
    exact hlt.not_ge hn
  apply hg.meromorphicOrderAt_ne_top_of_isPreconnected isPreconnected_univ
    (Set.mem_univ 1) (Set.mem_univ s) ho
  exact meromorphicOrderAt_eq_top_iff.mpr (hc.mono fun _ hz => sub_eq_zero.mpr hz)

theorem constant_product (P : ListData H)
    (h : ∀ i, ConstantNear s (H.value (P.L i))) : ConstantNear s (value P) := by
  unfold ConstantNear at h
  choose c hc using h
  refine ⟨∏ i, c i, ?_⟩
  filter_upwards [eventually_all.mpr hc] with z hz
  exact Finset.prod_congr rfl fun i _ => hz i

def Occurs (P : Packet H f s) (L : H.Object) : Prop :=
  (∃ i, P.num.L i = L) ∨ ∃ i, P.den.L i = L

theorem extract (e : Agrees K f) (hm : ∀ z, MeromorphicAt f z) (P : Packet H f s) :
    ∃ L, Occurs P L ∧ ¬ ConstantNear s (H.value L) := by
  by_contra! h
  obtain ⟨a, ha⟩ := constant_product (s := s) P.num (fun i => h _ (.inl ⟨i, rfl⟩))
  obtain ⟨b, hb⟩ := constant_product (s := s) P.den (fun i => h _ (.inr ⟨i, rfl⟩))
  apply varies e hm s
  refine ⟨a / b, ?_⟩
  filter_upwards [ha, hb, P.eqn] with z hz hw he
  exact he.trans (congrArg₂ (· / ·) hz hw)

theorem selected_finite (e : Agrees K f) (hm : ∀ z, MeromorphicAt f z)
    (P : Packet selectedFamilies.finiteHecke f s) (hu : UNIVERSAL_RH selectedUniversal) :
    CX_RH06 selectedFamilies.finiteHecke := by
  obtain ⟨L, _, _⟩ := extract e hm P
  exact (CanonicalProviders.selected_reductions hu).2.1.mpr ⟨L⟩

theorem selected_general (e : Agrees K f) (hm : ∀ z, MeromorphicAt f z)
    (P : Packet selectedFamilies.hecke f s)
    (lift : ∀ L, Occurs P L → ¬ ConstantNear s (selectedFamilies.hecke.value L) →
      Nonempty selectedFamilies.grand.Datum)
    (hu : UNIVERSAL_RH selectedUniversal) :
    CX_RH10 selectedFamilies.hecke ∧ CX_RH18 selectedFamilies.grand := by
  obtain ⟨L, hL, hv⟩ := extract e hm P
  have hr := CanonicalProviders.selected_reductions hu
  exact ⟨hr.2.2.1.mpr ⟨L⟩, hr.2.2.2.mpr (lift L hL hv)⟩

theorem zeta_meromorphic (z : ℂ) : MeromorphicAt riemannZeta z := by
  by_cases hz : z = 1
  · subst z
    have hc := (differentiable_completedZeta₀.analyticAt (1 : ℂ)).meromorphicAt
    have hi := (Complex.differentiable_Gammaℝ_inv.analyticAt (1 : ℂ)).meromorphicAt
    have hid := MeromorphicAt.id (1 : ℂ)
    have h1 := MeromorphicAt.const (1 : ℂ) (1 : ℂ)
    refine (((hc.sub (h1.div hid)).sub (h1.div (h1.sub hid))).mul hi).congr ?_
    filter_upwards [eventually_nhdsWithin_of_eventually_nhds
      (eventually_ne_nhds (one_ne_zero : (1 : ℂ) ≠ 0))] with s hs
    change (completedRiemannZeta₀ s - 1 / s - 1 / (1 - s)) * (Complex.Gammaℝ s)⁻¹ = riemannZeta s
    rw [riemannZeta_eq_completedRiemannZeta₀ hs, Complex.Gammaℝ_def]
    exact (div_eq_mul_inv _ _).symm
  exact (analyticOn_riemannZeta z hz).meromorphicAt

theorem zeta_agrees : Agrees ℚ riemannZeta :=
  fun s hs => (DedekindDegreeOne.euler (K := ℚ) (by simp) s hs).symm

theorem rational (P : Packet H riemannZeta s) :
    ∃ L, Occurs P L ∧ ¬ ConstantNear s (H.value L) :=
  extract zeta_agrees zeta_meromorphic P

#print axioms rational
#print axioms varies
#print axioms extract
#print axioms selected_finite
#print axioms selected_general
end TheEndOfRH.LiteratureRH.Descent.DedekindVarying
