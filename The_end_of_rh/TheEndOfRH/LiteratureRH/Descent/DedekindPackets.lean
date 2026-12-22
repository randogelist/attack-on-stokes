import TheEndOfRH.LiteratureRH.Descent.DedekindCentral
import TheEndOfRH.LiteratureRH.Descent.DedekindGamma

/-! Concrete covered quotients. The signed test is imposed only at
zeros of a denominator factor on the critical line. All factors may
repeat and their two finite lists may vary with the point. -/
set_option autoImplicit false
noncomputable section
namespace TheEndOfRH.LiteratureRH.Descent.DedekindPackets
open LanglandsAssembly DedekindCentral DedekindEdge CanonicalProviders
open scoped Topology

variable {H : StripLFamily} {U : UniversalCompletedLFamily} {s : ℂ} {f : ℂ → ℂ}

structure ListData (H : StripLFamily) where
  n : ℕ
  L : Fin n → H.Object

def value (P : ListData H) (s : ℂ) : ℂ := ∏ i, H.value (P.L i) s

def orders (P : ListData H) (s : ℂ) : WithTop ℤ :=
  ∑ i, meromorphicOrderAt (H.value (P.L i)) s

theorem regular (L : H.Object) :
    AnalyticOnNhd ℂ (H.value L) {s | InCriticalStrip s} := by
  apply (H.holomorphic L).analyticOnNhd
  have h₀ : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const Complex.continuous_re
  have h₁ : IsOpen {z : ℂ | z.re < 1} := isOpen_lt Complex.continuous_re continuous_const
  exact h₀.inter h₁

theorem analytic (P : ListData H) (hs : InCriticalStrip s) : AnalyticAt ℂ (value P) s :=
  (Finset.analyticOnNhd_fun_prod (f := fun i => H.value (P.L i))
    Finset.univ (fun i _ => regular (H := H) (P.L i))) s hs

theorem count (P : ListData H) (hs : InCriticalStrip s) :
    meromorphicOrderAt (value P) s = orders P s := by
  exact meromorphicOrderAt_fun_prod (s := Finset.univ) (f := fun i => H.value (P.L i))
    (fun i _ => (regular (H := H) (P.L i) s hs).meromorphicAt)

structure Packet (H : StripLFamily) (f : ℂ → ℂ) (s : ℂ) where
  num : ListData H
  den : ListData H
  eqn : f =ᶠ[𝓝[≠] s] value num / value den

def localData (cov : ZeroCover H.marked U) (P : Packet H f s) (hs : InCriticalStrip s) :
    LocalQuotient U f s where
  num := value P.num
  den := value P.den
  top := analytic P.num hs
  bottom := analytic P.den hs
  agreement := P.eqn
  covered := by
    intro hz
    unfold value at hz
    obtain ⟨i, _, hi⟩ := Finset.prod_eq_zero_iff.mp hz
    exact cov (P.den.L i) s ⟨hs, hi⟩

theorem order_identity (P : Packet H f s) (hs : InCriticalStrip s) :
    meromorphicOrderAt f s = orders P.num s - orders P.den s := by
  rw [meromorphicOrderAt_congr P.eqn, meromorphicOrderAt_div
    (analytic P.num hs).meromorphicAt (analytic P.den hs).meromorphicAt,
    count P.num hs, count P.den hs]

abbrev Rows (H : StripLFamily) (f : ℂ → ℂ) :=
  ∀ s : ℂ, 1 / 2 ≤ s.re → s.re < 1 → Packet H f s

def Balance (R : Rows H f) : Prop :=
  ∀ (s : ℂ) (hl : 1 / 2 ≤ s.re) (hr : s.re < 1), s.re = 1 / 2 →
    (∃ i, H.value ((R s hl hr).den.L i) s = 0) →
      0 ≤ orders (R s hl hr).num s - orders (R s hl hr).den s

theorem balance_iff (cov : ZeroCover H.marked U) (hm : ∀ s, MeromorphicAt f s)
    (R : Rows H f) (hu : UNIVERSAL_RH U) : Balance R ↔ DedekindReflection.Half f := by
  constructor
  · intro hb s hl hr
    have hs : InCriticalStrip s := ⟨by linarith, hr⟩
    refine (DedekindCentral.test (localData cov (R s hl hr) hs) (hm s) hu).mpr ?_
    intro hd he
    change ∏ i, H.value ((R s hl hr).den.L i) s = 0 at hd
    obtain ⟨i, _, hi⟩ := Finset.prod_eq_zero_iff.mp hd
    apply (visits_iff (hm s)).mpr
    rw [order_identity (R s hl hr) hs]
    exact hb s hl hr he ⟨i, hi⟩
  · intro hh s hl hr _ _
    rw [← order_identity (R s hl hr) ⟨by linarith, hr⟩]
    exact hh s hl hr

variable {K : Type} [Field K] [NumberField K]

theorem field (e : Agrees K f) (hm : ∀ s, MeromorphicAt f s)
    (eq : DedekindGamma.Equation K f) (F : RHFamilyData) (cov : ZeroCover H.marked (root F))
    (R : Rows H f) (hb : Balance R) (hu : UNIVERSAL_RH (root F)) : DedekindFieldRH K :=
  (ProviderRH03.field_iff F hu).mpr
    ⟨DedekindGamma.continuation e hm eq ((balance_iff cov hm R hu).mp hb)⟩

theorem finite (e : Agrees K f) (hm : ∀ s, MeromorphicAt f s)
    (eq : DedekindGamma.Equation K f) (F : RHFamilyData)
    (R : Rows F.finiteHecke f) (hb : Balance R) (hu : UNIVERSAL_RH (root F)) :
    DedekindFieldRH K :=
  field e hm eq F (canonicalFiniteHeckeCover literalDirichletFamily F) R hb hu

#print axioms order_identity
#print axioms balance_iff
#print axioms field
#print axioms finite
end TheEndOfRH.LiteratureRH.Descent.DedekindPackets
