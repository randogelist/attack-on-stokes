import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWXHeckeSamples
import Mathlib.NumberTheory.LSeries.Convolution
import Mathlib.Algebra.BigOperators.Fin

/-!
# WX-01 / BX-16. Shared standards for the first two selected covers

A single choice of coefficients for each normalized Hecke function is
used for both the Grand expansion and the Dedekind comparison. Only
fields already represented by a literal continuation need factor lists.
-/

set_option autoImplicit false
noncomputable section

namespace Secondgen.Admission.OddURH.WX01

open Filter LanglandsAssembly NumberField TheEndOfRH TheEndOfRH.RHAxioms
open LanglandsAssembly.PoissonLelongTopLevel
open scoped Topology

/-- Finite Dirichlet convolution, with the unit series for an empty list. -/
def productCoeffs : (n : ℕ) → (Fin n → ℕ → ℂ) → ℕ → ℂ
  | 0, _ => LSeries.delta
  | n + 1, b => LSeries.convolution (b 0) (productCoeffs n (fun i => b i.succ))

theorem product_series {n : ℕ} (b : Fin n → ℕ → ℂ) (V : Fin n → ℂ → ℂ)
    {s : ℂ} (h : ∀ i, LSeriesHasSum (b i) s (V i s)) :
    LSeriesHasSum (productCoeffs n b) s (∏ i, V i s) := by
  induction n with
  | zero =>
    rw [productCoeffs, Fin.prod_univ_zero]
    exact (hasSum_ite_eq (1 : ℕ) (1 : ℂ)).congr_fun (LSeries.term_delta s)
  | succ n ih =>
    rw [productCoeffs, Fin.prod_univ_succ]
    exact (h 0).convolution (ih (fun i => b i.succ) (fun i => V i.succ) (fun i => h i.succ))

def idealCounts (K : Type) [Field K] [NumberField K] (n : ℕ) : ℂ :=
  Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = n}

/-- One point suffices for BX-16. A divergent series is totalized to
zero, which would contradict the nonzero residue near one. -/
private theorem counts_anchor (K : Type) [Field K] [NumberField K] :
    ∃ z : ℂ, 1 < z.re ∧ LSeriesSummable (idealCounts K) z := by
  have hr : (dedekindZeta_residue K : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (dedekindZeta_residue_ne_zero K)
  have he : ∀ᶠ t : ℝ in 𝓝[>] (1 : ℝ), 1 < t := self_mem_nhdsWithin
  obtain ⟨t, ht, hn⟩ := (he.and
    ((tendsto_sub_one_mul_dedekindZeta_nhdsGT K).eventually_ne hr)).exists
  refine ⟨(t : ℂ), ht, ?_⟩
  by_contra hdiv
  exact (right_ne_zero_of_mul hn) (LSeries.eq_zero_of_not_LSeriesSummable _ _ hdiv)

variable {K : Type} [Field K] [NumberField K]

/-- Remove the finitely many possible boundary poles before continuing
in either direction. They need not occur at the same imaginary height. -/
private theorem product_right_iff_strip (D : DedekindContinuation K)
    {n : ℕ} (V : Fin n → ℂ → ℂ)
    (regular : ∀ i, ∃ p : ℂ, p.re = 1 ∧ DifferentiableOn ℂ (V i) ({p}ᶜ : Set ℂ)) :
    (∀ s : ℂ, 1 < s.re → D.value s = ∏ i, V i s) ↔
      ∀ s, InCriticalStrip s → D.value s = ∏ i, V i s := by
  choose p hp hV using regular
  let S := insert (1 : ℂ) (Set.range p)
  have hfin : S.Finite := (Set.finite_range p).insert _
  have ho : IsOpen Sᶜ := hfin.isClosed.isOpen_compl
  have hc : IsPreconnected Sᶜ :=
    (hfin.countable.isConnected_compl_of_one_lt_rank (by simp)).isPreconnected
  have mem (s : ℂ) (hs : s.re ≠ 1) : s ∈ Sᶜ := by
    intro he
    rcases Set.mem_insert_iff.mp he with h | ⟨i, h⟩
    · exact hs ((congrArg Complex.re h).trans Complex.one_re)
    · exact hs ((congrArg Complex.re h.symm).trans (hp i))
  have hd : DifferentiableOn ℂ D.value Sᶜ :=
    D.holomorphic.mono fun s hs h => hs (Set.mem_insert_iff.mpr (Or.inl h))
  let P (s : ℂ) := ∏ i, V i s
  have hP : DifferentiableOn ℂ P Sᶜ := by
    refine DifferentiableOn.fun_finsetProd fun i _ => (hV i).mono ?_
    intro s hs he
    change s = p i at he
    exact hs (Set.mem_insert_iff.mpr (Or.inr ⟨i, he.symm⟩))
  have propagate (a : ℂ) (ha : a ∈ Sᶜ) (he : D.value =ᶠ[𝓝 a] P) :
      Set.EqOn D.value P Sᶜ :=
    (hd.analyticOnNhd ho).eqOn_of_preconnected_of_eventuallyEq
      (hP.analyticOnNhd ho) hc ha he
  constructor
  · intro h s hs
    refine propagate 2 (mem _ (by norm_num)) ?_ (mem s hs.2.ne)
    have h2 : 1 < (2 : ℂ).re := by norm_num
    filter_upwards [(Complex.continuous_re.tendsto 2).eventually (Ioi_mem_nhds h2)] with w hw
    exact h w hw
  · intro h s hs
    have hm : InCriticalStrip ((1 : ℂ) / 2) := by norm_num [InCriticalStrip]
    refine propagate (1/2) (mem _ hm.2.ne) ?_ (mem s hs.ne')
    have hopen : IsOpen {w : ℂ | InCriticalStrip w} :=
      (isOpen_lt continuous_const Complex.continuous_re).inter
        (isOpen_lt Complex.continuous_re continuous_const)
    filter_upwards [hopen.mem_nhds hm] with w hw
    exact h w hw

/-- The ideal-count comparison is equivalent to the product identity on
the strip. No totalized Dedekind series is evaluated there. -/
theorem product_test_iff (D : DedekindContinuation K) {n : ℕ}
    (b : Fin n → ℕ → ℂ) (V : Fin n → ℂ → ℂ)
    (regular : ∀ i, ∃ p : ℂ, p.re = 1 ∧ DifferentiableOn ℂ (V i) ({p}ᶜ : Set ℂ))
    (series : ∀ i, ∀ s : ℂ, 1 < s.re → LSeriesHasSum (b i) s (V i s)) :
    FiniteSample.Passes (idealCounts K - productCoeffs n b) ↔
      ∀ s, InCriticalStrip s → D.value s = ∏ i, V i s := by
  obtain ⟨z, hz, ha⟩ := counts_anchor K
  have hprod (s : ℂ) (hs : 1 < s.re) :
      LSeriesHasSum (productCoeffs n b) s (∏ i, V i s) :=
    product_series b V (fun i => series i s hs)
  have hd := ha.sub (hprod z hz).LSeriesSummable
  rw [← product_right_iff_strip D V regular, FiniteSample.passes_iff hd]
  constructor
  · intro hn s hs
    have he : ∀ {m : ℕ}, m ≠ 0 → idealCounts K m = productCoeffs n b m :=
      fun {m} h => sub_eq_zero.mp (hn m h)
    exact (D.euler_agreement s hs).trans ((LSeries_congr he s).trans (hprod s hs).LSeries_eq)
  · intro h
    have ev : (fun t : ℝ => LSeries (idealCounts K - productCoeffs n b) (t : ℂ)) =ᶠ[atTop] 0 := by
      filter_upwards [eventually_gt_atTop z.re] with t ht
      have ht' : 1 < (t : ℂ).re := hz.trans ht
      have hs : LSeriesSummable (idealCounts K) (t : ℂ) := ha.of_re_le_re ht.le
      have he := (hs.LSeriesHasSum.sub (hprod _ ht')).LSeries_eq
      have hv : LSeries (idealCounts K) (t : ℂ) = ∏ i, V i t :=
        (D.euler_agreement _ ht').symm.trans (h _ ht')
      rwa [hv, sub_self] at he
    exact (LSeries_eventually_eq_zero_iff'.mp ev).resolve_right
      (hd.abscissaOfAbsConv_le.trans_lt (EReal.coe_lt_top _)).ne

/-- The selected Grand index and both sequences are fixed for each L
before any literal field, sample or zero is supplied. -/
structure SampledLifts (H : StripLFamily) (F : LanglandsFamily)
    (G : GlobalPLSIAdapter F.nontrivialZero) where
  datum : H.Object → F.Datum
  liftL : ∀ L, FiniteGammaLift (H.value L) (G.data (datum L))

namespace SampledLifts

variable {H : StripLFamily} {F : LanglandsFamily}
    {G : GlobalPLSIAdapter F.nontrivialZero} (S : SampledLifts H F G)

include S in
theorem gamma (L : H.Object) :
    ∃ g : F.Datum, Nonempty (GammaLift (H.value L) (G.data g)) :=
  ⟨S.datum L, ⟨(S.liftL L).toGammaLift⟩⟩

/-- An additional arithmetic hypothesis for WX-02. The convolution uses
the standard coefficients already fixed for the WX-01 tests. -/
def Products : Prop :=
  ∀ (K : Type) [Field K] [NumberField K], Nonempty (DedekindContinuation K) →
    ∃ n : ℕ, 0 < n ∧ ∃ L : Fin n → H.Object,
      FiniteSample.Passes (idealCounts K -
        productCoeffs n (fun i => (S.liftL (L i)).coeff))

theorem hecke_of_products (h : S.Products) :
    ZeroCover (dedekindMarked literalDedekindFamily) H.marked := by
  intro d s hz
  change LiteralDedekindValue at d
  change InCriticalStrip s ∧ d.val s = 0 at hz
  obtain ⟨K, f, nf, D, hd⟩ := d.property
  let _ : Field K := f
  let _ : NumberField K := nf
  obtain ⟨n, _, L, test⟩ := h K ⟨D⟩
  have he := (product_test_iff D (n := n) (fun i => (S.liftL (L i)).coeff)
    (fun i => (S.liftL (L i)).standard) (fun i => (S.liftL (L i)).regular)
    (fun i => (S.liftL (L i)).series)).mp test
  have hp : (∏ i, (S.liftL (L i)).standard s) = 0 :=
    (he s hz.1).symm.trans ((congrFun hd s).trans hz.2)
  obtain ⟨i, _, hi⟩ := Finset.prod_eq_zero_iff.mp hp
  obtain ⟨_, _, _, _, hm⟩ := (S.liftL (L i)).omissions
  refine ⟨L i, hz.1, ?_⟩
  rw [hm s hz.1, hi, zero_mul]

end SampledLifts

/-- Without a shared adapter, a single local expansion per L and the
one-way readout of its centered zeros suffice. -/
theorem selected_finite_local_cover
    (realize : ∀ L : selectedFamilies.hecke.Object,
      ∃ (g : selectedFamilies.grand.Datum) (D : PoissonLelong.Datum),
        Differentiable ℂ D.F ∧
        (∀ s, InCriticalStrip s → D.F (PoissonLelong.center s) = 0 →
          selectedFamilies.grand.nontrivialZero g s) ∧
        Nonempty (FiniteGammaLift (selectedFamilies.hecke.value L) D)) :
    ZeroCover selectedFamilies.hecke.marked (grandMarked selectedFamilies.grand) := by
  intro L s hz
  change InCriticalStrip s ∧ selectedFamilies.hecke.value L s = 0 at hz
  obtain ⟨g, D, hd, mark, ⟨M⟩⟩ := realize L
  obtain ⟨u, hu⟩ := M.toGammaLift.match_strip hd s hz.1
  exact ⟨g, mark s hz.1 (hu.trans (by rw [hz.2, mul_zero]))⟩

section Selected

variable (G : GlobalPLSIAdapter selectedFamilies.grand.nontrivialZero)
    (S : SampledLifts selectedFamilies.hecke selectedFamilies.grand G)

include G S

/-- WX-01 uses only the individual tests, independently of Products. -/
theorem selected_finite_cover :
    ZeroCover selectedFamilies.hecke.marked (grandMarked selectedFamilies.grand) :=
  selected_hecke_cover G S.gamma

theorem selected_finite_dedekind_cover (h : S.Products) :
    ZeroCover (dedekindMarked literalDedekindFamily) (grandMarked selectedFamilies.grand) :=
  (S.hecke_of_products h).trans (selected_finite_cover G S)

def selected_finite_providers (h : S.Products)
    (h3 : FiniteHeckeDedekindProduct literalDedekindFamily selectedFamilies.finiteHecke) :
    DownwardProviders selectedFamilies :=
  selected_providers G S.gamma (S.hecke_of_products h) h3

/-- The product tests supply h2 on the general Hecke family. The distinct
finite-Hecke product h3 and the four analytic inputs stay explicit. -/
theorem selected_finite_root {bG fG aG : selectedFamilies.grand.Datum → ℕ → ℝ}
    {bM fM aM : selectedFamilies.motivic.marked.Object → ℕ → ℝ}
    (h : S.Products)
    (h3 : FiniteHeckeDedekindProduct literalDedekindFamily selectedFamilies.finiteHecke)
    (h4 : ∀ g, AxisReadout (selectedFamilies.grand.nontrivialZero g) (bG g) (fG g) (aG g))
    (h5 : ∀ m, AxisReadout (selectedFamilies.motivic.marked.nontrivialZero m) (bM m) (fM m) (aM m))
    (h6 : ∀ g, ∀ J : ℕ, ∃ j ≥ J, bG g j * (fG g j - aG g j) ≤ 1)
    (h7 : ∀ m, ∀ J : ℕ, ∃ j ≥ J, bM m j * (fM m j - aM m j) ≤ 1) :
    UNIVERSAL_RH selectedUniversal :=
  selected_b_tier_root (selected_finite_cover G S) (S.hecke_of_products h) h3 h4 h5 h6 h7

end Selected

#print axioms product_series
#print axioms product_test_iff
#print axioms SampledLifts.gamma
#print axioms SampledLifts.hecke_of_products
#print axioms selected_finite_local_cover
#print axioms selected_finite_cover
#print axioms selected_finite_dedekind_cover
#print axioms selected_finite_providers
#print axioms selected_finite_root

end Secondgen.Admission.OddURH.WX01

end
