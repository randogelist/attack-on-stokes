import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWXGrandCompleted
import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWXDedekindClassEndpoints
import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWX03RationalCheck
import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWX05Orders
import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWX06PrefixImage
import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWX06Normalization
import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWX06Shift
import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWX06AbelLimit
import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWX06Unit
import Mathlib.NumberTheory.LSeries.Deriv

/-!
Selected URH realization. Static candidate for the OZDI_asym lake.
The arithmetic realizations and the one-sided estimate remain hypotheses.
The direct route only needs the selected completed functions. A separate
adapter retains the registered residual-image route.
-/

set_option autoImplicit false
noncomputable section

namespace Secondgen.Admission.OddURH.SelectedRealization

open Filter LanglandsAssembly TheEndOfRH TheEndOfRH.RHAxioms
open LanglandsAssembly.PoissonLelongTopLevel
open LanglandsAssembly.GrandRHArithmeticSkeleton LanglandsAssembly.GrandRHNativeAnalyticClosure
open LanglandsAssembly.GrandRHCayleyGeometry LanglandsAssembly.GrandRHTaylorObstruction
open LanglandsAssembly.GrandRHPoleRegularization
open scoped Topology
open WX06

/-! Initial absolute convergence for the true Euler logarithm and the polar row. -/

variable {Z : ℂ → Prop}

theorem log_row (a : GrandReadout.Completed Z) {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable (LSeries.logMul a.coeff) s :=
  LSeriesSummable_logMul_of_lt_re (a.abscissa hs)

open WX06.PoleList in
private theorem summable_delta (s : ℂ) : LSeriesSummable LSeries.delta s := by
  have h : HasSum (LSeries.term LSeries.delta s)
      (∑ n ∈ ({1} : Finset ℕ), LSeries.term LSeries.delta s n) := by
    refine hasSum_sum_of_ne_finset_zero ?_
    intro n hn
    simp only [Finset.mem_singleton] at hn
    rw [LSeries.term_delta, if_neg hn]
  exact h.summable

open WX06.PoleList in
private theorem summable_pole {β s : ℂ} (hb : β.re ≤ 1) (hs : 1 < s.re) :
    LSeriesSummable (poleRow β) s := by
  have h : 1 < (s+1-β).re := by
    rw [Complex.sub_re, Complex.add_re, Complex.one_re]
    linarith
  have hp : LSeriesSummable (powerRow β) s := by
    rw [LSeriesSummable, powerRow_term]
    exact zetaUnit_summable h
  exact hp.sub (summable_delta s)

theorem row_summable (B : PoleList) {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable B.row s := by
  have ht : ∀ i ∈ (Finset.univ : Finset (Fin B.size)),
      LSeriesSummable (PoleList.poleRow (B.loc i)) s :=
    fun i _ => summable_pole (B.bound i) hs
  exact LSeriesSummable.sum (f := fun i => PoleList.poleRow (B.loc i)) ht

def cumulative (v : ℕ → ℂ) (n : ℕ) : ℂ :=
  ∑ k ∈ Finset.range (n+1), if k = 0 then 0 else v k

theorem partial_zero (v : ℕ → ℂ) : cumulative v 0 = 0 := by simp [cumulative]

theorem partial_step (v : ℕ → ℂ) (n : ℕ) : cumulative v (n+1) - cumulative v n = v (n+1) := by
  simp [cumulative, Finset.sum_range_succ]

private theorem partial_abscissa {v : ℕ → ℂ} {x : ℝ} (hx : 0 < x)
    (h : LSeriesSummable v x) :
    LSeries.abscissaOfAbsConv (cumulative v) ≤ ((x+1 : ℝ) : EReal) := by
  let u := fun k => ‖LSeries.term v x k‖
  have hu : Summable u := (show Summable (LSeries.term v x) from h).norm
  have hb : ∃ C : ℝ, ∀ n : ℕ, n ≠ 0 → ‖cumulative v n‖ ≤ C * (n:ℝ)^x := by
    refine ⟨∑' k, u k, ?_⟩
    intro n _
    have hterm (k : ℕ) (hk : k ∈ Finset.range (n+1)) :
        ‖if k = 0 then (0:ℂ) else v k‖ ≤ u k * (n:ℝ)^x := by
      by_cases hz : k = 0
      · simp [hz, u]
      rw [if_neg hz]
      have hp : (0:ℝ) < k := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hz)
      have hkn : (k : ℝ) ≤ n := by exact_mod_cast Nat.le_of_lt_succ (Finset.mem_range.mp hk)
      calc
        ‖v k‖ = u k * (k:ℝ)^x := by
          dsimp only [u]
          rw [LSeries.norm_term_eq, if_neg hz, Complex.ofReal_re,
            div_mul_cancel₀ _ (Real.rpow_pos_of_pos hp x).ne']
        _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hp.le hkn hx.le) (norm_nonneg _)
    unfold cumulative
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum hterm).trans ?_)
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right
      (hu.sum_le_tsum _ (fun k _ => norm_nonneg _)) (by positivity)
  simpa only [EReal.coe_add, EReal.coe_one] using
    LSeries.abscissaOfAbsConv_le_of_le_const_mul_rpow hb

private theorem abel_initial {E v : ℕ → ℂ} {s : ℂ} (h0 : E 0 = 0)
    (hd : ∀ n : ℕ, E (n+1) - E n = v (n+1))
    (h : LSeries.abscissaOfAbsConv E ≤ ((5/2 : ℝ) : EReal))
    (hs : 5/2 < s.re) (hv : LSeriesSummable v s) :
    abelTransform E s = LSeries v s := by
  have ha := (abel_at h0 h (t := s) (by linarith) (by linarith)).1
  have he : Summable (LSeries.term E s) :=
    LSeriesSummable_of_abscissaOfAbsConv_lt_re (f := E) (s := s)
      (h.trans_lt (EReal.coe_lt_coe_iff.mpr hs))
  have hleft : Tendsto (fun N : ℕ =>
      (∑ n ∈ Finset.range N, abelTerm E n s) + LSeries.term E s N)
      atTop (𝓝 (abelTransform E s + 0)) :=
    ha.hasSum.tendsto_sum_nat.add he.tendsto_atTop_zero
  rw [add_zero] at hleft
  simp_rw [abelTransform_finite h0 hd s] at hleft
  have hsum : Summable (LSeries.term v s) := hv
  have hright : Tendsto (fun N : ℕ => ∑ n ∈ Finset.range (N+1), LSeries.term v s n)
      atTop (𝓝 (LSeries v s)) :=
    hsum.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
  exact tendsto_nhds_unique hleft hright

/-- The finite list records the polar divisor on the right half-plane.
Only the factor germ at three must equal the product. -/
structure Polar (a : GrandReadout.Completed Z) where
  B : PoleList
  U : ℂ → ℂ
  analytic : AnalyticOnNhd ℂ U {s : ℂ | 1/2 < s.re}
  nz : ∀ s : ℂ, 1/2 < s.re → U s ≠ 0
  germ : a.factor =ᶠ[𝓝 (3:ℂ)] U * B.factor

namespace Polar

variable {a : GrandReadout.Completed Z} (p : Polar a)

def error : ℕ → ℂ := cumulative (LSeries.logMul a.coeff - p.B.row)

theorem abscissa : LSeries.abscissaOfAbsConv p.error ≤ ((5/2 : ℝ) : EReal) := by
  have hs : 1 < (((3/2 : ℝ) : ℂ)).re := by norm_num
  have h := partial_abscissa (by norm_num : (0:ℝ) < 3/2)
    ((log_row a hs).sub (row_summable p.B hs))
  rw [show (3:ℝ)/2 + 1 = 5/2 by norm_num] at h
  exact h

theorem decompose {s : ℂ} (hs : 5/2 < s.re) :
    LSeries (LSeries.logMul a.coeff) s =
      p.B.polar s + p.B.regular s + (s * LSeries p.error (s+1) + shiftTail p.error s) := by
  have hv := log_row a (show 1 < s.re by linarith)
  obtain ⟨hb, hbe⟩ := p.B.row_series (s := s) (by linarith)
  have he := abel_initial (E := p.error) (v := LSeries.logMul a.coeff - p.B.row)
    (partial_zero _) (partial_step _) p.abscissa hs (hv.sub hb)
  rw [abel_shift (u := p.error) (partial_zero _) p.abscissa (t := s) (by linarith)
    (by linarith), LSeries_sub hv hb, hbe] at he
  exact (sub_eq_iff_eq_add.mp he.symm).trans (add_comm _ _)

def correction (w : ℂ) : ℂ :=
  let s := primeCayley w
  deriv primeCayley w * (deriv p.U s / p.U s - p.B.regular s - shiftTail p.error s)

theorem correction_analytic : AnalyticOnNhd ℂ p.correction (Metric.ball 0 1) := by
  intro w hw
  have hc := analytic_cayley_disk w hw
  have hr := primeCayley_right (w := w)
    (by simpa only [Metric.mem_ball, dist_zero_right] using hw)
  have ht := (shift_at (u := p.error) (partial_zero _) p.abscissa (t := primeCayley w)
    (by linarith) (by linarith)).2
  have hu := (p.analytic.deriv _ hr).div (p.analytic _ hr) (p.nz _ hr)
  have hb := p.B.regular_analytic (primeCayley w) (Set.mem_univ _)
  exact (analytic_cayley_disk.deriv w hw).mul
    (((hu.comp hc).sub (hb.comp hc)).sub (ht.comp hc))

/-- Differentiate the product germ before estimating the centered primes. -/
theorem derivative :
    ∀ᶠ s : ℂ in 𝓝 3, deriv a.value s =
      a.value s * (deriv p.U s / p.U s - p.B.regular s - shiftTail p.error s -
        s * LSeries p.error (s+1)) := by
  have near : ∀ᶠ s : ℂ in 𝓝 3, 5/2 < s.re :=
    (Complex.continuous_re.tendsto 3).eventually
      (Ioi_mem_nhds (show (5:ℝ)/2 < (3:ℂ).re by norm_num))
  have hg : a.value =ᶠ[𝓝 (3:ℂ)]
      (p.U * p.B.factor) * (fun z => Complex.exp (LSeries a.coeff z)) := by
    filter_upwards [near, p.germ] with s hs hq
    simp only [a.right (by linarith : 1 < s.re), hq, Pi.mul_apply]
  filter_upwards [near, hg.eventuallyEq_nhds] with s hs he
  have h1 : 1 < s.re := by linarith
  have h2 : 1/2 < s.re := by linarith
  have hu := (p.analytic s h2).differentiableAt.hasDerivAt
  have hb := p.B.factor_hasDerivAt h1
  have hl := (LSeries_hasDerivAt (a.abscissa h1)).cexp
  have hd := ((hu.mul hb).mul hl).congr_of_eventuallyEq he
  rw [hd.deriv, he.eq_of_nhds, p.decompose hs]
  simp only [Pi.mul_apply]
  field_simp [p.nz s h2]
  ring

theorem mellin : MellinMatch (a.value ∘ primeCayley) p.error := by
  refine ⟨p.correction, p.correction_analytic, ?_⟩
  filter_upwards [cayley_tendsto_three.eventually p.derivative,
    Metric.ball_mem_nhds (0:ℂ) one_pos] with w he hw
  have hd := (a.entire (primeCayley w)).hasDerivAt.comp w
    (analytic_cayley_disk w hw).differentiableAt.hasDerivAt
  rw [hd.deriv, he]
  simp only [Pi.mul_apply, Function.comp_apply, mellinSlope, sampledMellin, correction]
  ring

end Polar

theorem analytic_disk (a : GrandReadout.Completed Z) :
    AnalyticOnNhd ℂ (a.value ∘ primeCayley) (Metric.ball 0 1) := by
  intro w hw
  exact (a.entire.analyticAt _).comp (f := primeCayley) (analytic_cayley_disk w hw)

theorem Polar.disk {a : GrandReadout.Completed Z} (p : Polar a)
    (hw : WeightedLower p.error) : ∀ w : ℂ, ‖w‖ < 1 → (a.value ∘ primeCayley) w ≠ 0 := by
  have h0 : (a.value ∘ primeCayley) 0 ≠ 0 := by
    simpa [Function.comp_apply, primeCayley] using a.at_three
  exact p.mellin.nonzero_of_minus_abscissa hw.minus_abscissa (analytic_disk a) h0

theorem Polar.line {a : GrandReadout.Completed Z} (p : Polar a)
    (hw : WeightedLower p.error) : ∀ s, Z s → s.re = (1:ℝ)/2 := by
  apply (a.completion.fe.reflectLeft a.completion.marks).iff_no_right.mpr
  intro s hs hr
  apply p.disk hw (inversePrimeCayley s) (inversePrimeCayley_norm_lt_one s hr)
  rw [Function.comp_apply, primeCayley_inverse s hr]
  exact (a.marks s).mp hs

/-! Fixed labels and fixed completed functions for the actual selected families. -/

abbrev Grand := selectedFamilies.grand.Datum
abbrev Label := selectedFamilies.hecke.Object
abbrev Completions := ∀ g : Grand, GrandReadout.Completed (selectedFamilies.grand.nontrivialZero g)

theorem reflection (A : Completions) :
    ∀ g, ReflectLeft (selectedFamilies.grand.nontrivialZero g) :=
  fun g => (A g).completion.fe.reflectLeft (A g).completion.marks

structure Lift (A : Completions) (L : Label) where
  row : WX02.ClassTest.Row selectedFamilies.hecke
  label : row.label = L
  g : Grand
  U : ℂ → ℂ
  B : ℂ → ℂ
  unitEntire : Differentiable ℂ U
  clearEntire : Differentiable ℂ B
  unit : ∀ s : ℂ, 0 < s.re → U s ≠ 0
  clear : ∀ s : ℂ, 1 < s.re → U s * (A g).factor s = B s
  series : ∀ s : ℂ, 1 < s.re → (A g).finitePart s = row.standard s

variable {A : Completions} {L : Label}

namespace Lift

variable (r : Lift A L)

def T (s : ℂ) := r.U s * (A r.g).value s

theorem entire : Differentiable ℂ r.T := r.unitEntire.mul (A r.g).entire

theorem right (s : ℂ) (hs : 1 < s.re) : r.T s = r.B s * r.row.standard s := by
  unfold T
  rw [(A r.g).product s hs, ← mul_assoc, r.clear s hs, r.series s hs]

theorem strip (s : ℂ) (hs : InCriticalStrip s) : r.T s = r.B s * r.row.standard s := by
  obtain ⟨p, hp, hol⟩ := r.row.regular
  have hc : IsPreconnected ({p}ᶜ : Set ℂ) :=
    (isConnected_compl_singleton_of_one_lt_rank (by simp) p).isPreconnected
  have ht : AnalyticOnNhd ℂ r.T ({p}ᶜ : Set ℂ) :=
    r.entire.differentiableOn.analyticOnNhd isOpen_compl_singleton
  have hb : AnalyticOnNhd ℂ (fun u => r.B u * r.row.standard u) ({p}ᶜ : Set ℂ) :=
    (r.clearEntire.differentiableOn.mul hol).analyticOnNhd isOpen_compl_singleton
  have h2 : 1 < (2:ℂ).re := by norm_num
  have hne : (2:ℂ) ≠ p := by
    intro e
    rw [e, hp] at h2
    exact (lt_irrefl _ h2)
  have heq : Set.EqOn r.T (fun u => r.B u * r.row.standard u) ({p}ᶜ : Set ℂ) := by
    refine ht.eqOn_of_preconnected_of_eventuallyEq hb hc hne ?_
    filter_upwards [(Complex.continuous_re.tendsto (2:ℂ)).eventually (Ioi_mem_nhds h2)]
      with u hu
    exact r.right u hu
  exact heq (show s ≠ p from fun e => hs.2.ne ((congrArg Complex.re e).trans hp))

def boundary : WX02.ClassTest.Boundary r.row.standard where
  T := r.T
  B := r.B
  cont := r.entire.continuous.continuousAt
  diff := r.clearEntire 1
  right := r.right
  strip := r.strip

theorem counts {K : Type} [Field K] [NumberField K]
    (hn : WX02.ClassTest.NoOne) (ha : WX02.ClassTest.Approx K r.row.coeff) :
    WX02.ClassTest.Same r.row.coeff (WX01.idealCounts K) ↔ r.B 1 = 0 := by
  have ht : r.boundary.T 1 ≠ 0 := by
    change r.U 1 * (A r.g).value 1 ≠ 0
    exact mul_ne_zero (r.unit 1 (by norm_num)) (fun hz => hn r.g (((A r.g).marks 1).mpr hz))
  rw [← WX02.ClassTest.approx_iff K _]
  exact ⟨fun h => (r.row.pass_iff_zero r.boundary ht ha).mp h.2,
    fun h => ⟨ha, (r.row.pass_iff_zero r.boundary ht ha).mpr h⟩⟩

end Lift

abbrev Lifts (A : Completions) := ∀ L : Label, Lift A L

theorem hecke (r : Lifts A) :
    ZeroCover selectedFamilies.hecke.marked (grandMarked selectedFamilies.grand) := by
  intro L s hs
  change InCriticalStrip s ∧ selectedFamilies.hecke.value L s = 0 at hs
  obtain ⟨v, hv⟩ := (r L).row.omissions.recover hs.1
  rw [(r L).label, hs.2, mul_zero] at hv
  refine ⟨(r L).g, ((A (r L).g).marks s).mpr ?_⟩
  have h := (r L).strip s hs.1
  rw [hv, mul_zero] at h
  unfold Lift.T at h
  exact (mul_eq_zero.mp h).resolve_left ((r L).unit s hs.1.1)

def Rows (r : Lifts A) : Prop :=
  ∀ (K : Type) [Field K] [NumberField K], Nonempty (DedekindContinuation K) →
    ∃ L, WX02.ClassTest.Approx K (r L).row.coeff ∧ (r L).B 1 = 0

theorem dedekind (r : Lifts A) (rows : Rows r) (hn : WX02.ClassTest.NoOne) :
    ZeroCover (dedekindMarked literalDedekindFamily) selectedFamilies.hecke.marked := by
  apply WX02.ClassTest.selected_class_h2
  intro K f nf hK
  obtain ⟨L, ha, hb⟩ := rows K hK
  exact ⟨(r L).row, (WX02.ClassTest.checked_iff K _).mpr (((r L).counts hn ha).mpr hb)⟩

/-- Exact positive coefficients bypass the boundary test. -/
def IdealRows (r : Lifts A) : Prop :=
  ∀ (K : Type) [Field K] [NumberField K], Nonempty (DedekindContinuation K) →
    ∃ L, WX02.ClassTest.Same (r L).row.coeff (WX01.idealCounts K)

theorem dedekind_exact (r : Lifts A) (h : IdealRows r) :
    ZeroCover (dedekindMarked literalDedekindFamily) selectedFamilies.hecke.marked := by
  apply WX02.ClassTest.selected_class_h2
  intro K f nf hK
  obtain ⟨L, hl⟩ := h K hK
  exact ⟨(r L).row, (WX02.ClassTest.checked_iff K _).mpr hl⟩

/-- Full selected target using the pointwise finite-Hecke route. -/
theorem full_of_line (r : Lifts A) (rows : Rows r)
    (hg : GRAND_RH selectedFamilies.grand)
    (hz : WX03.OtherZeros selectedFamilies.finiteHecke)
    (orders : ∀ m, WX05.OrderCase m) : UNIVERSAL_RH selectedUniversal := by
  have hn : WX02.ClassTest.NoOne := by
    intro g h
    have e := hg g 1 h
    norm_num at e
  have h1 := hecke r
  have h2 := dedekind r rows hn
  have hh := GRAND_TO_GENERAL_HECKE selectedFamilies.grand selectedFamilies.hecke h1 hg
  have hd := GENERAL_HECKE_TO_REPRESENTED_DEDEKIND selectedFamilies.hecke
    literalDedekindFamily h2 hh
  refine (WX03.selected_iff_other_zeros h1 h2 hz).mpr ⟨hg, ?_⟩
  intro m
  obtain ⟨D, hm⟩ := orders m
  have force (s : ℂ) (hs : selectedFamilies.motivic.marked.nontrivialZero m s)
      (hsig : D.signed s ≠ 0) : s.re = (1:ℝ)/2 :=
    hd D.K s (D.detected hs.1 hsig)
  rcases hm with ⟨right, refl⟩ | off
  · apply refl.iff_no_right.mpr
    intro s hs hr
    exact hr.ne (force s hs (right s hs hr)).symm
  · intro s hs
    by_contra hn'
    exact hn' (force s hs (off s hs hn'))

/-- Direct realization. The one-sided arithmetic test is required on every
selected Grand datum. No auxiliary automorphic model is needed. -/
theorem full_direct (r : Lifts A) (rows : Rows r)
    (test : ∀ g, ∃ p : Polar (A g), WeightedLower p.error)
    (hz : WX03.OtherZeros selectedFamilies.finiteHecke)
    (orders : ∀ m, WX05.OrderCase m) : UNIVERSAL_RH selectedUniversal := by
  refine full_of_line r rows ?_ hz orders
  intro g
  obtain ⟨p, hw⟩ := test g
  exact p.line hw

/-- Continue the equality of the two clearing factors from the germ at three. -/
theorem Lift.root_iff (r : Lift A L) (p : Polar (A r.g)) :
    r.B 1 = 0 ↔ ∃ i, p.B.loc i = 1 := by
  let Ω := {s : ℂ | 1/2 < s.re}
  have hf : AnalyticOnNhd ℂ p.B.factor Ω := by
    unfold PoleList.factor
    refine Finset.analyticOnNhd_fun_prod (f := fun i s => s - p.B.loc i)
      Finset.univ ?_
    intro i _ z _
    exact analyticAt_id.sub analyticAt_const
  have ht : AnalyticOnNhd ℂ (fun s => r.U s * (p.U s * p.B.factor s)) Ω :=
    fun s hs => (r.unitEntire.analyticAt s).mul ((p.analytic s hs).mul (hf s hs))
  have hb : AnalyticOnNhd ℂ r.B Ω := fun s _ => r.clearEntire.analyticAt s
  have hm : (3:ℂ) ∈ Ω := by norm_num [Ω]
  have he : Set.EqOn r.B (fun s => r.U s * (p.U s * p.B.factor s)) Ω := by
    refine hb.eqOn_of_preconnected_of_eventuallyEq ht
      (convex_halfSpace_re_gt (1/2)).isPreconnected hm ?_
    have h3 : 1 < (3:ℂ).re := by norm_num
    filter_upwards [p.germ, (Complex.continuous_re.tendsto 3).eventually
      (Ioi_mem_nhds h3)] with s hq hs
    rw [← r.clear s hs, hq, Pi.mul_apply]
  have h1 : (1:ℂ) ∈ Ω := by norm_num [Ω]
  have hr : r.U 1 ≠ 0 := r.unit 1 (by norm_num)
  have hp := p.nz 1 h1
  rw [he h1, mul_eq_zero, or_iff_right hr, mul_eq_zero, or_iff_right hp]
  unfold PoleList.factor
  constructor
  · intro h
    obtain ⟨i, _, hi⟩ := Finset.prod_eq_zero_iff.mp h
    exact ⟨i, (sub_eq_zero.mp hi).symm⟩
  · rintro ⟨i, hi⟩
    exact Finset.prod_eq_zero_iff.mpr ⟨i, Finset.mem_univ _, sub_eq_zero.mpr hi.symm⟩

theorem Lift.counts_iff_pole (r : Lift A L) (p : Polar (A r.g))
    {K : Type} [Field K] [NumberField K]
    (hn : WX02.ClassTest.NoOne) (ha : WX02.ClassTest.Approx K r.row.coeff) :
    WX02.ClassTest.Same r.row.coeff (WX01.idealCounts K) ↔ ∃ i, p.B.loc i = 1 :=
  (r.counts hn ha).trans (r.root_iff p)

/-- One pole list per Grand object, shared between field recognition and cancellation. -/
def FieldRows (r : Lifts A) (p : ∀ g, Polar (A g)) : Prop :=
  ∀ (K : Type) [Field K] [NumberField K], Nonempty (DedekindContinuation K) →
    ∃ L, WX02.ClassTest.Approx K (r L).row.coeff ∧ ∃ i, (p (r L).g).B.loc i = 1

theorem rows_of_poles (r : Lifts A) (p : ∀ g, Polar (A g)) (h : FieldRows r p) :
    Rows r := by
  intro K f nf hK
  obtain ⟨L, ha, hp⟩ := h K hK
  exact ⟨L, ha, ((r L).root_iff (p (r L).g)).mpr hp⟩

theorem fields_iff_ideal (r : Lifts A) (p : ∀ g, Polar (A g))
    (hn : WX02.ClassTest.NoOne) : FieldRows r p ↔ IdealRows r := by
  constructor
  · intro h K f nf hK
    obtain ⟨L, ha, hp⟩ := h K hK
    exact ⟨L, ((r L).counts_iff_pole (p (r L).g) hn ha).mpr hp⟩
  · intro h K f nf hK
    obtain ⟨L, hl⟩ := h K hK
    have ha := ((WX02.ClassTest.approx_iff K _).mpr hl).1
    exact ⟨L, ha, ((r L).counts_iff_pole (p (r L).g) hn ha).mp hl⟩

theorem full_shared_poles (r : Lifts A) (p : ∀ g, Polar (A g))
    (fields : FieldRows r p) (test : ∀ g, WeightedLower (p g).error)
    (hz : WX03.OtherZeros selectedFamilies.finiteHecke)
    (orders : ∀ m, WX05.OrderCase m) : UNIVERSAL_RH selectedUniversal :=
  full_direct r (rows_of_poles r p fields) (fun g => ⟨p g, test g⟩) hz orders

/-! Adapter for the registered GrandImage with the original residual set. -/

variable {S : AutomorphicData}

theorem unit_of_germ (a : GrandReadout.Completed Z) (d : S.Datum)
    (link : (fun s => S.poleFactor d s * S.standardL d s) =ᶠ[𝓝 (3:ℂ)] a.value) :
    UnitMatch a.completion S d := by
  refine ⟨fun _ => a.value 3, fun _ _ => analyticAt_const, fun _ _ => a.at_three, ?_⟩
  filter_upwards [cayley_tendsto_three.eventually link] with w hw
  change S.poleFactor d (primeCayley w) * S.standardL d (primeCayley w) =
    a.value 3 * (a.value (1/2 + (primeCayley w - 1/2)) / a.value 3)
  change S.poleFactor d (primeCayley w) * S.standardL d (primeCayley w) =
    a.value (primeCayley w) at hw
  rw [hw, show (1/2:ℂ) + (primeCayley w - 1/2) = primeCayley w by ring,
    mul_comm, div_mul_cancel₀ _ a.at_three]

structure Encoding (A : Completions) (S : AutomorphicData) where
  encode : Grand → S.Datum
  link : ∀ g, (fun s => S.poleFactor (encode g) s * S.standardL (encode g) s)
    =ᶠ[𝓝 (3:ℂ)] (A g).value
  strip : ∀ g s, selectedFamilies.grand.nontrivialZero g s → 1/2 < s.re →
    s.re < 1 ∧ S.poleFactor (encode g) s ≠ 0

def Residual (e : Encoding A S) : Prop :=
  ∀ g, ¬ (RegularRight (S.standardL (e.encode g)) ∧ AfterRemoval (S.standardL (e.encode g))) →
    ∃ p : Polar (A g), WeightedLower p.error

def image (P : PrimeCayleyContinuationInputs S) (e : Encoding A S)
    (test : Residual e) : GrandImage := by
  have u (g : Grand) := unit_of_germ (S := S) (A g) (e.encode g) (e.link g)
  refine GrandImage.of_diskMatch P e.encode (fun g => (u g).diskMatch (e.strip g)) ?_
  intro g hbad
  obtain ⟨p, hw⟩ := test g hbad
  exact ((u g).energy_iff_line P).mpr (p.line hw)

theorem full_residual (r : Lifts A) (rows : Rows r)
    (P : PrimeCayleyContinuationInputs S) (e : Encoding A S) (test : Residual e)
    (hz : WX03.OtherZeros selectedFamilies.finiteHecke)
    (orders : ∀ m, WX05.OrderCase m) : UNIVERSAL_RH selectedUniversal :=
  full_of_line r rows ((image P e test).line (reflection A)) hz orders

theorem full_shared_residual (r : Lifts A) (p : ∀ g, Polar (A g))
    (fields : FieldRows r p) (P : PrimeCayleyContinuationInputs S) (e : Encoding A S)
    (test : ∀ g, ¬ (RegularRight (S.standardL (e.encode g)) ∧
      AfterRemoval (S.standardL (e.encode g))) → WeightedLower (p g).error)
    (hz : WX03.OtherZeros selectedFamilies.finiteHecke)
    (orders : ∀ m, WX05.OrderCase m) : UNIVERSAL_RH selectedUniversal :=
  full_residual r (rows_of_poles r p fields) P e (fun g h => ⟨p g, test g h⟩) hz orders

/-- The historical mixed-product receiver remains available unchanged. -/
theorem full_mixed (r : Lifts A) (rows : Rows r)
    (P : PrimeCayleyContinuationInputs S) (e : Encoding A S) (test : Residual e)
    (mixed : WX03.MixedSupply selectedFamilies.finiteHecke)
    (orders : ∀ m, WX05.OrderCase m) : UNIVERSAL_RH selectedUniversal := by
  let G := image P e test
  exact WX05.selected_shared_of_orders
    ⟨hecke r, dedekind r rows (WX02.ClassTest.noOne_of_image G), WX03.mixedProduct mixed⟩
    (reflection A) G orders

#print axioms Polar.mellin
#print axioms Polar.line
#print axioms hecke
#print axioms Lift.counts
#print axioms dedekind
#print axioms reflection
#print axioms full_direct
#print axioms Lift.root_iff
#print axioms Lift.counts_iff_pole
#print axioms dedekind_exact
#print axioms fields_iff_ideal
#print axioms full_shared_poles
#print axioms full_shared_residual
#print axioms image
#print axioms full_residual
#print axioms full_mixed

end Secondgen.Admission.OddURH.SelectedRealization

end
