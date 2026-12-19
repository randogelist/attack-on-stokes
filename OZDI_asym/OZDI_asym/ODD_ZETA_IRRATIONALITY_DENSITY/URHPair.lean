import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHPrincipalSpine

/-!
# A second unit atom changes the moving-anchor budget

Section 5.1 of the URH B-Tier register is sharp for AxisReadout.
A CenteredDivisor also represents the reflected zero with its own
positive integer multiplicity. For this stronger source the scaled
off-axis defect eventually exceeds every constant strictly below two
whenever at least one marked zero lies off the line.
-/

set_option autoImplicit false
noncomputable section

namespace Secondgen.Admission.OddURH

open Filter MeasureTheory LanglandsAssembly
open LanglandsAssembly.PoissonLelongTopLevel LanglandsAssembly.PLSIAxiomatic
open scoped Topology

variable {B R A : ℕ → ℝ} {Z : ℂ → Prop}

/-- At any fixed off-axis point on either side, the scaled kernel tends to one. -/
theorem scaled_axisKernel_tendsto (hg : Tendsto B atTop atTop)
    {x : ℝ} (hx : x ≠ 0) (y : ℝ) :
    Tendsto (fun j => B j * axisKernel (B j) (x,y)) atTop (𝓝 1) := by
  have ht : Tendsto (fun j => B j - x) atTop atTop := by
    refine tendsto_atTop.2 fun a => ?_
    filter_upwards [hg.eventually (eventually_ge_atTop (a+x))] with j hj
    exact le_sub_iff_add_le.mpr hj
  let u := fun j => (B j - x)⁻¹
  have hu : Tendsto u atTop (𝓝 0) := tendsto_inv_atTop_zero.comp ht
  have h : Tendsto (fun j => (1 + x * u j) / (1 + (y * u j)^2))
      atTop (𝓝 ((1 + x * 0) / (1 + (y * 0)^2))) :=
    (tendsto_const_nhds.add (hu.const_mul x)).div
      (tendsto_const_nhds.add ((hu.const_mul y).pow 2)) (by norm_num)
  norm_num at h
  refine h.congr' ?_
  filter_upwards [hg.eventually (eventually_gt_atTop x)] with j hj
  rw [axisKernel, if_pos (show x ≠ 0 ∧ x < B j from ⟨hx,hj⟩)]
  have hp : 0 < B j - x := sub_pos.mpr hj
  dsimp only [u]
  field_simp
  ring

private theorem pair_le {μ : Measure (ℝ × ℝ)} {p q : ℝ × ℝ} (hne : p ≠ q)
    (hp : 1 ≤ μ.real {p}) (hq : 1 ≤ μ.real {q}) {b : ℝ}
    (hi : Integrable (axisKernel b) μ) :
    axisKernel b p + axisKernel b q ≤ ∫ t, axisKernel b t ∂μ := by
  have hd : Disjoint ({p} : Set (ℝ × ℝ)) {q} := Set.disjoint_singleton.mpr hne
  have hl := setIntegral_le_integral (s := ({p} : Set (ℝ × ℝ)) ∪ {q}) hi
    (ae_of_all _ (axisKernel_nonneg b))
  rw [setIntegral_union hd (measurableSet_singleton q) hi.integrableOn hi.integrableOn,
    integral_singleton, integral_singleton, smul_eq_mul, smul_eq_mul] at hl
  exact le_trans (add_le_add (le_mul_of_one_le_left (axisKernel_nonneg b p) hp)
    (le_mul_of_one_le_left (axisKernel_nonneg b q) hq)) hl

theorem CenteredDivisor.pair_excess (D : CenteredDivisor Z)
    (hg : Tendsto B atTop atTop)
    (hi : ∀ j, Integrable (axisKernel (B j)) D.divisor)
    (gap : ∀ j, R j - A j = ∫ p, axisKernel (B j) p ∂D.divisor)
    {s : ℂ} (hs : Z s) (hne : s.re ≠ 1/2) {c : ℝ} (hc : c < 2) :
    ∀ᶠ j in atTop, c < B j * (R j - A j) := by
  let x := s.re - 1/2
  have hx : x ≠ 0 := sub_ne_zero.mpr hne
  have hpq : (x,s.im) ≠ (-x,s.im) := by
    intro he
    have hh : x = -x := congrArg Prod.fst he
    exact hx (by linarith)
  have hz := D.zero_readout s hs
  have hp : 1 ≤ D.divisor.real {(x,s.im)} := D.real_atom _ hz
  have hq : 1 ≤ D.divisor.real {(-x,s.im)} := D.real_atom _ (D.reflected_zero _ hz)
  have ht := (scaled_axisKernel_tendsto hg hx s.im).add
    (scaled_axisKernel_tendsto hg (neg_ne_zero.mpr hx) s.im)
  filter_upwards [ht.eventually (Ioi_mem_nhds (show c < 1+1 by linarith)),
    hg.eventually (eventually_ge_atTop 0)] with j hj hj0
  rw [gap]
  refine lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_left (pair_le hpq hp hq (hi j)) hj0)
  rw [mul_add]
  exact hj

/-- Each object may choose its own fixed margin below two. -/
theorem CenteredDivisor.iff_below_two (D : CenteredDivisor Z)
    (hg : Tendsto B atTop atTop)
    (hi : ∀ j, Integrable (axisKernel (B j)) D.divisor)
    (gap : ∀ j, R j - A j = ∫ p, axisKernel (B j) p ∂D.divisor) :
    (∀ s, Z s → s.re = (1:ℝ)/2) ↔
      ∃ c : ℝ, c < 2 ∧ ∃ᶠ j in atTop, B j * (R j - A j) ≤ c := by
  constructor
  · intro h
    exact ⟨1,by norm_num,(D.readout hg hi gap).iff_sparse.mp h⟩
  · rintro ⟨c,hc,h⟩ s hs
    by_contra hn
    obtain ⟨j,hj,hj'⟩ := (h.and_eventually (D.pair_excess hg hi gap hs hn hc)).exists
    exact hj.not_gt hj'

/-- Use the extended reals so an unbounded scaled defect has a genuine
liminf without any a priori upper-bound hypothesis. -/
def gapLiminf (B R A : ℕ → ℝ) : EReal :=
  liminf (fun j => ((B j * (R j - A j) : ℝ) : EReal)) atTop

theorem CenteredDivisor.iff_liminf_lt_two (D : CenteredDivisor Z)
    (hg : Tendsto B atTop atTop)
    (hi : ∀ j, Integrable (axisKernel (B j)) D.divisor)
    (gap : ∀ j, R j - A j = ∫ p, axisKernel (B j) p ∂D.divisor) :
    (∀ s, Z s → s.re = (1:ℝ)/2) ↔ gapLiminf B R A < ((2 : ℝ) : EReal) := by
  refine (D.iff_below_two hg hi gap).trans ?_
  unfold gapLiminf
  constructor
  · rintro ⟨c,hc,h⟩
    refine lt_of_le_of_lt ?_ (EReal.coe_lt_coe hc)
    exact liminf_le_of_frequently_le' (h.mono fun _ h' => EReal.coe_le_coe h')
  · intro h
    obtain ⟨c,hl,hc⟩ := EReal.lt_iff_exists_real_btwn.mp h
    refine ⟨c,EReal.coe_lt_coe_iff.mp hc,?_⟩
    exact (frequently_lt_of_liminf_lt (by isBoundedDefault) hl).mono fun _ hj =>
      (EReal.coe_lt_coe_iff.mp hj).le

/-- Under reflection a liminf at most one recovers the *exact*
sparse upper bound. The unrestricted AxisReadout lacks the second atom. -/
theorem CenteredDivisor.sparse_iff_liminf_le_one (D : CenteredDivisor Z)
    (hg : Tendsto B atTop atTop)
    (hi : ∀ j, Integrable (axisKernel (B j)) D.divisor)
    (gap : ∀ j, R j - A j = ∫ p, axisKernel (B j) p ∂D.divisor) :
    (∃ᶠ j in atTop, B j * (R j - A j) ≤ 1) ↔ gapLiminf B R A ≤ 1 := by
  constructor
  · intro h
    exact liminf_le_of_frequently_le' (h.mono fun _ hj => EReal.coe_le_coe hj)
  · intro h
    apply (D.readout hg hi gap).iff_sparse.mp
    apply (D.iff_liminf_lt_two hg hi gap).mpr
    exact h.trans_lt (EReal.coe_lt_coe (show (1:ℝ) < 2 by norm_num))

/-- The extra tolerance can tend to zero independently for each object. -/
theorem CenteredDivisor.sparse_of_one_add_error (D : CenteredDivisor Z)
    (hg : Tendsto B atTop atTop)
    (hi : ∀ j, Integrable (axisKernel (B j)) D.divisor)
    (gap : ∀ j, R j - A j = ∫ p, axisKernel (B j) p ∂D.divisor)
    {e : ℕ → ℝ} (he : Tendsto e atTop (𝓝 0))
    (h : ∃ᶠ j in atTop, B j * (R j - A j) ≤ 1 + e j) :
    ∃ᶠ j in atTop, B j * (R j - A j) ≤ 1 := by
  apply (D.readout hg hi gap).iff_sparse.mp
  apply (D.iff_below_two hg hi gap).mpr
  have ht := he.eventually (Iio_mem_nhds (show (0:ℝ) < 1/2 by norm_num))
  refine ⟨3/2,by norm_num,(h.and_eventually ht).mono ?_⟩
  rintro j ⟨hj,hj'⟩
  have he' : e j < 1/2 := hj'
  linarith only [hj,he']

/-- The arithmetic comparison at a completion factor with both atoms retained. -/
def PairFactorBound (H : ℂ → ℂ) (P : ℕ → TestFunction → ℝ) : Prop :=
  ∃ c : ℝ, c < 2 ∧ ∃ᶠ j in atTop, ∃ N : ℕ, ∃ᶠ X in atTop,
    oddAnchor j * (factorTerm H j - P X (oddTest j N)) ≤ c

variable {ι : Type} {Y : ι → ℂ → Prop}

theorem OddReconstruction.iff_pair_factor (W : OddReconstruction Y) (i : ι)
    (L : Factorization (W.adapter.data i)) :
    (∀ s, Y i s → s.re = (1:ℝ)/2) ↔ PairFactorBound L.factor (W.prime i) := by
  constructor
  · intro h
    obtain ⟨c,hc,hf⟩ := (W.iff_factor i L).mp h
    exact ⟨c,hc.trans (by norm_num),hf⟩
  · rintro ⟨c,hc,h⟩
    let D := W.adapter.data i
    have hh := (divisorOfPLSI W.adapter i).iff_below_two
      (R := fun j => fullResolvent D (oddAnchor j))
      (A := fun j => criticalResolvent D (oddAnchor j))
      oddAnchor_grows (fun j => (W.decomposition i j).off_axis_integrable)
      (fun j => (W.decomposition i j).hadamard)
    apply hh.mpr
    obtain ⟨d,hcd,hd⟩ := exists_between hc
    have ht : ∀ᶠ j in atTop,
        oddAnchor j * (fullResolvent D (oddAnchor j) - factorTerm L.factor j) < d - c :=
      (L.approx (W.decomposition i)).eventually (Iio_mem_nhds (sub_pos.mpr hcd))
    refine ⟨d,hd,(h.and_eventually ht).mono ?_⟩
    rintro j ⟨⟨N,hN⟩,hj⟩
    have hl : oddAnchor j * (factorTerm L.factor j - testIntegral D j N) ≤ c := by
      by_contra! hlt
      have he : ∀ᶠ X in atTop, c <
          oddAnchor j * (factorTerm L.factor j - W.prime i X (oddTest j N)) :=
        ((tendsto_const_nhds.sub (W.limit i j N)).const_mul _).eventually (Ioi_mem_nhds hlt)
      obtain ⟨X,hX,hX'⟩ := (hN.and_eventually he).exists
      exact hX.not_gt hX'
    have hm : oddAnchor j * testIntegral D j N ≤
        oddAnchor j * criticalResolvent D (oddAnchor j) :=
      mul_le_mul_of_nonneg_left (testIntegral_le (W.decomposition i j) N) (oddAnchor_pos j).le
    linarith only [hm,hl,hj]

#print axioms scaled_axisKernel_tendsto
#print axioms CenteredDivisor.pair_excess
#print axioms CenteredDivisor.iff_below_two
#print axioms OddReconstruction.iff_pair_factor

end Secondgen.Admission.OddURH

end
