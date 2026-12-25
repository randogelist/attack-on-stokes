import NOWHERE_DENSE_SPECTRAL_SET.NonmonotoneMeasureman
import NOWHERE_DENSE_SPECTRAL_SET.GridCyclotomic
import Mathlib.Tactic.Linarith

/-! B01 arithmetic witness and its geometric transport. Nonmonotone
closed grid stages converge to a measurable eventual carrier. Persistent
holes must be witnessed by integer inequalities; no compact limit,
spectral carrier or analytical convergence is assumed. -/
set_option autoImplicit false
noncomputable section

namespace NowhereDenseSpectralNative

open MeasureTheory Set Filter
open scoped ENNReal BigOperators Topology

def gridMass {d : ℕ} (q : ℕ) (A : Finset (GridIndex d)) : ℝ≥0∞ :=
  (A.card : ℝ≥0∞) * (ENNReal.ofReal ((q : ℝ)⁻¹))^d

def gridOpenCell {d : ℕ} (q : ℕ) (a : GridIndex d) : Set (X d) :=
  Set.pi Set.univ (fun i => Ioo (gridLo q a i) (gridHi q a i))

/-- The two closed boxes may touch on a boundary, but their interiors
cannot intersect. All tests are in natural numbers. -/
def gridApart {d : ℕ} (q r : ℕ) (a b : GridIndex d) : Prop :=
  ∃ i, (a i+1)*r ≤ b i*q ∨ (b i+1)*q ≤ a i*r

theorem NDS_gridOpen_isOpen {d : ℕ} (q : ℕ) (a : GridIndex d) :
    IsOpen (gridOpenCell q a) :=
  isOpen_set_pi Set.finite_univ (fun _ _ => isOpen_Ioo)

theorem NDS_gridOpen_subset {d : ℕ} (q : ℕ) (a : GridIndex d) :
    gridOpenCell q a ⊆ gridClosedCell q a := by
  intro x hx
  exact ⟨fun i => (hx i (mem_univ i)).1.le,fun i => (hx i (mem_univ i)).2.le⟩

theorem NDS_gridMid_open {d : ℕ} (q : ℕ) (hq : 0 < q) (a : GridIndex d) :
    gridMid q a ∈ gridOpenCell q a := by
  have hr : (0 : ℝ) < q := by exact_mod_cast hq
  intro i _
  constructor <;> apply (div_lt_div_iff_of_pos_right hr).mpr <;> linarith

theorem NDS_gridApart_disjoint {d : ℕ} {q r : ℕ} (hq : 0 < q) (hr : 0 < r)
    {a b : GridIndex d} (h : gridApart q r a b) :
    Disjoint (gridOpenCell r b) (gridClosedCell q a) := by
  have hqr : (0 : ℝ) < q := by exact_mod_cast hq
  have hrr : (0 : ℝ) < r := by exact_mod_cast hr
  apply disjoint_left.mpr
  intro x hx hy
  obtain ⟨i,hi | hi⟩ := h
  · have hb : gridHi q a i ≤ gridLo r b i := by
      apply (div_le_div_iff₀ hqr hrr).mpr
      exact_mod_cast hi
    exact (not_lt_of_ge ((hy.2 i).trans hb)) (hx i (mem_univ i)).1
  · have hb : gridHi r b i ≤ gridLo q a i := by
      apply (div_le_div_iff₀ hrr hqr).mpr
      exact_mod_cast hi
    exact (not_lt_of_ge (hb.trans (hy.1 i))) (hx i (mem_univ i)).2

/-- Single arithmetic construction input: cyclotomic finite pairs,
common retained subcells, summable cardinal mass loss, positive
cardinal mass and persistent holes expressed by integer endpoints.
No independent analytic bridge or spectral limit field. -/
structure NonmonotoneArithmeticGrid (d : ℕ) where
  q : ℕ → ℕ
  A : ℕ → Finset (GridIndex d)
  L : ℕ → Finset (GridIndex d)
  pair : ∀ n, gridCyclotomicPair (q n) (A n) (L n)
  r : ℕ → ℕ
  C : ℕ → Finset (GridIndex d)
  rPos : ∀ n, 0 < r n
  commonLeft : ∀ n b, b ∈ C n → ∃ a ∈ A n, gridRefines (q n) (r n) a b
  commonRight : ∀ n b, b ∈ C n → ∃ a ∈ A (n+1), gridRefines (q (n+1)) (r n) a b
  loss : ℕ → ℝ≥0∞
  lossFinite : ∑' n, loss n ≠ ⊤
  costLeft : ∀ n, gridMass (q n) (A n) ≤ gridMass (r n) (C n) + loss n
  costRight : ∀ n, gridMass (q (n+1)) (A (n+1)) ≤ gridMass (r n) (C n) + loss n
  mass : ∃ c : ℝ≥0∞, 0 < c ∧ ∀ n, c ≤ gridMass (q n) (A n)
  cofinal : ∀ N m : ℕ, ∃ n, N ≤ n ∧ m < q n
  holes : ∀ n a, a ∈ A n →
    ∃ r : ℕ, ∃ b : GridIndex d, 0 < r ∧ gridRefines (q n) r a b ∧
      ∃ N : ℕ, ∀ m, N ≤ m → ∀ c ∈ A m, gridApart (q m) r c b

def NonmonotoneArithmeticGrid.stage {d : ℕ} (T : NonmonotoneArithmeticGrid d)
    (n : ℕ) : Set (X d) := gridClosedDomain (T.q n) (T.A n)
def NonmonotoneArithmeticGrid.core {d : ℕ} (T : NonmonotoneArithmeticGrid d)
    (n : ℕ) : Set (X d) := gridClosedDomain (T.r n) (T.C n)

theorem NDS_gridCommon_subset {d : ℕ} {q r : ℕ} (hq : 0 < q) (hr : 0 < r)
    (A C : Finset (GridIndex d))
    (h : ∀ b, b ∈ C → ∃ a ∈ A, gridRefines q r a b) :
    gridClosedDomain r C ⊆ gridClosedDomain q A := by
  intro x hx
  obtain ⟨b,hb⟩ := mem_iUnion.mp hx
  obtain ⟨hbC,hxb⟩ := mem_iUnion.mp hb
  obtain ⟨a,ha,href⟩ := h b hbC
  exact mem_iUnion.mpr ⟨a,mem_iUnion.mpr ⟨ha,NDS_gridRefines_subset hq hr href hxb⟩⟩

theorem NDS_GL_cost_bound {d : ℕ} (T : NonmonotoneArithmeticGrid d) (n : ℕ) :
    volume (GL_change (T.stage n) (T.stage (n+1))) ≤ 2*T.loss n := by
  have hl : T.core n ⊆ T.stage n :=
    NDS_gridCommon_subset (T.pair n).1 (T.rPos n) _ _ (T.commonLeft n)
  have hr : T.core n ⊆ T.stage (n+1) :=
    NDS_gridCommon_subset (T.pair (n+1)).1 (T.rPos n) _ _ (T.commonRight n)
  have hc : IsCompact (T.core n) := NDS_gridClosedDomain_compact _ _
  have hcostL : volume (T.stage n \ T.core n) ≤ T.loss n := by
    rw [measure_sdiff hl hc.isClosed.measurableSet.nullMeasurableSet hc.measure_lt_top.ne]
    change volume (gridClosedDomain (T.q n) (T.A n)) -
      volume (gridClosedDomain (T.r n) (T.C n)) ≤ T.loss n
    rw [NDS_gridClosedDomain_volume _ (T.pair n).1,
      NDS_gridClosedDomain_volume _ (T.rPos n)]
    exact tsub_le_iff_right.mpr (by simpa [gridMass,add_comm] using T.costLeft n)
  have hcostR : volume (T.stage (n+1) \ T.core n) ≤ T.loss n := by
    rw [measure_sdiff hr hc.isClosed.measurableSet.nullMeasurableSet hc.measure_lt_top.ne]
    change volume (gridClosedDomain (T.q (n+1)) (T.A (n+1))) -
      volume (gridClosedDomain (T.r n) (T.C n)) ≤ T.loss n
    rw [NDS_gridClosedDomain_volume _ (T.pair (n+1)).1,
      NDS_gridClosedDomain_volume _ (T.rPos n)]
    exact tsub_le_iff_right.mpr (by simpa [gridMass,add_comm] using T.costRight n)
  have hsub : GL_change (T.stage n) (T.stage (n+1)) ⊆
      (T.stage n \ T.core n) ∪ (T.stage (n+1) \ T.core n) :=
    union_subset_union (fun x hx => ⟨hx.1,fun h => hx.2 (hr h)⟩)
      (fun x hx => ⟨hx.1,fun h => hx.2 (hl h)⟩)
  calc
    _ ≤ volume ((T.stage n \ T.core n) ∪ (T.stage (n+1) \ T.core n)) := measure_mono hsub
    _ ≤ volume (T.stage n \ T.core n) + volume (T.stage (n+1) \ T.core n) := measure_union_le _ _
    _ ≤ T.loss n + T.loss n := add_le_add hcostL hcostR
    _ = _ := (two_mul _).symm

theorem NDS_GL_gridStage_box {d : ℕ} (T : NonmonotoneArithmeticGrid d) (n : ℕ) :
    T.stage n ⊆ Icc (0 : X d) (fun _ => 1) := by
  intro x hx
  obtain ⟨a,ha⟩ := mem_iUnion.mp hx
  obtain ⟨haA,hxa⟩ := mem_iUnion.mp ha
  have hqr : (0 : ℝ) < T.q n := by exact_mod_cast (T.pair n).1
  constructor
  · intro i
    exact (show 0 ≤ gridLo (T.q n) a i from by unfold gridLo; positivity).trans (hxa.1 i)
  · intro i
    have hh : ((a i : ℝ)+1) ≤ T.q n := by
      exact_mod_cast Nat.succ_le_of_lt ((T.pair n).2.1 a haA i)
    exact (hxa.2 i).trans (by
      change ((a i : ℝ)+1)/(T.q n : ℝ) ≤ 1
      apply (div_le_iff₀ hqr).mpr
      simpa using hh)

theorem NDS_GL_gridCarrier_hole {d : ℕ} (T : NonmonotoneArithmeticGrid d) :
    IsNowhereDense (GL_eventualCarrier T.stage) := by
  unfold IsNowhereDense
  apply eq_empty_iff_forall_notMem.mpr
  intro x hx
  let U := interior (closure (GL_eventualCarrier T.stage))
  have hxU : x ∈ U := hx
  have hxcl : x ∈ closure (GL_eventualCarrier T.stage) := interior_subset hxU
  obtain ⟨y,hyU,hy⟩ := mem_closure_iff_nhds.mp hxcl U (isOpen_interior.mem_nhds hxU)
  obtain ⟨ε,hε,hball⟩ := Metric.isOpen_iff.mp isOpen_interior y hyU
  obtain ⟨N,hN⟩ := mem_iUnion.mp hy
  obtain ⟨m,hm⟩ := exists_nat_gt ε⁻¹
  obtain ⟨n,hn,hqgt⟩ := T.cofinal N m
  have hqn : (0 : ℝ) < T.q n := by exact_mod_cast (T.pair n).1
  have hqgt' : ε⁻¹ < (T.q n : ℝ) := hm.trans (by exact_mod_cast hqgt)
  have hsmall : (T.q n : ℝ)⁻¹ < ε := (inv_lt_comm₀ hqn hε).mpr hqgt'
  have hyn : y ∈ T.stage n := by
    simpa [Nat.add_sub_of_le hn] using mem_iInter.mp hN (n-N)
  obtain ⟨a,ha⟩ := mem_iUnion.mp hyn
  obtain ⟨haA,hya⟩ := mem_iUnion.mp ha
  obtain ⟨r,b,hr,href,M,hM⟩ := T.holes n a haA
  let V := gridOpenCell r b
  have hVo : IsOpen V := NDS_gridOpen_isOpen _ _
  have hsub : V ⊆ U := by
    intro z hz
    have hza := NDS_gridRefines_subset (T.pair n).1 hr href (NDS_gridOpen_subset r b hz)
    exact hball ((NDS_gridCell_dist_le _ (T.pair n).1 a hza hya).trans_lt hsmall)
  have hDis : Disjoint V (GL_eventualCarrier T.stage) := by
    apply disjoint_left.mpr
    intro z hz hA
    obtain ⟨K,hK⟩ := mem_iUnion.mp hA
    have hzm := mem_iInter.mp hK M
    obtain ⟨c,hc⟩ := mem_iUnion.mp hzm
    obtain ⟨hcA,hzc⟩ := mem_iUnion.mp hc
    exact disjoint_left.mp (NDS_gridApart_disjoint (T.pair (K+M)).1 hr
      (hM (K+M) (Nat.le_add_left _ _) c hcA)) hz hzc
  let z := gridMid r b
  have hz : z ∈ V := NDS_gridMid_open r hr b
  have hzcl : z ∈ closure (GL_eventualCarrier T.stage) := interior_subset (hsub hz)
  obtain ⟨w,hwV,hwA⟩ := mem_closure_iff_nhds.mp hzcl V (hVo.mem_nhds hz)
  exact disjoint_left.mp hDis hwV hwA

def B01_nonmonotone_arithmetic : Prop :=
  ∃ d : ℕ, 2 ≤ d ∧ Nonempty (NonmonotoneArithmeticGrid d)

/-- Exact public endpoint from five independent literature CXs and
the single arithmetic existence statement. -/
theorem NDS_REMOTE_FROM_FIVE_CXs_AND_B01
    (KM : CX_KM_gridLift) (K : CX_GL_compactness)
    (D : CX_LM_test_duality) (C : CX_KLM_convolution_test)
    (S : CX_GL_spectral) (B01 : B01_nonmonotone_arithmetic) : RemoteEndpoint := by
  obtain ⟨d,hd,⟨T⟩⟩ := B01
  let B := GL_eventualCarrier T.stage
  let e : ℕ → ℝ≥0∞ := fun n => 2*T.loss n
  have he : ∑' n, e n ≠ ⊤ := by
    simp only [e,ENNReal.tsum_mul_left]
    exact ENNReal.mul_ne_top (by norm_num) T.lossFinite
  have hcost := NDS_GL_cost_bound T
  have hcomp (n : ℕ) : IsCompact (T.stage n) := NDS_gridClosedDomain_compact _ _
  have hm (n : ℕ) : MeasurableSet (T.stage n) := (hcomp n).isClosed.measurableSet
  have hp (n : ℕ) : 0 < volume (T.stage n) := by
    obtain ⟨c,hc,hmass⟩ := T.mass
    exact hc.trans_le (by
      change c ≤ volume (gridClosedDomain (T.q n) (T.A n))
      rw [NDS_gridClosedDomain_volume _ (T.pair n).1]
      exact hmass n)
  have hpB : 0 < volume B := by
    obtain ⟨c,hc,hmass⟩ := T.mass
    apply NDS_GL_eventualCarrier_pos T.stage e hcost he c hc
    intro n
    change c ≤ volume (gridClosedDomain (T.q n) (T.A n))
    rw [NDS_gridClosedDomain_volume _ (T.pair n).1]
    exact hmass n
  have hmB : MeasurableSet B := NDS_GL_eventualCarrier_measurable T.stage hm
  let Q : Set (X d) := Icc 0 (fun _ => 1)
  have hQ : IsCompact Q := isCompact_Icc
  have hsub (n : ℕ) : T.stage n ⊆ Q := NDS_GL_gridStage_box T n
  have hbsub : B ⊆ Q := NDS_GL_eventualCarrier_subset T.stage hsub
  have hf (n : ℕ) : volume (T.stage n ∪ B) ≠ ⊤ :=
    ne_top_of_le_ne_top hQ.measure_lt_top.ne (measure_mono (union_subset (hsub n) hbsub))
  have hEN := NDS_GL_change_limit_tendsto T.stage e hcost he
  have hD : Tendsto (fun n => volume.real (GL_change (T.stage n) B)) atTop (𝓝 0) := by
    simpa [B,measureReal_def,Function.comp_def] using (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp hEN
  have hSpec n : isSpectral (T.stage n) :=
    KM d _ _ _ ((NDS_gridPair_iff_cyclotomic _ _ _).mpr (T.pair n))
  have hs := NDS_GL_spectral_limit_from_CXs K D C S T.stage B
    (fun n => (hcomp n).isBounded) (hQ.isBounded.subset hbsub) hm hmB hf hD hp hpB hSpec
  exact ⟨d,hd,B,hQ.isBounded.subset hbsub,hmB,NDS_GL_gridCarrier_hole T,hpB,hs⟩

#print axioms NDS_gridApart_disjoint
#print axioms NDS_GL_cost_bound
#print axioms NDS_GL_gridCarrier_hole
#print axioms NDS_REMOTE_FROM_FIVE_CXs_AND_B01

end NowhereDenseSpectralNative
