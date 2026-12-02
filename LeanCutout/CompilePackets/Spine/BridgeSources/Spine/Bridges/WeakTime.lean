import Spine.Bridges.StokesBand
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.ContDiff.Deriv

namespace AttackOnStokes.Bridges.WeakTime

open Set Filter MeasureTheory Function
open scoped Topology ContDiff Interval

noncomputable section

/-- Smooth compactly supported time tests on the open slab. -/
def IsTest (T : ℝ) (φ : ℝ → ℝ) := ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ Ioo 0 T

private theorem compact_primitive {g : ℝ → ℝ} {T : ℝ} (hT : 0 < T) (hg : IsTest T g)
    (hi : ∫ t, g t = 0) : ∃ φ, IsTest T φ ∧ deriv φ = g := by
  let φ (x : ℝ) := ∫ t in 0..x, g t
  have hd x : HasDerivAt φ (g x) x := (hg.1.continuous.integral_hasStrictDerivAt 0 x).hasDerivAt
  have he : deriv φ = g := funext (fun x => (hd x).deriv)
  have hc : ContDiff ℝ ∞ φ := contDiff_infty_iff_deriv.mpr
    ⟨fun x => (hd x).differentiableAt,he.symm ▸ hg.1⟩
  let K := tsupport g ∪ {T/2}
  have hK : IsCompact K := hg.2.1.union (isCompact_singleton)
  have hn : K.Nonempty := ⟨T/2, Or.inr rfl⟩
  have hsub : K ⊆ Ioo 0 T := union_subset hg.2.2 (singleton_subset_iff.mpr ⟨by linarith, by linarith⟩)
  obtain ⟨a,ha⟩ := hK.exists_isLeast hn
  obtain ⟨b,hb⟩ := hK.exists_isGreatest hn
  have ha0 := (hsub ha.1).1
  have hbT := (hsub hb.1).2
  have H : support φ ⊆ Icc (a/2) ((b+T)/2) := by
    intro x hx
    by_contra hn
    simp only [mem_Icc,not_and_or,not_le] at hn
    apply hx
    rcases hn with hl | hr
    · change (∫ t in 0..x, g t) = 0
      calc
        _ = ∫ _ in 0..x, (0:ℝ) := by
          apply intervalIntegral.integral_congr
          intro r h
          apply notMem_support.mp; intro hr
          have hrK : r ∈ K := Or.inl (subset_tsupport _ hr)
          have hsmall : r ≤ max 0 x := h.2
          have : a ≤ r := ha.2 hrK
          have : max 0 x < a := max_lt ha0 (by linarith)
          linarith
        _ = 0 := by simp
    · change (∫ t in 0..x, g t) = 0
      rw [intervalIntegral.integral_eq_integral_of_support_subset,hi]
      intro r hr
      have hrK : r ∈ K := Or.inl (subset_tsupport _ hr)
      exact ⟨(hsub hrK).1,(hb.2 hrK).trans (by linarith)⟩
  have hts : tsupport φ ⊆ Icc (a/2) ((b+T)/2) := closure_minimal H isClosed_Icc
  exact ⟨φ,⟨hc,HasCompactSupport.of_support_subset_isCompact isCompact_Icc H,
    hts.trans (Icc_subset_Ioo (by linarith) (by linarith))⟩,he⟩

private theorem exists_unit_test {T : ℝ} (hT : 0 < T) : ∃ ψ, IsTest T ψ ∧ ∫ t, ψ t = 1 := by
  let b : ContDiffBump (T/2) := ⟨T/8,T/4,by linarith,by linarith⟩
  refine ⟨b.normed volume,⟨b.contDiff_normed,b.hasCompactSupport_normed,?_⟩,b.integral_normed⟩
  rw [b.tsupport_normed_eq,Real.closedBall_eq_Icc]
  exact Icc_subset_Ioo (by dsimp [b]; linarith) (by dsimp [b]; linarith)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- The ordinary vector-valued distributional derivative on the open time slab. -/
def WeakDerivativeOn (T : ℝ) (u v : ℝ → E) : Prop :=
  ∀ φ, IsTest T φ → (∫ r in 0..T, deriv φ r • u r) + (∫ r in 0..T, φ r • v r) = 0

/-- A Banach-valued function with zero distributional derivative on a connected
interval is almost everywhere a single vector. -/
theorem weak_zero_const {T : ℝ} (hT : 0 < T) {u : ℝ → E}
    (hu : IntervalIntegrable u volume 0 T)
    (hz : ∀ φ, IsTest T φ → (∫ r in 0..T, deriv φ r • u r) = 0) :
    ∃ c : E, ∀ᵐ r ∂volume.restrict (Icc 0 T), u r = c := by
  obtain ⟨ψ,hψ,mψ⟩ := exists_unit_test hT
  let c := ∫ r in 0..T, ψ r • u r
  refine ⟨c,?_⟩
  have H := isOpen_Ioo.ae_eq_zero_of_integral_contDiff_smul_eq_zero (U := Ioo 0 T)
    (((hu.1.mono_set Ioo_subset_Ioc_self).sub (integrableOn_const (by simp))).locallyIntegrableOn :
      LocallyIntegrableOn (fun r => u r - c) (Ioo 0 T) volume)
  have he : ∀ᵐ r, r ∈ Ioo 0 T → u r - c = 0 := by
    apply H
    intro g hg hgK hgU
    let m := ∫ t, g t
    let w (t : ℝ) := g t - m * ψ t
    have hs : support w ⊆ tsupport g ∪ tsupport ψ := by
      intro r hr
      by_contra hn
      simp only [mem_union,not_or] at hn
      exact hr (by simp [w, image_eq_zero_of_notMem_tsupport hn.1, image_eq_zero_of_notMem_tsupport hn.2])
    have hts := closure_minimal hs (isClosed_closure.union isClosed_closure)
    have hwt : IsTest T w := ⟨hg.sub (contDiff_const.mul hψ.1),
      HasCompactSupport.of_support_subset_isCompact (hgK.union hψ.2.1) hs,
      hts.trans (union_subset hgU hψ.2.2)⟩
    have hwi : ∫ t, w t = 0 := by
      rw [show (∫ t, w t) = _ from integral_sub (hg.continuous.integrable_of_hasCompactSupport hgK)
        ((hψ.1.continuous.integrable_of_hasCompactSupport hψ.2.1).const_mul m)]
      simp [integral_const_mul,mψ,m]
    obtain ⟨φ,hφ,dφ⟩ := compact_primitive hT hwt hwi
    have hzero := hz φ hφ
    rw [dφ] at hzero
    have hgInt := hu.continuousOn_smul hg.continuous.continuousOn
    have hψInt := hu.continuousOn_smul hψ.1.continuous.continuousOn
    have hgm : (∫ t in 0..T, g t • u t) = m • c := by
      change (∫ t in 0..T, (g t - m*ψ t) • u t) = 0 at hzero
      simp only [sub_smul,mul_smul] at hzero
      have hsm : IntervalIntegrable (fun r => m • (ψ r • u r)) volume 0 T := hψInt.smul m
      rw [intervalIntegral.integral_sub hgInt hsm, intervalIntegral.integral_smul] at hzero
      exact sub_eq_zero.mp hzero
    have gsup : support g ⊆ Ioc 0 T := (subset_tsupport _).trans (hgU.trans Ioo_subset_Ioc_self)
    change (∫ x, g x • (u x - c)) = 0
    have hsupp : support (fun r => g r • (u r-c)) ⊆ Ioc 0 T := (support_smul_subset_left g (fun r => u r-c)).trans gsup
    rw [← intervalIntegral.integral_eq_integral_of_support_subset hsupp]
    simp only [smul_sub]
    have hgc : IntervalIntegrable (fun r => g r • c) volume 0 T := (hg.continuous.smul continuous_const).intervalIntegrable _ _
    rw [intervalIntegral.integral_sub hgInt hgc,
      intervalIntegral.integral_smul_const, intervalIntegral.integral_eq_integral_of_support_subset gsup,hgm,sub_self]
  rw [← Measure.restrict_congr_set (Ioo_ae_eq_Icc (a:=0) (b:=T) (μ:=volume)),ae_restrict_iff' measurableSet_Ioo]
  filter_upwards [he] with r hr h using sub_eq_zero.mp (hr h)


/-- The fundamental theorem for a Bochner path with a prescribed a.e. derivative. -/
theorem integral_of_ac {T : ℝ} (hT : 0 ≤ T) {z v : ℝ → E}
    (hz : AbsolutelyContinuousOnInterval z 0 T)
    (hv : IntervalIntegrable v volume 0 T)
    (hd : ∀ᵐ r, r ∈ Icc 0 T → HasDerivAt z (v r) r) :
    (∫ r in 0..T, v r) = z T - z 0 := by
  let k (t : ℝ) := z t - ∫ r in 0..t, v r
  have hk : AbsolutelyContinuousOnInterval k 0 T := hz.sub (StokesBand.ac_integral hv)
  have he : ∀ᵐ r, r ∈ uIcc 0 T → HasDerivAt k 0 r := by
    filter_upwards [hd,hv.ae_hasDerivAt_integral] with r hdr hi hr
    exact ((hdr ((uIcc_of_le hT) ▸ hr)).sub (hi hr 0 left_mem_uIcc)).congr_deriv (sub_self _)
  obtain ⟨c,hc⟩ := hk.const_of_ae_hasDerivAt_zero he
  have h0 := hc 0 left_mem_uIcc
  have h1 := hc T right_mem_uIcc
  simp [k] at h0
  change z T - (∫ r in 0..T, v r) = c at h1
  rw [← h0] at h1
  exact eq_sub_iff_add_eq.mpr (sub_eq_iff_eq_add.mp h1 |>.trans (by abel) |>.symm)

private theorem test_ibp {T : ℝ} (hT : 0 < T) {z v : ℝ → E}
    (hz : AbsolutelyContinuousOnInterval z 0 T)
    (hv : IntervalIntegrable v volume 0 T)
    (hd : ∀ᵐ r, r ∈ Icc 0 T → HasDerivAt z (v r) r) : WeakDerivativeOn T z v := by
  intro φ hφ
  let w (r : ℝ) := φ r • z r
  have hw : AbsolutelyContinuousOnInterval w 0 T :=
    StokesBand.ac_bilinear (ContinuousLinearMap.lsmul ℝ ℝ) ((hφ.1.of_le (by simp) : ContDiff ℝ 1 φ).contDiffOn.absolutelyContinuousOnInterval) hz
  have h1 : IntervalIntegrable (fun r => deriv φ r • z r) volume 0 T :=
    ((hφ.1.continuous_deriv (by simp)).intervalIntegrable _ _).smul_continuousOn hz.continuousOn
  have h2 := hv.continuousOn_smul hφ.1.continuous.continuousOn
  rw [← intervalIntegral.integral_add h1 h2]
  have hw' : ∀ᵐ r, r ∈ Icc 0 T → HasDerivAt w (deriv φ r • z r + φ r • v r) r := by
    filter_upwards [hd] with r h hr
    exact ((hφ.1.differentiable (by simp) r).hasDerivAt.smul (h hr)).congr_deriv (add_comm _ _)
  rw [integral_of_ac hT.le hw (h1.add h2) hw']
  have hz0 : φ 0 = 0 := image_eq_zero_of_notMem_tsupport (fun h => (hφ.2.2 h).1.false)
  have hzT : φ T = 0 := image_eq_zero_of_notMem_tsupport (fun h => (hφ.2.2 h).2.false)
  simp [w,hz0,hzT]

/-- Every weakly differentiated integrable Hilbert or Banach trajectory has
an absolutely continuous Bochner representative on the closed interval. -/
theorem primitive_rep {T : ℝ} (hT : 0 < T) {u v : ℝ → E}
    (hu : IntervalIntegrable u volume 0 T) (hv : IntervalIntegrable v volume 0 T)
    (hd : WeakDerivativeOn T u v) :
    ∃ c : E, let z (t : ℝ) := c + ∫ r in 0..t, v r
      AbsolutelyContinuousOnInterval z 0 T ∧ u =ᵐ[volume.restrict (Icc 0 T)] z ∧
        ∀ᵐ r, r ∈ Icc 0 T → HasDerivAt z (v r) r := by
  let y (t : ℝ) := ∫ r in 0..t, v r
  have hy : AbsolutelyContinuousOnInterval y 0 T := StokesBand.ac_integral hv
  have hiy : IntervalIntegrable y volume 0 T := hy.continuousOn.intervalIntegrable
  have dy : ∀ᵐ r, r ∈ Icc 0 T → HasDerivAt y (v r) r := by
    filter_upwards [hv.ae_hasDerivAt_integral] with r hr h
    exact hr ((uIcc_of_le hT.le).symm ▸ h) 0 left_mem_uIcc
  have hweak := test_ibp hT hy hv dy
  obtain ⟨c,hc⟩ := weak_zero_const hT (hu.sub hiy) (by
    intro φ hφ
    have hu' := hd φ hφ
    have hy' := hweak φ hφ
    simp only [smul_sub]
    rw [intervalIntegral.integral_sub (hu.continuousOn_smul (hφ.1.continuous_deriv (by simp)).continuousOn)
      (hiy.continuousOn_smul (hφ.1.continuous_deriv (by simp)).continuousOn)]
    exact sub_eq_zero.mpr (add_right_cancel (hu'.trans hy'.symm)))
  refine ⟨c, ?_, ?_, ?_⟩
  · exact (contDiffOn_const (n := 1)).absolutelyContinuousOnInterval.fun_add hy
  · filter_upwards [hc] with r hr; exact sub_eq_iff_eq_add.mp hr
  · filter_upwards [dy] with r dr h; exact (dr h).const_add c

#print axioms primitive_rep

end
end AttackOnStokes.Bridges.WeakTime

