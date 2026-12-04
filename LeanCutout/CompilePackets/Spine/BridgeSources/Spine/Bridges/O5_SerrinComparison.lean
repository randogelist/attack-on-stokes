import Spine.Bridges.O5_PrefixCapture
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Semicontinuity.Basic

/-! # O5 comparison with an integrable critical-action coefficient

The scalar uniqueness argument only uses a nonnegative integrable
coefficient and an integrable relative-energy product. It does NOT
require the coefficient or the relative energy to be continuous.

Finite MMSM action supplies precisely such an integrable coefficient.
Weak continuity of the native witness gives measurability of the
relative energy against a continuous prefix; the native energy bound
and the graph's energy inequality give the required boundedness.

The physical relative-energy cross-testing inequality is still a
hypothesis. This module isolates that genuine PDE obligation rather
than assuming uniqueness or asserting a new global regularity result.
Source candidate, not a native work-pass receipt.
-/

set_option autoImplicit false

namespace AttackOnStokes.Bridges.DimensionalGGHMMSM.O5

open MeasureTheory Set Filter
open scoped ENNReal Topology InnerProductSpace Interval
open D3_QFB.EnergyPath WeakQFDimensional

noncomputable section

/-- Two elementary Young absorptions give a fourth-power coefficient,
with the exact inverse cubic viscosity scaling. U is the spatial
L^(2d) norm, Y the relative L² norm, and X the relative gradient norm.
The spatial interpolation and trilinear inequality are separate inputs. -/
theorem serrin_young_absorb {ν K U X Y : ℝ}
    (hν : 0 < ν) (hK : 0 ≤ K) (hU : 0 ≤ U) (hX : 0 ≤ X) (hY : 0 ≤ Y) :
    2*K*U*X*Real.sqrt (Y*X) ≤
      ν*X^2 + (2*K^4/ν^3)*U^4*Y^2 := by
  let b := K*U*Real.sqrt (Y*X)
  let c := K^2*U^2*Y/ν
  have hb : b^2 = K^2*U^2*(Y*X) := by
    dsimp [b]
    rw [mul_pow,mul_pow,Real.sq_sqrt (mul_nonneg hY hX)]
  have hc : ν*c = K^2*U^2*Y := by
    dsimp [c]
    field_simp
  have h1 : 2*X*b ≤ (ν/2)*X^2 + 2*c*X := by
    have H := sq_nonneg (ν*X-2*b)
    have hbc : b^2 = ν*c*X := by rw [hb,hc]; ring
    apply (mul_le_mul_left₀ hν).mp
    nlinarith only [H,hbc]
  have h2 : 2*c*X ≤ (ν/2)*X^2 + (2/ν)*c^2 := by
    have H := sq_nonneg (ν*X-2*c)
    apply (mul_le_mul_left₀ hν).mp
    have hdiv : ν*(2/ν*c^2) = 2*c^2 := by field_simp
    nlinarith only [H,hdiv]
  have he : (2/ν)*c^2 = (2*K^4/ν^3)*U^4*Y^2 := by
    dsimp [c]
    field_simp
    <;> ring
  calc
    2*K*U*X*Real.sqrt (Y*X) = 2*X*b := by dsimp [b]; ring
    _ ≤ ν*X^2 + (2/ν)*c^2 := by linarith only [h1,h2]
    _ = _ := by rw [he]

private theorem primitive_continuous {f : ℝ → ℝ} {T : ℝ}
    (hT : 0 ≤ T) (hf : IntegrableOn f (Icc 0 T)) :
    ContinuousOn (fun t : ℝ => ∫ r in (0:ℝ)..t, f r) (Icc 0 T) := by
  have hi := (intervalIntegrable_iff_integrableOn_Icc_of_le hT).2 hf
  simpa only [uIcc_of_le hT] using
    (intervalIntegral.continuousOn_primitive_interval' hi
      (left_mem_uIcc : (0:ℝ) ∈ uIcc 0 T))

private theorem interval_integrable_subwindow {f : ℝ → ℝ} {T : ℝ}
    (hf : IntegrableOn f (Icc 0 T)) {s t : ℝ}
    (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T) :
    IntervalIntegrable f volume s t :=
  (intervalIntegrable_iff_integrableOn_Icc_of_le hst).2
    (hf.mono_set (Icc_subset_Icc hs ht))

/-- Integral Gronwall uniqueness with merely integrable coefficient.
The primitive F of b*e is continuous and nondecreasing. At its last
zero, a sufficiently short interval has integral of b less than one,
forcing F to remain zero and contradicting maximality. -/
theorem integral_relativeEnergy_zero {b e : ℝ → ℝ} {T : ℝ}
    (hT : 0 ≤ T)
    (hb : IntegrableOn b (Icc 0 T))
    (hbe : IntegrableOn (fun r => b r * e r) (Icc 0 T))
    (hb0 : ∀ r ∈ Icc 0 T, 0 ≤ b r)
    (he0 : ∀ r ∈ Icc 0 T, 0 ≤ e r)
    (hrel : ∀ t ∈ Icc 0 T, e t ≤ ∫ r in (0:ℝ)..t, b r * e r) :
    ∀ t ∈ Icc 0 T, e t = 0 := by
  let A (t : ℝ) := ∫ r in (0:ℝ)..t, b r
  let F (t : ℝ) := ∫ r in (0:ℝ)..t, b r * e r
  have hA := primitive_continuous hT hb
  have hF := primitive_continuous hT hbe
  have hF0 : F 0 = 0 := by simp [F]
  have splitF {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T) :
      F t = F s + ∫ r in s..t, b r * e r :=
    (intervalIntegral.integral_add_adjacent_intervals
      (interval_integrable_subwindow hbe le_rfl hs (hst.trans ht))
      (interval_integrable_subwindow hbe hs hst ht)).symm
  have splitA {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T) :
      A t = A s + ∫ r in s..t, b r :=
    (intervalIntegral.integral_add_adjacent_intervals
      (interval_integrable_subwindow hb le_rfl hs (hst.trans ht))
      (interval_integrable_subwindow hb hs hst ht)).symm
  have hmono : MonotoneOn F (Icc 0 T) := by
    intro s hs t ht hst
    rw [splitF hs.1 hst ht.2]
    apply le_add_of_nonneg_right
    apply intervalIntegral.integral_nonneg_of_ae_restrict hst
    filter_upwards [ae_restrict_mem measurableSet_Icc] with r hr
    have hrT : r ∈ Icc 0 T := ⟨hs.1.trans hr.1,hr.2.trans ht.2⟩
    exact mul_nonneg (hb0 r hrT) (he0 r hrT)
  have hnon (t : ℝ) (ht : t ∈ Icc 0 T) : 0 ≤ F t := by
    rw [← hF0]
    exact hmono ⟨le_rfl,hT⟩ ht ht.1
  have hFT : F T = 0 := by
    by_contra hne
    let Z : Set ℝ := Icc 0 T ∩ F ⁻¹' {0}
    have hZclosed : IsClosed Z :=
      hF.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton
    have hZcompact : IsCompact Z :=
      isCompact_Icc.of_isClosed_subset hZclosed inter_subset_left
    have hZnonempty : Z.Nonempty := ⟨0,⟨le_rfl,hT⟩,hF0⟩
    obtain ⟨s,hs,hmax⟩ := hZcompact.exists_isMaxOn hZnonempty continuous_id.continuousOn
    have hsI : s ∈ Icc 0 T := hs.1
    have hs0 : F s = 0 := hs.2
    have hsT : s < T := by
      apply lt_of_le_of_ne hsI.2
      intro h
      exact hne (h ▸ hs0)
    obtain ⟨δ,hδ,hnear⟩ := Metric.continuousOn_iff.mp hA s hsI 1 zero_lt_one
    let q := s + min (δ/2) ((T-s)/2)
    have hp : 0 < min (δ/2) ((T-s)/2) := lt_min (by linarith) (by linarith)
    have hsq : s < q := by dsimp [q]; linarith
    have hqT : q ≤ T := by dsimp [q]; linarith [min_le_right (δ/2) ((T-s)/2)]
    have hqI : q ∈ Icc 0 T := ⟨hsI.1.trans hsq.le,hqT⟩
    have hdist : dist q s < δ := by
      rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr hsq.le)]
      dsimp [q]
      linarith [min_le_left (δ/2) ((T-s)/2)]
    have hsmall : A q - A s < 1 := by
      have hh := hnear q hqI hdist
      rw [Real.dist_eq] at hh
      exact (le_abs_self _).trans_lt hh
    have hprod : IntervalIntegrable (fun r => b r * F q) volume s q :=
      (interval_integrable_subwindow hb hsI.1 hsq.le hqT).mul_const _
    have hle : F q ≤ F q * (A q-A s) := by
      have hi := intervalIntegral.integral_mono_on hsq.le
        (interval_integrable_subwindow hbe hsI.1 hsq.le hqT) hprod
        (fun r hr => by
          have hrI : r ∈ Icc 0 T := ⟨hsI.1.trans hr.1,hr.2.trans hqT⟩
          exact mul_le_mul_of_nonneg_left
            ((hrel r hrI).trans (hmono hrI hqI hr.2)) (hb0 r hrI))
      have hi' : (∫ r in s..q,b r * e r) ≤ (∫ r in s..q,b r) * F q := by
        simpa only [intervalIntegral.integral_mul_const] using hi
      have hfq := splitF hsI.1 hsq.le hqT
      have haq := splitA hsI.1 hsq.le hqT
      rw [hs0,zero_add] at hfq
      have hh : (∫ r in s..q,b r) = A q-A s := by linarith
      rw [← hfq, hh, mul_comm] at hi'
      exact hi'
    have hq0 : F q = 0 := by
      by_contra hqne
      have hpq : 0 < F q := lt_of_le_of_ne (hnon q hqI) (Ne.symm hqne)
      have hlt : F q * (A q-A s) < F q :=
        (mul_lt_mul_of_pos_left hsmall hpq).trans_eq (mul_one _)
      exact (not_lt_of_ge hle) hlt
    have hqZ : q ∈ Z := ⟨hqI,hq0⟩
    exact (not_lt_of_ge (hmax hqZ)) hsq
  intro t ht
  have hz : F t ≤ 0 := by
    rw [← hFT]
    exact hmono ht ⟨hT,le_rfl⟩ ht.2
  exact le_antisymm ((hrel t ht).trans hz) (he0 t ht)

/-- Norm squared of a weakly continuous Hilbert-valued curve is Borel:
it is the supremum of its continuous affine dual lower tests.
No separability assumption is needed for this particular argument. -/
theorem weakNormSq_measurable {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (w : ℝ → E)
    (hw : ∀ v : E, Continuous (fun t => ⟪w t,v⟫_ℝ)) :
    Measurable (fun t => ‖w t‖^2) := by
  apply measurable_of_Iic
  intro c
  have he : (fun t => ‖w t‖^2) ⁻¹' Iic c =
      ⋂ v : E, {t | 2*⟪w t,v⟫_ℝ - ‖v‖^2 ≤ c} := by
    ext t
    simp only [mem_preimage,mem_Iic,mem_iInter,mem_setOf_eq]
    constructor
    · intro h v
      have hs := norm_sub_sq_real (w t) v
      linarith only [h,hs,sq_nonneg ‖w t-v‖]
    · intro h
      specialize h (w t)
      rw [real_inner_self_eq_norm_sq] at h
      linarith
  rw [he]
  exact (isClosed_iInter fun v =>
    isClosed_le ((continuous_const.mul (hw v)).sub continuous_const)
      continuous_const).measurableSet

section Native

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] [TopologicalSpace Ω]
    (M : Space d Ω)

private theorem comparison_horizon_nonneg (n : ℕ) : 0 ≤ horizon n := by
  unfold horizon
  positivity

/-- Borel time totalization of the native relative energy. On the
original window this is exactly the squared L² difference. -/
def comparisonEnergy {ν : ℝ} {a : Field M} {n : ℕ}
    (p : LHPath M ν a) (u : PrefixPath M n) (t : ℝ) : ℝ :=
  ‖p.1 ((projIcc 0 (horizon n) (comparison_horizon_nonneg n) t : Icc 0 (horizon n)) : ℝ)
    - extendPath M u t‖^2

theorem comparisonEnergy_on_window {ν : ℝ} {a : Field M} {n : ℕ}
    (p : LHPath M ν a) (u : PrefixPath M n) (t : ℝ)
    (ht : t ∈ Icc 0 (horizon n)) :
    comparisonEnergy M p u t = ‖p.1 t - extendPath M u t‖^2 := by
  unfold comparisonEnergy
  rw [projIcc_of_mem _ ht]

theorem comparisonEnergy_measurable {ν : ℝ} {a : Field M} {n : ℕ}
    (p : LHPath M ν a) (u : PrefixPath M n) :
    Measurable (comparisonEnergy M p u) := by
  let c (t : ℝ) : ℝ := (projIcc 0 (horizon n) (comparison_horizon_nonneg n) t : ℝ)
  have hc : Continuous c := continuous_subtype_val.comp continuous_projIcc
  have hci : MapsTo c (univ : Set ℝ) (Ici 0) := fun t _ =>
    (projIcc 0 (horizon n) (comparison_horizon_nonneg n) t).2.1
  apply weakNormSq_measurable (fun t => p.1 (c t) - extendPath M u t)
  intro v
  have hp : Continuous (fun t => ⟪p.1 (c t),v⟫_ℝ) :=
    continuousOn_univ.mp ((p.2.weakContinuous v).comp hc.continuousOn hci)
  have hu : Continuous (fun t => ⟪extendPath M u t,v⟫_ℝ) :=
    ((continuous_extendPath M n).comp (continuous_const.prodMk continuous_id)).inner continuous_const
  simpa only [inner_sub_left] using hp.sub hu

variable [MeasurableSpace (Field M)] [BorelSpace (Field M)]

def serrinCoefficient (mid : Field M → ℝ≥0∞) (C ν : ℝ)
    {n : ℕ} (u : PrefixPath M n) (t : ℝ) : ℝ :=
  C * (((mid (extendPath M u t))^2 / ENNReal.ofReal (ν^3)).toReal)

/-- Finite extended action gives an integrable real coefficient.
The a.e. finiteness is established before using toReal. -/
theorem serrinCoefficient_integrable (mid : Field M → ℝ≥0∞)
    (hm : Measurable mid) (C ν : ℝ) {n : ℕ} (u : PrefixPath M n)
    (hfin : pathCost M mid ν u < ⊤) :
    IntegrableOn (serrinCoefficient M mid C ν u) (Icc 0 (horizon n)) := by
  let f (t : ℝ) := (mid (extendPath M u t))^2 / ENNReal.ofReal (ν^3)
  have hf : Measurable f :=
    ((hm.comp ((continuous_extendPath M n).comp
      (continuous_const.prodMk continuous_id)).measurable).pow_const 2).div measurable_const
  have hI : (∫⁻ t in Icc 0 (horizon n),f t) ≠ ⊤ := hfin.ne
  exact (integrable_toReal_of_lintegral_ne_top hf.aemeasurable hI).const_mul C

theorem serrinCoefficient_integral (mid : Field M → ℝ≥0∞)
    (hm : Measurable mid) (C ν : ℝ) {n : ℕ} (u : PrefixPath M n)
    (hfin : pathCost M mid ν u < ⊤) :
    (∫ t in Icc 0 (horizon n),serrinCoefficient M mid C ν u t) =
      C * (pathCost M mid ν u).toReal := by
  let f (t : ℝ) := (mid (extendPath M u t))^2 / ENNReal.ofReal (ν^3)
  have hf : Measurable f :=
    ((hm.comp ((continuous_extendPath M n).comp
      (continuous_const.prodMk continuous_id)).measurable).pow_const 2).div measurable_const
  have hI : (∫⁻ t in Icc 0 (horizon n),f t) ≠ ⊤ := hfin.ne
  unfold serrinCoefficient
  rw [integral_const_mul,integral_toReal hf.aemeasurable (ae_lt_top hf hI)]
  rfl

/-- Native same-trace comparison from the exact finite-action coefficient.
The bound B may be supplied by the initial kinetic energy of the two
paths. The only differential-equation input here is cross-testing. -/
theorem GGH_PREFIX_COMPARISON_OF_RELATIVE_ENERGY
    (mid : Field M → ℝ≥0∞) (hm : Measurable mid)
    {ν C : ℝ} (hC : 0 ≤ C) {a : Field M} {n : ℕ}
    (p : LHPath M ν a) (u : PrefixPath M n)
    (hfin : pathCost M mid ν u < ⊤)
    (hbounded : ∃ B : ℝ, ∀ t ∈ Icc 0 (horizon n),
      comparisonEnergy M p u t ≤ B)
    (hrelative : ∀ t ∈ Icc 0 (horizon n),
      comparisonEnergy M p u t ≤
        ∫ r in (0:ℝ)..t, serrinCoefficient M mid C ν u r * comparisonEnergy M p u r) :
    ∀ t ∈ Icc 0 (horizon n), p.1 t = extendPath M u t := by
  obtain ⟨B,hB⟩ := hbounded
  have he0 (t : ℝ) : 0 ≤ comparisonEnergy M p u t := by
    unfold comparisonEnergy
    positivity
  have hb := serrinCoefficient_integrable M mid hm C ν u hfin
  have hbe : IntegrableOn
      (fun r => serrinCoefficient M mid C ν u r * comparisonEnergy M p u r)
      (Icc 0 (horizon n)) := by
    apply hb.mul_bdd (comparisonEnergy_measurable M p u).aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    simpa only [Real.norm_eq_abs,abs_of_nonneg (he0 t)] using hB t ht
  have hz := integral_relativeEnergy_zero (comparison_horizon_nonneg n) hb hbe
    (fun t _ => mul_nonneg hC ENNReal.toReal_nonneg)
    (fun t _ => he0 t) hrelative
  intro t ht
  have H := hz t ht
  rw [comparisonEnergy_on_window M p u t ht] at H
  exact sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith [norm_nonneg (p.1 t-extendPath M u t)]))

/-- For members of the physical test graph the relative energy is
bounded by four times the original squared L² norm. This is obtained
from the actual native kinetic-energy inequality on each side. -/
theorem comparisonEnergy_bounded_of_graph {S : Type*}
    (datum : S → Field M) (G : Field M → ℝ≥0∞)
    {ν : ℝ} (hν : 0 < ν) {a : S} {n : ℕ}
    (p : LHPath M ν (datum a)) (u : PrefixPath M n)
    (hu : (a,u) ∈ physicalPrefixGraph M datum ν n G) :
    ∀ t ∈ Icc 0 (horizon n),
      comparisonEnergy M p u t ≤ 4*‖datum a‖^2 := by
  intro t ht
  have hp := p.2.energy t ht.1
  have hg0 : 0 ≤ ∫ r in Icc 0 t, dissip M p.2.grad r :=
    integral_nonneg (fun _ => integral_nonneg
      (fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _))
  have hp2 : ‖p.1 t‖^2 ≤ ‖datum a‖^2 :=
    (le_add_of_nonneg_right (mul_nonneg (by positivity) hg0)).trans hp
  have htrace : extendPath M u 0 = datum a := hu.1.1
  have henergy : (a,u) ∈ energyGraph (S:=S) M ν n G := hu.2.2.2
  have hzero : (0:ℝ) ∈ Icc 0 (horizon n) :=
    ⟨le_rfl,comparison_horizon_nonneg n⟩
  have huv : u ∈ intervalEnergySet M n G ν 0 t := by
    unfold energyGraph at henergy
    exact mem_iInter.mp (mem_iInter.mp (mem_iInter.mp henergy ⟨0,hzero⟩) ⟨t,ht⟩) ht.1
  have hu2 : ‖extendPath M u t‖^2 ≤ ‖datum a‖^2 := by
    simpa only [htrace] using huv.1
  rw [comparisonEnergy_on_window M p u t ht]
  have htri := norm_sub_le (p.1 t) (extendPath M u t)
  have hs := pow_le_pow_left₀ (norm_nonneg _) htri 2
  nlinarith only [hs,hp2,hu2,sq_nonneg (‖p.1 t‖-‖extendPath M u t‖)]

/-- Same-datum comparison for the exact graph used by MMSM.
All scalar, Borel, and energy-boundedness hypotheses are derived.
Only the physical cross-testing inequality is supplied externally. -/
theorem GGH_PHYSICAL_PREFIX_COMPARE_OF_CROSS_TEST
    {S : Type*} (datum : S → Field M)
    (mid G : Field M → ℝ≥0∞) (hm : Measurable mid)
    {ν C : ℝ} (hν : 0 < ν) (hC : 0 ≤ C) {a : S} {n : ℕ}
    (p : LHPath M ν (datum a)) (u : PrefixPath M n)
    (hu : (a,u) ∈ finitePrefixGraph M mid ν n (physicalPrefixGraph M datum ν n G))
    (crossTest : ∀ t ∈ Icc 0 (horizon n),
      comparisonEnergy M p u t ≤
        ∫ r in (0:ℝ)..t, serrinCoefficient M mid C ν u r * comparisonEnergy M p u r) :
    ∀ t ∈ Icc 0 (horizon n), p.1 t = extendPath M u t :=
  GGH_PREFIX_COMPARISON_OF_RELATIVE_ENERGY M mid hm hC p u hu.2
    ⟨4*‖datum a‖^2,comparisonEnergy_bounded_of_graph M datum G hν p u hu.1⟩ crossTest

end Native

#check @GGH_PHYSICAL_PREFIX_COMPARE_OF_CROSS_TEST
#check @serrin_young_absorb
#check @integral_relativeEnergy_zero
#check @serrinCoefficient_integral
#check @GGH_PREFIX_COMPARISON_OF_RELATIVE_ENERGY

end
end AttackOnStokes.Bridges.DimensionalGGHMMSM.O5
