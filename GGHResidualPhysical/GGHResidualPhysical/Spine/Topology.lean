import GGHResidualPhysical.Spine.Window
import GGHResidualPhysical.Spine.Quant

/-! Continuity in the initial datum. The same force is used on both sides.
This supplies measurability for the finite-measure criterion. -/
noncomputable section
namespace GGHResidualPhysical
open GGHResidualCH GGHResidualCH.Window Set MeasureTheory Filter
open scoped Topology
set_option autoImplicit false

open scoped ENNReal
variable {S H W Z : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]

namespace Scale
variable {X : Scale S H W Z} {a : S} {n : ℕ} {t s : ℝ}
  {i j : Option (ℝ → Z)} {v w : Trace H}

variable [CompleteSpace H] (F : X.Forms) (R : X.LinearTheory)

def distanceBound (X : Scale S H W Z) (F : X.Forms) (t : ℝ) (v : Trace H) (a b : S) :=
  ‖X.data b - X.data a‖^2 * Real.exp (F.C * (t + v.energy))

include R in
theorem stability (hv : X.Lift a n t i v) (b : S)
    (hi : ‖X.data b - X.data a‖^2 < 1)
    (hd : X.distanceBound F t v a b < 1) :
    ∃ w, X.Lift b n t i w ∧ ∀ x ∈ Icc 0 t, v.gap w x ≤ X.distanceBound F t v a b := by
  have he (x : ℝ) : ‖windowForce n i x - windowForce n i x‖ ^ 2 =
      ‖windowForce n (none : Option (ℝ → Z)) x‖ ^ 2 := by rw [sub_self]; rfl
  have close (s : ℝ) (hs : s ≤ t) (w : Trace H) (hw : X.Lift b n s i w) :
      ∀ x ∈ Icc 0 s, v.gap w x ≤ X.distanceBound F t v a b := by
    have hz : v.gap w 0 = ‖X.data b - X.data a‖^2 := by rw [Trace.gap, hw.initial, hv.initial]
    have bound (x : ℝ) (hx : x ∈ Icc 0 s) (h : ∀ y ∈ Icc 0 x, v.gap w y ≤ 1) :
        v.gap w x ≤ X.distanceBound F t v a b := by
      have hh := F.compare_data hv hw hs he hx h
      simpa [hz, windowForce, clean, prescribed, distanceBound] using hh
    have hall : ∀ x ∈ Icc 0 s, v.gap w x ≤ 1 := by
      by_contra hn
      obtain ⟨x, hx, h1, hm⟩ := contact_below (v.contGap w) (hz.trans_lt hi) hw.1 hn
      exact hd.not_ge (h1.ge.trans (bound x (Ioc_subset_Icc_self hx) hm))
    exact fun x hx => bound x hx (fun y hy => hall y ⟨hy.1, hy.2.trans hx.2⟩)
  have hB (s : ℝ) (hs : s ≤ t) (w : Trace H) (hw : X.Lift b n s i w) :
      w.Y s ≤ 2 * v.peak + 2 := by
    have hy := v.y_le (show s ∈ Icc 0 v.b from ⟨hw.1.le, hs.trans hv.tag.ge⟩)
    exact (v.close_bound w s ((close s hs w hw s ⟨hw.1.le, le_rfl⟩).trans hd.le)).trans
      (by linarith only [hy])
  obtain ⟨w, hw⟩ := reach (localSteps_of_linear R) b n i _ hv.1 hv.2.1 hB
  exact ⟨w, hw, close t le_rfl w hw⟩

def energyCap (v : Trace H) (t d : ℝ) :=
  v.energy + t * (2 * Real.sqrt v.peak * Real.sqrt d + d)

theorem energy_cap {d : ℝ} (hv : v.b = t) (hw : w.b = t)
    (h : ∀ x ∈ Icc 0 t, v.gap w x ≤ d) : w.energy ≤ energyCap v t d := by
  have ht := v.pos.le.trans_eq hv
  let c := 2 * Real.sqrt v.peak * Real.sqrt d + d
  have hi : IntervalIntegrable v.Y volume 0 t := v.contY.intervalIntegrable _ _
  have hj : IntervalIntegrable (fun _ => c) volume 0 t := intervalIntegrable_const
  have hu : (∫ x in (0:ℝ)..t, w.Y x) ≤ ∫ x in (0:ℝ)..t, v.Y x + c := by
    apply intervalIntegral.integral_mono_on ht (w.contY.intervalIntegrable _ _) (hi.add hj)
    intro x hx
    have hg : ‖w.u x - v.u x‖^2 ≤ d := h x hx
    have hs : ‖v.u x‖ ≤ Real.sqrt v.peak :=
      Real.le_sqrt_of_sq_le (v.y_le (x := x) (by rw [hv]; exact hx))
    have hh := mul_le_mul hs (Real.le_sqrt_of_sq_le hg) (norm_nonneg _) (Real.sqrt_nonneg _)
    unfold c Trace.Y
    nlinarith only [hh, hg, pow_le_pow_left₀ (norm_nonneg _)
      (norm_le_norm_sub_add (w.u x) (v.u x)) 2]
  rw [intervalIntegral.integral_add hi hj, intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hu
  unfold energyCap Trace.energy
  rw [hw, hv]
  exact hu

variable [TopologicalSpace S] (hc : Continuous X.data)

include hc in
theorem near_data (a : S) (t : ℝ) (v : Trace H) :
    ∀ᶠ b in 𝓝 a, ‖X.data b - X.data a‖^2 < 1 ∧ X.distanceBound F t v a b < 1 := by
  have hf : Continuous (fun b => ‖X.data b - X.data a‖^2) := (hc.sub continuous_const).norm.pow 2
  have hd : Continuous (X.distanceBound F t v a) := hf.mul continuous_const
  have hi : ‖X.data a - X.data a‖^2 < 1 := by simp
  have he : X.distanceBound F t v a a < 1 := by simp [distanceBound]
  exact ((hf.tendsto a).eventually (Iio_mem_nhds hi)).and
    ((hd.tendsto a).eventually (Iio_mem_nhds he))

include hc in
theorem open_survival (n : ℕ) : IsOpen {a | Survives (model F R) a n} := by
  apply isOpen_iff_mem_nhds.mpr
  rintro a ⟨v, hv⟩
  filter_upwards [near_data F hc a (horizon n) v] with b hb
  obtain ⟨w, hw, _⟩ := stability F R hv b hb.1 hb.2
  exact ⟨w, hw⟩

include hc in
theorem open_pass (n : ℕ) (r : ℝ → Z) :
    IsOpen {a | Quant.Q (model F R) (2 * F.C) a n r < 1} := by
  let P := model F R
  let t := horizon n
  let q := fun E => boundQ (2 * F.C) t E (mass n r)
  apply isOpen_iff_mem_nhds.mpr
  intro a ha
  change Quant.Q P (2 * F.C) a n r < 1 at ha
  obtain ⟨v, hv⟩ : ∃ v, P.lift a n t (some r) v := by
    by_contra h
    rw [Quant.Q_missing P h] at ha
    exact ha.not_ge le_top
  rw [Quant.Q_eq P hv, ENNReal.ofReal_lt_one] at ha
  have href : X.Lift a n t (some r) v := hv
  have hq : Continuous (fun b => q (energyCap v t (X.distanceBound F t v a b))) := by
    unfold q boundQ energyCap distanceBound
    fun_prop
  have hpass : q (energyCap v t (X.distanceBound F t v a a)) < 1 := by
    simpa [energyCap, distanceBound] using (show q (Trace.energy v) < 1 from ha)
  filter_upwards [near_data F hc a t v, (hq.tendsto a).eventually (Iio_mem_nhds hpass)] with b hb hp
  obtain ⟨w, hw, he⟩ := stability F R href b hb.1 hb.2
  change Quant.Q P (2 * F.C) b n r < 1
  have hw' : P.lift b n (horizon n) (some r) w := hw
  rw [Quant.Q_eq P hw', ENNReal.ofReal_lt_one]
  have hC := mul_pos two_pos F.Cpos
  have hle := energy_cap href.tag hw.tag he
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left (add_le_add le_rfl hle) hC.le))
      (mul_nonneg hC.le (mass_pos n r))) hp

include hc in
theorem test_law [MeasurableSpace S] [BorelSpace S] (μ : Measure S) [IsFiniteMeasure μ]
    {g : ℕ → ℝ → Z} (hg : Tendsto (fun j => budget (g j)) atTop (𝓝 0)) (n : ℕ) :
    let P := model F R
    MeasurableSet {a | ¬ Survives P a n} ∧
    Tendsto (fun j => μ (Quant.failedTest P g n j)) atTop (𝓝 (μ {a | ¬ Survives P a n})) ∧
    μ {a | ¬ Survives P a n} = ⨅ j, μ (Quant.failedTest P g n j) := by
  apply Quant.bx18_measure (model F R) μ hg n (fun _ _ v _ => Trace.energy_nonneg v)
  intro j
  have h := (open_pass F R hc n (g j)).isClosed_compl.measurableSet
  change MeasurableSet {a | 1 ≤ Quant.Q (model F R) (2 * F.C) a n (g j)}
  simpa only [Set.compl_setOf, not_lt] using h

end Scale
end GGHResidualPhysical
end
