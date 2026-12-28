import GGHResidualPhysical.main
import MMSMPhysical.CXCore.main
import MMSMPhysical.LocalNative.Spine.PeriodicBounds
import MMSMPhysical.LocalNative.Deterministic.PW.main

/-!
# BX15–BX17. Comparison with the registered native flow

The analytic input is local. On a closed subinterval of an existing
classical solution one must construct a chart representative and identify
the squared critical norm with the native charge. Strict survival, equality
of actions and identification of the selected traces are conclusions.

Rational subintervals suffice. The model's restriction and uniqueness
fields compare the costs on all of them with one full cost. Their directed
supremum bounds the actual native integral, even at a terminal cut.
-/

noncomputable section
namespace GGHResidualPhysical.Native

open BTierLeanTreeMirror MMSMQuantumExclusion MeasureTheory Set
open GGHResidualCH MMSMPhysical
open scoped ENNReal

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
set_option maxRecDepth 4000

variable {i : MMSM.Case} {ν : MMSM.RealViscosity}
variable {V W Z : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
  [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]

def flow (i : MMSM.Case) (ν : MMSM.RealViscosity) : MMSMPhysical.Flow i ν :=
  LocalNative.Deterministic.PW.analysis.nativeFlows i ν

def action (i : MMSM.Case) (ν : MMSM.RealViscosity) (n : ℕ) (a : Data i) : ℝ≥0∞ :=
  (flow i ν).evolution.action ν n a

theorem finite_action (i : MMSM.Case) (ν : MMSM.RealViscosity) (n : ℕ) (a : Data i) :
    action i ν n a ≠ ∞ ↔ ((n + 1 : ℕ) : ℝ≥0∞) < CXCore.duration i ν a :=
  LocalNative.Deterministic.PW.analysis.finite_action i ν n a

/-- Only compact restrictions of solutions on strictly larger open-ended
windows enter. In the torus cell, Solves is Periodic.ClassicalOn. -/
def ClassicalRestriction (C : Chart (Data i) V W Z) (G : GGHResidualCH.Graph W Z)
    (ν : MMSM.RealViscosity) : Prop :=
  ∀ (a : Data i) (n : ℕ) (h b : ℝ) (u : ℝ → SpaceField i) (p : ℝ → ScalarField i),
    0 < h → h ≤ Window.horizon n → h < b → Solves i ν a u p b →
      ∃ w, C.solves G a n h none w ∧ ContinuousOn (C.critical w) (Icc 0 h) ∧
        ∀ x ∈ Icc 0 h, charge i (u x) = ENNReal.ofReal ((C.critical w x)^2)

section Torus
open ModifiedNSE
variable {d : ℕ}

theorem q_eq (k : Mode d) :
    Lattice.q k = 2 * Real.pi * Real.sqrt (latticeSq k : ℝ) := by
  have e : (∑ j, (k j : ℝ)^2) = (latticeSq k : ℝ) := by simp [latticeSq]
  have he : (∑ j, Lattice.freq k j ^ 2) = (2 * Real.pi)^2 * (latticeSq k : ℝ) := by
    rw [← e, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => mul_pow (2 * Real.pi) (k j : ℝ) 2
  rw [Lattice.q, he, Real.sqrt_mul (sq_nonneg (2 * Real.pi)),
    Real.sqrt_sq (show 0 ≤ 2 * Real.pi by positivity)]

theorem crit_eq_frequencyWeight (k : Mode d) : Lattice.crit k = frequencyWeight k := by
  rw [Lattice.crit, q_eq, frequencyWeight]

/-- The native coefficient uses normalized Haar measure. Its zero mode is
removed independently of the exponent of the homogeneous weight. -/
def modeEnergy (u : Physical.Field d) (k : Mode d) : ℝ :=
  if k = 0 then 0 else ∑ j : Fin d, Lattice.crit k * Complex.normSq (Physical.coeff u k j)

def torusChi (u : Physical.Field d) : ℝ := Real.sqrt (∑' k, modeEnergy u k)

/-- The mean-free series used by the countable convolution estimates. -/
def series (u : Physical.Field d) : Lattice.Series d :=
  fun k => if k = 0 then 0 else WithLp.toLp 2 (Physical.coeff u k)

theorem series_zero (u : Physical.Field d) : series u 0 = 0 := if_pos rfl

theorem modeEnergy_eq (u : Physical.Field d) (k : Mode d) :
    modeEnergy u k = Lattice.crit k * ‖series u k‖ ^ 2 := by
  by_cases hk : k = 0
  · simp [modeEnergy, series, hk]
  · rw [modeEnergy, if_neg hk, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro j _
    rw [series, if_neg hk]
    change Lattice.crit k * Complex.normSq (Physical.coeff u k j) =
      Lattice.crit k * ‖Physical.coeff u k j‖ ^ 2
    rw [Complex.normSq_eq_norm_sq]

theorem pressure_symbol (k : Mode d) (p : ℂ) :
    (Lattice.plane k).starProjection ((Complex.I * p) • Lattice.wave k) = 0 := by
  have hw : (Lattice.plane k).starProjection (Lattice.wave k) = 0 :=
    Submodule.starProjection_orthogonalComplement_singleton_eq_zero
      (𝕜 := ℂ) (Lattice.wave k)
  rw [map_smul, hw, smul_zero]

/-- The native equation has a derivative within the nonnegative axis.
This gives its ordinary form at every interior time. -/
theorem equation_interior {a : Physical.Field d} {u : Physical.Velocity d}
    {p : Periodic.Pressure d} {b t : ℝ} (hs : Periodic.ClassicalOn ν.val a u p b)
    (ht : t ∈ Ioo 0 b) (x : Periodic.Torus d) (j : Fin d) :
    deriv (fun r : ℝ => u r x j) t +
      (∑ l, u t x l * Periodic.coordinateDerivative (fun y => u t y j) l x) +
      Periodic.coordinateDerivative (p t) j x =
      ν.val * ∑ l, Periodic.coordinateDerivative (fun y =>
        Periodic.coordinateDerivative (fun z => u t z j) l y) l x := by
  have he := hs.equation t ⟨ht.1.le, ht.2⟩ x j
  rwa [derivWithin_of_mem_nhds (Ici_mem_nhds ht.1)] at he

theorem modeEnergy_nonneg (u : Physical.Field d) (k : Mode d) : 0 ≤ modeEnergy u k := by
  unfold modeEnergy
  split
  · exact le_rfl
  · rw [crit_eq_frequencyWeight]
    exact Finset.sum_nonneg fun _ _ =>
      mul_nonneg (frequencyWeight_nonneg k) (Complex.normSq_nonneg _)

theorem modeEnergy_finset (u : Physical.Field d) (s : Finset (Mode d)) :
    ∑ k ∈ s, modeEnergy u k = spectralSquare (s.erase 0) (Physical.coeff u) := by
  rw [← Finset.sum_erase s (show modeEnergy u 0 = 0 by simp [modeEnergy])]
  unfold spectralSquare
  refine Finset.sum_congr rfl ?_
  intro k hk
  rw [modeEnergy, if_neg (Finset.mem_erase.mp hk).1, crit_eq_frequencyWeight]

/-- Parseval bounds from the physical project give summability on every
admissible slice, before any use of the continuation criterion. -/
theorem summable_modeEnergy (u : Physical.Field d) (hu : Periodic.Admissible u) :
    Summable (modeEnergy u) := by
  let v : TorusCore d := ⟨u, hu⟩
  exact summable_of_sum_le (f := modeEnergy u) (fun k => modeEnergy_nonneg u k)
    (fun s => (modeEnergy_finset u s).le.trans (LocalNative.spectral_le_levels v (s.erase 0)))

theorem hasSum_critical_series (u : Physical.Field d) (hu : Periodic.Admissible u) :
    HasSum (fun k => Lattice.crit k * ‖series u k‖ ^ 2) ((torusChi u)^2) := by
  have he : (fun k => Lattice.crit k * ‖series u k‖ ^ 2) = modeEnergy u :=
    funext fun k => (modeEnergy_eq u k).symm
  rw [he, torusChi, Real.sq_sqrt (tsum_nonneg (modeEnergy_nonneg u))]
  exact (summable_modeEnergy u hu).hasSum

theorem bound_critical_series (u : Physical.Field d) (hu : Periodic.Admissible u) :
    Lattice.Bound Lattice.crit (series u) ((torusChi u)^2) := by
  have hs := hasSum_critical_series u hu
  exact ⟨hs.summable, hs.tsum_eq.le⟩

/-- Equation (20) for every admissible physical field. -/
theorem charge_eq_torusChi (u : Physical.Field d) (hu : Periodic.Admissible u) :
    Physical.charge u = ENNReal.ofReal ((torusChi u)^2) := by
  have hs := summable_modeEnergy u hu
  rw [torusChi, Real.sq_sqrt (tsum_nonneg (modeEnergy_nonneg u))]
  apply le_antisymm
  · apply Physical.charge_le_iff.mpr
    intro s
    rw [← modeEnergy_finset]
    exact ENNReal.ofReal_le_ofReal (sum_le_hasSum s (fun k _ => modeEnergy_nonneg u k) hs.hasSum)
  · by_cases ht : Physical.charge u = ∞
    · rw [ht]
      exact le_top
    · apply (ENNReal.ofReal_le_iff_le_toReal ht).mpr
      apply hs.tsum_le_of_sum_le
      intro s
      rw [modeEnergy_finset]
      exact (ENNReal.ofReal_le_iff_le_toReal ht).mp (Physical.partial_charge_le u s)

/-- The torus input can be verified just on interior time slices. There is
no pressure term in the projected equation. The critical norm is specified
by the real Fourier series, without an extended charge hypothesis. -/
theorem classicalRestriction_of_torus {D : {m : ℕ // 2 ≤ m}}
    {C : Chart (Data (D, .torus)) V W Z} {G : GGHResidualCH.Graph W Z}
    (project : ∀ (a : TorusCore D.val) (n : ℕ) (h b : ℝ) (u : Physical.Velocity D.val)
      (p : Periodic.Pressure D.val), 0 < h → h ≤ Window.horizon n → h < b →
      Periodic.ClassicalOn ν.val (periodicInput (d := D.val) a) u p b →
      ∃ w, C.eligible h w ∧ C.state w 0 = C.embed a ∧
        (∀ x ∈ Ioo 0 h, G.D (C.high w x) = C.state w x ∧
          deriv (C.state w) x + G.L (C.high w x) + G.B (C.high w x) (C.high w x) = 0) ∧
        ContinuousOn (C.critical w) (Icc 0 h) ∧
        ∀ x ∈ Icc 0 h, C.critical w x = torusChi (u x)) :
    ClassicalRestriction (i := (D, .torus)) C G ν := by
  intro a n h b u p hh hn hb hs
  have sol : Periodic.ClassicalOn ν.val (periodicInput (d := D.val) a) u p b := hs
  obtain ⟨w, hw, h0, he, hc, hq⟩ := project a n h b u p hh hn hb sol
  refine ⟨w, ⟨hw, h0, ?_⟩, hc, ?_⟩
  · filter_upwards [ae_restrict_mem (show MeasurableSet (Ioc 0 h) from measurableSet_Ioc),
      Measure.ae_ne (volume.restrict (Ioc 0 h)) h] with x hx hne
    exact he x ⟨hx.1, lt_of_le_of_ne hx.2 hne⟩
  · intro x hx
    rw [hq x hx]
    exact charge_eq_torusChi (u x) (LocalNative.admissible_at sol ⟨hx.1, hx.2.trans_lt hb⟩)

end Torus

variable {P : Window.Model (Data i) (ℝ → Z) budget}
  {C : Chart (Data i) P.Path W Z} {G : GGHResidualCH.Graph W Z}

/-- BX15. The native velocity and pressure solve on an actual larger
window. No extension of the chart path past its endpoint is used. -/
theorem bx15 (H : Matches P C G ν.val) (R : ClassicalRestriction C G ν)
    (a : Data i) (n : ℕ) {h : ℝ} (hh : 0 < h) (hn : h ≤ Window.horizon n)
    (ht : ENNReal.ofReal h < CXCore.duration i ν a) :
    ∃ w, P.lift a n h none w ∧ ContinuousOn (C.critical w) (Icc 0 h) ∧
      ∀ x ∈ Icc 0 h, charge i ((flow i ν).velocity a x) =
        ENNReal.ofReal ((C.critical w x)^2) := by
  obtain ⟨I, hI⟩ : ∃ I : CXCore.Window i ν a, ENNReal.ofReal h < ENNReal.ofReal I.val :=
    lt_iSup_iff.mp ht
  have hb := (ENNReal.ofReal_lt_ofReal_iff I.property.1).mp hI
  have hs : Solves i ν a ((flow i ν).velocity a) ((flow i ν).pressure a) I.val :=
    LocalNative.Deterministic.PW.analysis.theory.windows.compatible
      i ν a I I.val I.property.1 le_rfl
  obtain ⟨w, hw, hc, hq⟩ := R a n h I.val _ _ hh hn hb hs
  exact ⟨w, (H.lifts a n h none w hh hn (by simp [AllowedInput])).mpr hw, hc, hq⟩

private def cut (i : MMSM.Case) (ν : MMSM.RealViscosity) (a : Data i) (h : ℝ) :
    ℝ → ℝ≥0∞ :=
  (Ico 0 h).indicator (fun x => (flow i ν).evolution.criticalNorm a x ^ 4)

/-- Identification on each strict prefix, including the viscosity factor.
The endpoint switch from Ico to Ioc uses atomlessness of time. -/
private theorem cut_cost (H : Matches P C G ν.val) (R : ClassicalRestriction C G ν)
    (a : Data i) (n : ℕ) {h : ℝ} (hh : 0 < h) (hn : h ≤ Window.horizon n)
    (ht : ENNReal.ofReal h < CXCore.duration i ν a) :
    Measurable (cut i ν a h) ∧ ∃ w, P.lift a n h none w ∧
      ((ENNReal.ofReal ν.val)^3)⁻¹ * (∫⁻ x, cut i ν a h x) =
        ENNReal.ofReal (P.action w) := by
  classical
  obtain ⟨w, hw, hc, hq⟩ := bx15 H R a n hh hn ht
  let f : ℝ → ℝ := fun x => (C.critical w x)^4
  let g : ℝ → ℝ≥0∞ := fun x => ENNReal.ofReal (f x)
  have hf : ContinuousOn f (Icc 0 h) := hc.pow 4
  have hg : ContinuousOn g (Ico 0 h) :=
    ENNReal.continuous_ofReal.comp_continuousOn (hf.mono Ico_subset_Icc_self)
  have e : cut i ν a h = (Ico 0 h).indicator g := by
    funext x
    unfold cut
    by_cases hx : x ∈ Ico 0 h
    · rw [indicator_of_mem hx, indicator_of_mem hx, (flow i ν).critical_fourth,
        hq x ⟨hx.1, hx.2.le⟩, ← ENNReal.ofReal_pow (sq_nonneg _) 2]
      exact congrArg ENNReal.ofReal (pow_mul (C.critical w x) 2 2).symm
    · rw [indicator_of_notMem hx, indicator_of_notMem hx]
  rw [e]
  refine ⟨?_, w, hw, ?_⟩
  · have ep : (Ico 0 h).indicator g = (Ico 0 h).piecewise g (fun _ => 0) := by
      funext x
      by_cases hx : x ∈ Ico 0 h
      · rw [indicator_of_mem hx, piecewise_eq_of_mem _ _ _ hx]
      · rw [indicator_of_notMem hx, piecewise_eq_of_notMem _ _ _ hx]
    rw [ep]
    exact hg.measurable_piecewise continuousOn_const measurableSet_Ico
  · have hi : Integrable f (volume.restrict (Ioc 0 h)) :=
      hf.integrableOn_Icc.mono_set Ioc_subset_Icc_self
    have hp : 0 ≤ᵐ[volume.restrict (Ioc 0 h)] f :=
      Filter.Eventually.of_forall fun x => by
        change 0 ≤ (C.critical w x)^4
        positivity
    rw [H.action a n h none w hh hn (by simp [AllowedInput]) hw, Chart.cost,
      intervalIntegral.integral_of_le hh.le,
      ENNReal.ofReal_mul (inv_nonneg.mpr (pow_nonneg ν.property.le 3)),
      ENNReal.ofReal_inv_of_pos (pow_pos ν.property 3), ENNReal.ofReal_pow ν.property.le,
      lintegral_indicator measurableSet_Ico, restrict_Ico_eq_restrict_Ioc]
    exact congrArg (fun z => ((ENNReal.ofReal ν.val)^3)⁻¹ * z)
      (ofReal_integral_eq_lintegral_ofReal hi hp).symm

private theorem cast_horizon (n : ℕ) : Window.horizon n = ((n + 1 : ℕ) : ℝ) := by
  simp [Window.horizon]

private theorem ofReal_horizon (n : ℕ) :
    ENNReal.ofReal (Window.horizon n) = ((n + 1 : ℕ) : ℝ≥0∞) := by
  rw [cast_horizon, ENNReal.ofReal_natCast]

private theorem cut_mono (i : MMSM.Case) (ν : MMSM.RealViscosity) (a : Data i)
    {h b : ℝ} (hle : h ≤ b) : cut i ν a h ≤ cut i ν a b := by
  intro x
  unfold cut
  by_cases hx : x ∈ Ico 0 h
  · have hx' : x ∈ Ico 0 b := ⟨hx.1, hx.2.trans_le hle⟩
    simp only [indicator_of_mem hx, indicator_of_mem hx', le_refl]
  · rw [indicator_of_notMem hx]
    exact bot_le

/-- A stronger integral comparison than a bound by the supremum of
the critical norm. Each truncated cost is bounded by the full cost,
without assuming a pointwise restriction law for abstract paths. -/
theorem action_le (H : Matches P C G ν.val) (R : ClassicalRestriction C G ν)
    {a : Data i} {n : ℕ} {v : P.Path} (hv : P.lift a n (Window.horizon n) none v) :
    action i ν n a ≤ ENNReal.ofReal (P.action v) := by
  classical
  let J := {q : ℚ // 0 < (q : ℝ) ∧ (q : ℝ) ≤ Window.horizon n ∧
    ENNReal.ofReal q < CXCore.duration i ν a}
  let f : J → ℝ → ℝ≥0∞ := fun j => cut i ν a j.val
  have hm : ∀ j, Measurable (f j) := fun j =>
    (cut_cost H R a n j.property.1 j.property.2.1 j.property.2.2).1
  have hd : Directed (· ≤ ·) f := by
    intro j k
    rcases le_total (j.val : ℝ) (k.val : ℝ) with h | h
    · exact ⟨k, cut_mono i ν a h, le_rfl⟩
    · exact ⟨j, le_rfl, cut_mono i ν a h⟩
  have bound : ∀ j, ((ENNReal.ofReal ν.val)^3)⁻¹ * (∫⁻ x, f j x) ≤
      ENNReal.ofReal (P.action v) := by
    intro j
    obtain ⟨w, hw, he⟩ :=
      (cut_cost H R a n j.property.1 j.property.2.1 j.property.2.2).2
    obtain ⟨z, hz, hzv⟩ := P.restrict a n none v j.val hv j.property.1 j.property.2.1
    rw [P.unique a n _ none w z hw hz] at hzv
    exact he.le.trans (ENNReal.ofReal_le_ofReal hzv)
  let U := (flow i ν).evolution
  have hdom : (∫⁻ x, if U.active n a x then U.criticalNorm a x ^ 4 else 0) ≤
      ∫⁻ x, ⨆ j, f j x := by
    apply lintegral_mono
    intro x
    change (if U.active n a x then U.criticalNorm a x ^ 4 else 0) ≤ ⨆ j, f j x
    by_cases hx : U.active n a x
    · rw [if_pos hx]
      have hxn : x < Window.horizon n := by rw [cast_horizon]; exact hx.2.1
      have hxt : ENNReal.ofReal x < CXCore.duration i ν a := hx.2.2
      obtain ⟨b, _, hxb, hbt⟩ := ENNReal.lt_iff_exists_real_btwn.mp hxt
      have hb : 0 < b := ENNReal.ofReal_pos.mp (lt_of_le_of_lt bot_le hxb)
      have hlt : x < b := (ENNReal.ofReal_lt_ofReal_iff hb).mp hxb
      obtain ⟨q, hxq, hq⟩ := exists_rat_btwn (lt_min hxn hlt)
      have hqn : (q : ℝ) ≤ Window.horizon n := hq.le.trans (min_le_left _ _)
      have hqb : (q : ℝ) ≤ b := hq.le.trans (min_le_right _ _)
      let j : J := ⟨q, hx.1.trans_lt hxq, hqn,
        (ENNReal.ofReal_le_ofReal hqb).trans_lt hbt⟩
      refine le_iSup_of_le j ?_
      change U.criticalNorm a x ^ 4 ≤ cut i ν a (q : ℝ) x
      simp only [cut, indicator_of_mem (show x ∈ Ico 0 (q : ℝ) from ⟨hx.1, hxq⟩), U, le_refl]
    · rw [if_neg hx]
      exact bot_le
  change ((ENNReal.ofReal ν.val)^3)⁻¹ *
    (∫⁻ x, if U.active n a x then U.criticalNorm a x ^ 4 else 0) ≤ _
  refine (mul_le_mul_of_nonneg_left hdom
    (show 0 ≤ ((ENNReal.ofReal ν.val)^3)⁻¹ from bot_le)).trans ?_
  rw [lintegral_iSup_directed_of_measurable hm hd, ENNReal.mul_iSup]
  exact iSup_le bound

/-- BX16. Equality of the lifetime with the horizon forces failure of
closed survival. No solution is evaluated at the maximal lifetime. -/
theorem bx16 (H : Matches P C G ν.val) (R : ClassicalRestriction C G ν)
    (a : Data i) (n : ℕ) :
    Window.Survives P a n ↔ ((n + 1 : ℕ) : ℝ≥0∞) < CXCore.duration i ν a := by
  constructor
  · rintro ⟨v, hv⟩
    exact (finite_action i ν n a).mp
      (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (action_le H R hv))
  · intro ht
    rw [← ofReal_horizon] at ht
    obtain ⟨w, hw, _⟩ := bx15 H R a n (Window.horizon_pos n) le_rfl ht
    exact ⟨w, hw⟩

theorem action_top_iff (H : Matches P C G ν.val) (R : ClassicalRestriction C G ν)
    (a : Data i) (n : ℕ) :
    action i ν n a = ∞ ↔ ¬ Window.Survives P a n := by
  rw [bx16 H R, ← finite_action, not_ne_iff]

/-- Equation (23). Once strict survival is known, the full closed
chart cost agrees exactly with the extended native action. -/
theorem action_eq (H : Matches P C G ν.val) (R : ClassicalRestriction C G ν)
    {a : Data i} {n : ℕ} {v : P.Path} (hv : P.lift a n (Window.horizon n) none v) :
    action i ν n a = ENNReal.ofReal (P.action v) := by
  classical
  have ht := (bx16 H R a n).mp ⟨v, hv⟩
  have ht' : ENNReal.ofReal (Window.horizon n) < CXCore.duration i ν a := by
    rwa [ofReal_horizon]
  obtain ⟨w, hw, he⟩ := (cut_cost H R a n (Window.horizon_pos n) le_rfl ht').2
  rw [P.unique a n _ none v w hv hw] at he
  let U := (flow i ν).evolution
  have e : (fun x => if U.active n a x then U.criticalNorm a x ^ 4 else 0) =
      cut i ν a (Window.horizon n) := by
    funext x
    unfold cut
    by_cases hx : x ∈ Ico 0 (Window.horizon n)
    · have hxn : x < ((n + 1 : ℕ) : ℝ) := by rw [← cast_horizon]; exact hx.2
      have ha : U.active n a x :=
        ⟨hx.1, hxn, (ENNReal.ofReal_le_ofReal hx.2.le).trans_lt ht'⟩
      rw [if_pos ha, indicator_of_mem hx]
    · have ha : ¬ U.active n a x := by
        intro h
        apply hx
        rw [cast_horizon]
        exact ⟨h.1, h.2.1⟩
      rw [if_neg ha, indicator_of_notMem hx]
  change ((ENNReal.ofReal ν.val)^3)⁻¹ *
    (∫⁻ x, if U.active n a x then U.criticalNorm a x ^ 4 else 0) = _
  rw [e]
  exact he

variable {Γ : Set (ℝ → Z)}

/-- BX17. The divergent forced-history test detects infinite action. -/
theorem bx17 (H : Matches P C G ν.val) (R : ClassicalRestriction C G ν)
    (ha : Window.Accum budget Γ) (a : Data i) (n : ℕ) :
    Window.Diverges P Γ a n ↔ action i ν n a = ∞ :=
  (Window.divergence_iff P ha a n).trans (action_top_iff H R a n).symm

theorem diverges_iff (H : Matches P C G ν.val) (R : ClassicalRestriction C G ν)
    (ha : Window.Accum budget Γ) (a : Data i) (n : ℕ) :
    Window.Diverges P Γ a n ↔ CXCore.duration i ν a ≤ ((n + 1 : ℕ) : ℝ≥0∞) := by
  rw [Window.divergence_iff P ha, bx16 H R, not_lt]

theorem selected_eq (H : Matches P C G ν.val) (R : ClassicalRestriction C G ν)
    (ha : Window.Accum budget Γ) :
    (Window.Res P Γ)ᶜ = (LocalNative.Deterministic.PW.analysis.selected i ν).admitted := by
  let A := LocalNative.Deterministic.PW.analysis
  apply Window.bx16_selected P ha
  intro a
  change a ∈ (A.selected i ν).admitted ↔ _
  rw [A.trace_windows, mem_iInter]
  exact forall_congr' fun n => (A.finite_action i ν n a).trans (bx16 H R a n).symm

theorem regular_eq (H : Matches P C G ν.val) (R : ClassicalRestriction C G ν)
    (ha : Window.Accum budget Γ) : (Window.Res P Γ)ᶜ = Regular i ν :=
  (selected_eq H R ha).trans (LocalNative.Deterministic.PW.analysis.trace_eq i ν)

theorem lifetime_eq (H : Matches P C G ν.val) (R : ClassicalRestriction C G ν)
    (ha : Window.Accum budget Γ) :
    (Window.Res P Γ)ᶜ = {a | CXCore.duration i ν a = ∞} :=
  (regular_eq H R ha).trans (flow i ν).regular_eq

theorem chart_eq (H : Matches P C G ν.val) (R : ClassicalRestriction C G ν)
    (hc : ∀ r ∈ Γ, ContinuousOn r unitTimes) (ha : Window.Accum budget Γ) :
    (C.exceptional G ν.val Γ)ᶜ = Regular i ν := by
  rw [H.exceptional_eq hc, regular_eq H R ha]

/-- The direct implication holds for arbitrary families, including
an empty one. Accumulation is needed only for the reverse implication. -/
theorem regular_of_not_res (H : Matches P C G ν.val) (R : ClassicalRestriction C G ν)
    {a : Data i} (h : a ∉ Window.Res P Γ) : a ∈ Regular i ν := by
  rw [(flow i ν).regular_eq, (flow i ν).evolution.regular_iff_windows]
  intro n
  apply (bx16 H R a n).mp
  by_contra hn
  apply h
  refine ⟨n, ?_⟩
  intro M _
  obtain ⟨δ, hd, he⟩ := Window.bx15_infinite P hn M
  exact ⟨δ, hd, fun r _ => he r⟩

end GGHResidualPhysical.Native
end
