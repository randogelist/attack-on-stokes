import Integration.Native
import GGHResidualPhysical.Spine.Window

/-!
# BX15. From a compact Fourier curve to a strong native restriction

Only the ordinary Fourier identity before pressure projection occurs in
the data. The clamped trace, the strong-space witnesses, the zero-pressure
equation and the identification of the critical norm are derived here.
-/
noncomputable section
namespace GGHResidualPhysical.Native
open BTierLeanTreeMirror MMSMPhysical ModifiedNSE MeasureTheory Filter Set
open scoped Topology
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option maxRecDepth 4000

variable {H W Z : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]
  {D : {m : ℕ // 2 ≤ m}} {m : ℕ} {ν : MMSM.RealViscosity}
  {X : Scale (Data (D, .torus)) H W Z} {P : X.Spatial D.val m}

/-- The coefficient of the scalar pressure on the normalized torus. -/
def pressureCoeff {d : ℕ} (p : Periodic.Pressure d) (t : ℝ) (k : Mode d) : ℂ :=
  UnitAddTorus.mFourierCoeff (fun y => (p t y : ℂ)) k

/-- Spatial compatibility and the classical coefficient calculation.
No clamping, strong-solution predicate, lift, cost, survival, or lifetime
condition is part of this input. The derivative g is taken before clamping. -/
structure CompactFourier (P : X.Spatial D.val m) (ν : MMSM.RealViscosity) where
  viscosity : X.ν = ν.val
  J : W →L[ℝ] H
  include_high : ∀ w, X.D w = X.incl (J w)
  add : ∀ z y, P.coeff (z + y) = P.coeff z + P.coeff y
  transverse : ∀ z k, P.coeff z k ∈ Lattice.plane k
  initial : ∀ a : TorusCore D.val, P.coeff (X.incl (X.data a)) =
    series (periodicInput (d := D.val) a)
  nonneg : ∀ p, 0 ≤ X.χ p
  strip : ∀ (a : TorusCore D.val) (h b : ℝ) (u : Physical.Velocity D.val)
      (p : Periodic.Pressure D.val), 0 < h → h < b →
      Periodic.ClassicalOn ν.val (periodicInput (d := D.val) a) u p b →
      ∃ (w : ℝ → W) (g : ℝ → Z),
        ContinuousOn w (Icc 0 h) ∧ ContinuousOn g (Icc 0 h) ∧
        (∀ x ∈ Icc 0 h, P.coeff (X.D (w x)) = series (u x)) ∧
        (∀ x ∈ Ioo 0 h, HasDerivAt (fun y => X.incl (J (w y))) (g x) x) ∧
        ∀ x ∈ Ioo 0 h, ∀ k : Mode D.val, k ≠ 0 →
          P.coeff (g x) k + ((ν.val * Lattice.q k ^ 2 : ℝ) : ℂ) • series (u x) k +
            (∑' l, Lattice.fourierTerm (series (u x)) (series (u x)) k l) +
            (Complex.I * pressureCoeff p x k) • Lattice.wave k = 0

private theorem compact_memLp {E : Type} [NormedAddCommGroup E]
    {h : ℝ} {w : ℝ → E} (hw : ContinuousOn w (Icc 0 h)) :
    MemLp w 2 (volume.restrict (Ioc 0 h)) := by
  letI : IsFiniteMeasure (volume.restrict (Ioc 0 h)) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
  obtain ⟨B,hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hw
  refine MemLp.of_bound
    (hw.aestronglyMeasurable_of_subset_isCompact isCompact_Icc measurableSet_Ioc
      Ioc_subset_Icc_self) B ?_
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with x hx
  exact hB x (Ioc_subset_Icc_self hx)

private def compactTrace {h : ℝ} (hh : 0 < h) (w : ℝ → H)
    (hw : ContinuousOn w (Icc 0 h)) : Trace H where
  b := h
  pos := hh
  u x := w (max 0 (min x h))
  cont := hw.comp_continuous (f := fun x => max 0 (min x h)) (by fun_prop)
    (fun x => ⟨le_max_left _ _, max_le hh.le (min_le_right _ _)⟩)
  clamp x := by
    have hl : max 0 (min x h) ≤ h := max_le hh.le (min_le_right _ _)
    rw [min_eq_left hl, max_eq_right (le_max_left (0:ℝ) (min x h))]

private theorem compactTrace_eq {h : ℝ} (hh : 0 < h) (w : ℝ → H)
    (hw : ContinuousOn w (Icc 0 h)) :
    EqOn (compactTrace hh w hw).u w (Icc 0 h) := by
  intro x hx
  change w (max 0 (min x h)) = w x
  rw [min_eq_left hx.2, max_eq_right hx.1]

namespace CompactFourier
variable (F : CompactFourier P ν)

include F in
theorem coeff_injective : Function.Injective P.coeff := by
  intro z y he
  have hh : P.coeff (z - y) + P.coeff y = 0 + P.coeff y := by
    rw [← F.add, sub_add_cancel, he, zero_add]
  have hz : P.coeff (z - y) = 0 := add_right_cancel hh
  have hs := (P.parsevalZ (z - y)).tsum_eq
  rw [hz] at hs
  have hn : ‖z - y‖ ^ 2 = 0 := by simpa using hs.symm
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hn))

include F in
theorem chi_of_coeff {v : H} {u : Physical.Field D.val}
    (hu : Periodic.Admissible u) (he : P.coeff (X.incl v) = series u) :
    X.χ v = torusChi u := by
  have hp := P.parsevalχ v
  rw [he] at hp
  exact (sq_eq_sq₀ (F.nonneg v) (Real.sqrt_nonneg _)).mp
    (hp.unique (hasSum_critical_series u hu))

include F in
/-- The project pressure symbol is killed before comparison in Z.
For the zero mode the mean field of Spatial is sufficient. -/
theorem projected {w : W} {g : Z} {u : Physical.Field D.val}
    (he : P.coeff (X.D w) = series u) (p : Mode D.val → ℂ)
    (hs : ∀ k : Mode D.val, k ≠ 0 →
      P.coeff g k + ((ν.val * Lattice.q k ^ 2 : ℝ) : ℂ) • series u k +
        (∑' l, Lattice.fourierTerm (series u) (series u) k l) +
        (Complex.I * p k) • Lattice.wave k = 0) :
    g + X.graph.L w + X.B w w = 0 := by
  apply F.coeff_injective
  have hz : P.coeff 0 = 0 := by
    have hh := F.add 0 0
    rw [zero_add] at hh
    exact add_left_cancel (hh.symm.trans (add_zero (P.coeff 0)).symm)
  rw [hz, F.add, F.add, P.nonlinear_symbol, he]
  funext k
  simp only [Pi.add_apply, Pi.zero_apply, P.linear_symbol, he, F.viscosity]
  by_cases hk : k = 0
  · subst k
    simp [series_zero, P.mean, Lattice.B_zero]
  · have hg : (Lattice.plane k).starProjection (P.coeff g k) = P.coeff g k :=
      Submodule.starProjection_eq_self_iff.mpr (F.transverse g k)
    have hu : (Lattice.plane k).starProjection (series u k) = series u k := by
      rw [← he]
      exact Submodule.starProjection_eq_self_iff.mpr (F.transverse _ _)
    have hh := congrArg (Lattice.plane k).starProjection (hs k hk)
    rw [map_add, map_add, map_add, hg, pressure_symbol, map_smul, hu,
      add_zero, map_zero] at hh
    rw [Lattice.B, if_neg hk]
    exact hh

variable [CompleteSpace Z]

/-- Compact continuity gives L² membership of the high lift and derivative.
The ordinary interior derivative suffices for the closed strip FTC. -/
theorem strong {h : ℝ} (hh : 0 < h) {w : ℝ → W} {g : ℝ → Z}
    (hw : ContinuousOn w (Icc 0 h)) (hg : ContinuousOn g (Icc 0 h))
    (hd : ∀ x ∈ Ioo 0 h, HasDerivAt (fun y => X.incl (F.J (w y))) (g x) x) :
    ∃ v : Trace H, v.b = h ∧ X.Strong h v ∧
      (∀ x ∈ Icc 0 h, v.u x = F.J (w x)) ∧
      ∀ x ∈ Ioo 0 h, deriv (X.chart.state v) x = g x := by
  have hw' : ContinuousOn (fun x => F.J (w x)) (Icc 0 h) :=
    F.J.continuous.comp_continuousOn hw
  let v := compactTrace hh _ hw'
  have hv : ∀ x ∈ Icc 0 h, v.u x = F.J (w x) :=
    fun _ hx => compactTrace_eq hh _ hw' hx
  refine ⟨v, rfl, ⟨g, w, compact_memLp hg, compact_memLp hw, ?_, ?_⟩, hv, ?_⟩
  · filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with x hx
    rw [hv x (Ioc_subset_Icc_self hx), F.include_high]
  · intro x hx
    have hsub : Icc (0:ℝ) x ⊆ Icc 0 h := Icc_subset_Icc le_rfl hx.2
    have hc : ContinuousOn (fun y => X.incl (F.J (w y))) (Icc 0 x) :=
      X.incl.continuous.comp_continuousOn (hw'.mono hsub)
    have he := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx.1 hc
      (fun y hy => hd y ⟨hy.1, hy.2.trans_le hx.2⟩)
      ((hg.mono hsub).intervalIntegrable_of_Icc hx.1)
    rw [hv x hx, hv 0 (left_mem_Icc.mpr hh.le), he]
    abel
  · intro x hx
    have he : X.chart.state v =ᶠ[𝓝 x] fun y => X.incl (F.J (w y)) := by
      filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
      exact congrArg X.incl (hv y (Ioo_subset_Icc_self hy))
    exact he.deriv_eq.trans (hd x hx).deriv

include F in
theorem restriction : ClassicalRestriction (i := (D, .torus)) X.chart X.graph ν := by
  apply classicalRestriction_of_torus
  intro a _ h b u p hh _ hb hs
  obtain ⟨w, g, hw, hg, hc, hd, he⟩ := F.strip a h b u p hh hb hs
  obtain ⟨v, hv, hvS, htrace, hder⟩ := F.strong hh hw hg hd
  have read (x : ℝ) (hx : x ∈ Icc 0 h) : X.D (w x) = X.incl (v.u x) := by
    rw [htrace x hx, F.include_high]
  refine ⟨v, ⟨hv, hvS⟩, ?_, ?_, (X.contCrit v).continuousOn, ?_⟩
  · change X.incl (v.u 0) = X.incl (X.data a)
    have h0 := left_mem_Icc.mpr hh.le
    apply F.coeff_injective
    rw [← read 0 h0, hc 0 h0, hs.initial, F.initial]
  · intro x hx
    have hr := read x (Ioo_subset_Icc_self hx)
    have hhigh : X.chart.high v x = w x := X.recover hr
    rw [hhigh, hder x hx]
    exact ⟨hr, F.projected (hc x (Ioo_subset_Icc_self hx)) (pressureCoeff p x) (he x hx)⟩
  · intro x hx
    change X.χ (v.u x) = torusChi (u x)
    apply F.chi_of_coeff (LocalNative.admissible_at hs ⟨hx.1, hx.2.trans_lt hb⟩)
    rw [← read x hx, hc x hx]

end CompactFourier
end GGHResidualPhysical.Native
end
