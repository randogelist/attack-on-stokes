import Spine.Bridges.DimensionalGGHMMSM
import Mathlib.Dynamics.Ergodic.MeasurePreserving
import Mathlib.MeasureTheory.Measure.Prod

/-!
# O3.3: transport the physical energy witness at an exact restart.

The only analytic input beyond a genuine energy start is the shifted
weak momentum equation. No new gradient is chosen, and all later
energy inequalities are retained. The time-boundary localization of
the weak equation remains to be established independently.

The space measure is s-finite, as in the two intended physical models.
This is source preparation, not a compilation or O3 closure receipt.
-/
namespace AttackOnStokes.Bridges.O3PhysicalRestart

open MeasureTheory Set Filter
open scoped ENNReal Interval Topology InnerProductSpace
open D3_QFB.EnergyPath WeakQFDimensional

noncomputable section
set_option autoImplicit false

private theorem shift_Ici (s : ℝ) :
    MeasurePreserving (fun t : ℝ => t+s)
      (volume.restrict (Ici 0)) (volume.restrict (Ici s)) := by
  have he : (fun t : ℝ => t+s) ⁻¹' Ici s = Ici 0 := by
    ext t
    simp only [mem_preimage, mem_Ici]
    constructor <;> intro h <;> linarith
  have h := (measurePreserving_add_right (volume : Measure ℝ) s).restrict_preimage
    (s := Ici s) measurableSet_Ici
  rw [he] at h
  exact h

private theorem shift_Icc (s t : ℝ) :
    MeasurePreserving (fun r : ℝ => r+s)
      (volume.restrict (Icc 0 t)) (volume.restrict (Icc s (t+s))) := by
  have he : (fun r : ℝ => r+s) ⁻¹' Icc s (t+s) = Icc 0 t := by
    ext r
    simp only [mem_preimage, mem_Icc]
    constructor
    · rintro ⟨hl,hu⟩
      exact ⟨by linarith, by linarith⟩
    · rintro ⟨hl,hu⟩
      exact ⟨by linarith, by linarith⟩
  have h := (measurePreserving_add_right (volume : Measure ℝ) s).restrict_preimage
    (s := Icc s (t+s)) measurableSet_Icc
  rw [he] at h
  exact h

private theorem shift_ae {s : ℝ} (hs : 0 ≤ s) {P : ℝ → Prop}
    (h : ∀ᵐ r ∂volume.restrict (Ici 0), P r) :
    ∀ᵐ r ∂volume.restrict (Ici 0), P (r+s) :=
  (shift_Ici s).quasiMeasurePreserving.ae
    (h.filter_mono (ae_mono (Measure.restrict_mono (Ici_subset_Ici.mpr hs) le_rfl)))

/-- Translation of the original physical dissipation integral. -/
theorem integral_shift (f : ℝ → ℝ) (s : ℝ) {r t : ℝ} (hrt : r ≤ t) :
    (∫ q in Icc r t, f (q+s)) = ∫ q in Icc (r+s) (t+s), f q := by
  calc
    _ = ∫ q in r..t, f (q+s) := by
      rw [intervalIntegral.integral_of_le hrt, integral_Icc_eq_integral_Ioc]
    _ = ∫ q in r+s..t+s, f q :=
      intervalIntegral.integral_comp_add_right (a := r) (b := t) f s
    _ = _ := by
      rw [intervalIntegral.integral_of_le (add_le_add_right hrt s),
        integral_Icc_eq_integral_Ioc]

variable {d : ℕ} {Omega : Type*} [MeasurableSpace Omega] [TopologicalSpace Omega]
    (M : Space d Omega)
variable {nu : ℝ} {a : Field M} {U : ℝ → Field M}

/-- Only the later-energy inequality is required at the new start.
In particular, the value assigned to the weak gradient at the single
restart instant need not be a genuine gradient representative. -/
def EnergyStart (h : Witness M nu a U) (s : ℝ) : Prop :=
  ∀ t : ℝ, s ≤ t →
    ‖U t‖^2 + 2*nu*(∫ r in Icc s t, dissip M h.grad r) ≤ ‖U s‖^2

theorem energyStart_of_good (h : Witness M nu a U) {s : ℝ}
    (hg : good M h s) : EnergyStart M h s := hg.2

/-- Every energy start has a strong right L² trace, using only the
physical energy inequality and the given weak continuity. -/
theorem right_trace_of_energyStart (h : Witness M nu a U)
    (hnu : 0 < nu) {s : ℝ} (hs : 0 ≤ s)
    (hE : EnergyStart M h s) :
    Tendsto U (𝓝[≥] s) (𝓝 (U s)) := by
  have pairing : Tendsto (fun t => ⟪U t, U s⟫_ℝ) (𝓝[≥] s) (𝓝 ⟪U s, U s⟫_ℝ) :=
    ((h.weakContinuous (U s)) s hs).mono (Ici_subset_Ici.mpr hs)
  rw [real_inner_self_eq_norm_sq] at pairing
  have bound : Tendsto (fun t => 2 * (‖U s‖^2 - ⟪U t,U s⟫_ℝ))
      (𝓝[≥] s) (𝓝 0) := by
    rw [show (0 : ℝ) = 2 * (‖U s‖^2 - ‖U s‖^2) by ring]
    exact (tendsto_const_nhds (x := (2 : ℝ))).mul
      ((tendsto_const_nhds (x := ‖U s‖^2)).sub pairing)
  rw [Metric.tendsto_nhds]
  intro eps heps
  filter_upwards [self_mem_nhdsWithin,
    (tendsto_order.mp bound).2 (eps^2) (by positivity)] with t ht hsmall
  have hd : 0 ≤ ∫ r in Icc s t, dissip M h.grad r :=
    integral_nonneg (fun _ => integral_nonneg
      (fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _))
  have hh : ‖U t - U s‖^2 ≤ 2 * (‖U s‖^2 - ⟪U t,U s⟫_ℝ) := by
    rw [norm_sub_sq_real]
    linarith only [hE t ht, mul_nonneg (show 0 ≤ 2*nu by positivity) hd]
  rw [dist_eq_norm]
  nlinarith only [hh,hsmall,heps,norm_nonneg (U t-U s)]

/-- The actual L² value of every nonnegative original time is
solenoidal and has the prescribed mean; no choice of new datum. -/
theorem admissible_trace (h : Witness M nu a U) {s : ℝ} (hs : 0 ≤ s) :
    Admissible M (U s) := by
  constructor
  · intro phi hphi
    calc
      _ = ∫ x, ∑ i, h.raw s x i * dx M phi i x ∂M.μ := by
        apply integral_congr_ae
        filter_upwards [h.represents s hs] with x hx
        rw [hx]
      _ = 0 := h.divFree s hs phi hphi
  · intro hm
    calc
      _ = ∫ x, h.raw s x ∂M.μ := integral_congr_ae (h.represents s hs)
      _ = 0 := h.mean hm s hs

/-- The remaining temporal weak-equation boundary condition. The
shifted raw velocity and gradient in this proposition are fixed. -/
def ShiftedEquation (h : Witness M nu a U) (s : ℝ) : Prop :=
  weakEquation M nu (U s) (fun t => h.raw (t+s))
    (fun t => h.grad (t+s))

/-- Transport all witness fields, including its original gradient,
at an energy start. The shifted momentum identity is the sole
unproved field; it is exposed as a hypothesis rather than hidden in
a chosen restart witness. -/
def shiftWitness [SFinite M.μ] (h : Witness M nu a U)
    (hnu : 0 < nu) {s : ℝ} (hs : 0 ≤ s)
    (hE : EnergyStart M h s) (hEq : ShiftedEquation M h s) :
    Witness M nu (U s) (fun t => U (t+s)) := by
  let idP : MeasurePreserving (id : Omega → Omega) M.μ M.μ :=
    ⟨measurable_id, Measure.map_id⟩
  have mp := (shift_Ici s).prod idP
  have msub : (volume.restrict (Ici s)).prod M.μ ≤
      (volume.restrict (Ici 0)).prod M.μ :=
    Measure.prod_mono (Measure.restrict_mono (Ici_subset_Ici.mpr hs) le_rfl) le_rfl
  have hcont : Continuous (fun t : ℝ => t+s) := continuous_id.add continuous_const
  have maps : MapsTo (fun t : ℝ => t+s) (Ici 0) (Ici s) :=
    fun t ht => by change s ≤ t+s; have ht0 : 0 ≤ t := ht; linarith
  have maps0 : MapsTo (fun t : ℝ => t+s) (Ici 0) (Ici 0) :=
    fun t ht => hs.trans (maps ht)
  refine {
    raw := fun t => h.raw (t+s)
    grad := fun t => h.grad (t+s)
    represents := fun t ht => h.represents (t+s) (add_nonneg ht hs)
    measurableRaw := ?_
    measurableGrad := ?_
    gradient := shift_ae hs h.gradient
    divFree := fun t ht => h.divFree (t+s) (add_nonneg ht hs)
    mean := fun hm t ht => h.mean hm (t+s) (add_nonneg ht hs)
    finiteDissipation := ?_
    weakContinuous := ?_
    initial := by simp
    initialLimit := ?_
    equation := hEq
    energy := ?_
    laterEnergy := ?_ }
  · exact (h.measurableRaw.mono_measure msub).comp_quasiMeasurePreserving
      mp.quasiMeasurePreserving
  · intro i
    exact ((h.measurableGrad i).mono_measure msub).comp_quasiMeasurePreserving
      mp.quasiMeasurePreserving
  · intro t ht
    have hi := (h.finiteDissipation (t+s) (add_nonneg ht hs)).mono_set
      (Icc_subset_Icc_left hs)
    exact (shift_Icc s t).integrable_comp_of_integrable hi
  · intro v
    exact (h.weakContinuous v).comp' hcont.continuousOn maps0
  · have hc : ContinuousWithinAt (fun t : ℝ => t+s) (Ici 0) 0 :=
      hcont.continuousAt.continuousWithinAt
    have ht : Tendsto (fun t : ℝ => t+s) (𝓝[≥] 0) (𝓝[≥] s) := by
      simpa only [zero_add] using hc.tendsto_nhdsWithin maps
    exact (right_trace_of_energyStart M h hnu hs hE).comp ht
  · intro t ht
    change ‖U (t+s)‖^2 + 2*nu*(∫ r in Icc 0 t, dissip M h.grad (r+s)) ≤ ‖U s‖^2
    rw [integral_shift _ s ht, zero_add]
    exact hE (t+s) (maps ht)
  · filter_upwards [shift_ae hs h.laterEnergy] with r hr
    intro t hrt
    change ‖U (t+s)‖^2 + 2*nu*(∫ q in Icc r t, dissip M h.grad (q+s)) ≤ ‖U (r+s)‖^2
    rw [integral_shift _ s hrt]
    exact hr (t+s) (add_le_add_right hrt s)

theorem shift_retains_gradient [SFinite M.μ] (h : Witness M nu a U)
    (hnu : 0 < nu) {s : ℝ} (hs : 0 ≤ s)
    (hE : EnergyStart M h s) (hEq : ShiftedEquation M h s) :
    (shiftWitness M h hnu hs hE hEq).grad = fun t => h.grad (t+s) := rfl

/-- Original-path restart with no newly selected physical gradient. -/
theorem good_restart [SFinite M.μ] (h : Witness M nu a U)
    (hnu : 0 < nu) {s : ℝ} (hs : 0 ≤ s) (hg : good M h s)
    (hEq : ShiftedEquation M h s) :
    ∃ h' : Witness M nu (U s) (fun t => U (t+s)),
      h'.grad = fun t => h.grad (t+s) :=
  ⟨shiftWitness M h hnu hs hg.2 hEq, rfl⟩

#check @admissible_trace
#check @right_trace_of_energyStart
#check @good_restart
end
end AttackOnStokes.Bridges.O3PhysicalRestart
