import Spine.Bridges.CriticalVelocityIntegrability
import Spine.Bridges.CriticalPositiveContinuity

namespace AttackOnStokes.Bridges.CriticalVelocityContinuity

open MeasureTheory Set FourierTrace StokesSpectrum CriticalEndpoint CriticalMetric
open CriticalVelocityIntegrability CriticalPositiveContinuity CriticalLifetime
open scoped ENNReal Interval

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 80000
set_option maxHeartbeats 1000000

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {M : Model d Ω}

private def HilbertCurve (μ : Measure Ω) (a b : ℝ) (f : ℝ → Ω → Velocity d) : Prop :=
  ∃ w : Icc a b → Lp (Velocity d) 2 μ, Continuous w ∧ ∀ t, ⇑(w t) =ᵐ[μ] f t

private theorem polynomial (W : Radius M) {a b : ℝ} (u : ℝ → H M)
    (hu : ∀ j, Uniform W j u a b) (j k : ℕ) :
    HilbertCurve M.μ a b (fun t ξ => ((1+W.ρ ξ)^j * (W.ρ ξ)^k) • (u t).val ξ) := by
  induction j generalizing k with
  | zero =>
    obtain ⟨w,_,cw,hw⟩ := hu k
    exact ⟨w,cw,fun t => by simpa only [pow_zero, one_mul] using (hw t).2⟩
  | succ j ih =>
    obtain ⟨w,cw,hw⟩ := ih k
    obtain ⟨v,cv,hv⟩ := ih (k+1)
    refine ⟨w+v,cw.add cv,?_⟩
    intro t
    filter_upwards [Lp.coeFn_add (w t) (v t), hw t, hv t] with ξ h e f
    change (w t + v t) ξ = _
    rw [h]
    change w t ξ + v t ξ = _
    rw [e,f,← add_smul]
    congr 1
    rw [pow_succ (1+W.ρ ξ),pow_succ (W.ρ ξ)]
    ring

/-- A single continuous L¹-valued representative and a uniform norm bound for the
specified physical Fourier coefficient at all times in a compact interval. -/
def UniformL1 (μ : Measure Ω) (a b : ℝ) (f : ℝ → Ω → Velocity d) : Prop :=
  ∃ (w : Icc a b → Lp (Velocity d) 1 μ) (C : ℝ), Continuous w ∧ ∀ t,
    ‖w t‖ ≤ C ∧ ⇑(w t) =ᵐ[μ] f t

/-- The measured physical velocity multiplier maps the strong polynomial L²
curve continuously into weighted L¹. No time-dependent frequency cutoff is used. -/
theorem weighted (W : Radius M) (freqNorm : Ω → ℝ) (meas : Measurable freqNorm)
    (bound : ∀ ξ, freqNorm ξ ∈ Icc 0 (W.ρ ξ)) (N : ℕ)
    (decay : MemLp (fun ξ => ((1+W.ρ ξ)^N)⁻¹) 2 M.μ)
    (s : ℝ) (hs : 0 ≤ s) {a b : ℝ} (u : ℝ → H M) (hu : ∀ j, Uniform W j u a b) (j : ℕ) :
    UniformL1 M.μ a b (fun t ξ => (1+freqNorm ξ)^j • coefficients M s (u t) ξ) := by
  let g := fun ξ => (1+freqNorm ξ)^j * (M.m ξ)^(-s/2) / ((1+W.ρ ξ)^(j+N))
  have gmem : MemLp g 2 M.μ := by
    apply decay.mono' (((meas.const_add 1).pow_const j).mul (M.meas.pow_const _) |>.div
      ((W.meas.const_add 1).pow_const (j+N)) |>.aestronglyMeasurable)
    filter_upwards with ξ
    have pos : 0 < 1+W.ρ ξ := by linarith [W.nonneg ξ]
    have pf : 0 ≤ 1+freqNorm ξ := by linarith [(bound ξ).1]
    have hp := Real.rpow_nonneg (zero_le_one.trans (M.one_le ξ)) (-s/2)
    change ‖(1+freqNorm ξ)^j * (M.m ξ)^(-s/2) / (1+W.ρ ξ)^(j+N)‖ ≤ _
    rw [Real.norm_of_nonneg (by positivity), div_le_iff₀ (pow_pos pos _), pow_add]
    calc
      _ ≤ (1+W.ρ ξ)^j * 1 := mul_le_mul
        (pow_le_pow_left₀ pf (by linarith [(bound ξ).2]) _)
        (Real.rpow_le_one_of_one_le_of_nonpos (M.one_le ξ) (by linarith)) hp (pow_nonneg pos.le _)
      _ = _ := by field_simp [pos.ne']
  let c := gmem.toLp g
  let L := (ContinuousLinearMap.lsmul ℝ ℝ (E := Velocity d)).holderL M.μ 2 2 1 c
  obtain ⟨w,cw,hw⟩ := polynomial W u hu (j+N) 0
  have cont : Continuous (fun t => L (w t)) := L.continuous.comp cw
  obtain ⟨C,hC⟩ := (isCompact_univ : IsCompact (univ : Set (Icc a b))).exists_bound_of_continuousOn cont.continuousOn
  refine ⟨fun t => L (w t),C,cont,?_⟩
  intro t
  refine ⟨hC t (mem_univ t),?_⟩
  filter_upwards [(ContinuousLinearMap.lsmul ℝ ℝ (E := Velocity d)).coeFn_holder (r := 1) c (w t),
    gmem.coeFn_toLp, hw t] with ξ hh hc ht
  change L (w t) ξ = _
  rw [show (L (w t)) ξ = c ξ • w t ξ from hh, hc, ht]
  unfold coefficients
  rw [smul_smul, smul_smul, pow_zero, mul_one]
  congr 1
  dsimp only [g]
  have pos : 0 < 1 + W.ρ ξ := by linarith [W.nonneg ξ]
  field_simp [pos.ne']

/-- Continuous weighted raw velocity on Euclidean frequency space. -/
theorem euclidean {a b : ℝ} (u : ℝ → H (FourierTrace.euclidean d))
    (hu : ∀ j, Uniform (physical _ true) j u a b) (s : ℝ) (hs : 0 ≤ s) (j : ℕ) :
    UniformL1 volume a b (fun t ξ => (1+‖ξ‖)^j • coefficients _ s (u t) ξ) := by
  obtain ⟨bound,N,decay⟩ := euclidean_weights d
  exact weighted (physical _ true) _ measurable_norm bound N decay s hs u hu j

/-- Strong continuity and bounds in the physical mean-zero Fourier chart. -/
theorem periodic_sub (hom : Bool) {a b : ℝ} (u : ℝ → H (FourierTrace.periodic d hom))
    (hu : ∀ j, Uniform (physical _ (!hom)) j u a b) (s : ℝ) (hs : 0 ≤ s) (j : ℕ) :
    UniformL1 Measure.count a b (fun t (k : Lattice d) => (1+‖latticeFrequency k.val‖)^j • coefficients _ s (u t) k) := by
  obtain ⟨bound,N,decay⟩ := periodic_weights d hom
  exact weighted (physical _ (!hom)) _ (measurable_of_countable _) bound N decay s hs u hu j

#print axioms weighted
#print axioms euclidean
#print axioms periodic_sub
end
end AttackOnStokes.Bridges.CriticalVelocityContinuity
