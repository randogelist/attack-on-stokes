import Spine.Bridges.O2PeriodicGradientReadout

/-!
# O2: uniform late-time kinetic decay on the actual torus

This source candidate completes the componentwise Parseval argument
needed for a nonsharp Poincare inequality. The weak energy inequality,
integrated from almost every genuine earlier start, then implies a
uniform 1/t kinetic upper bound. No higher Sobolev regularity, nonlinear
energy equality, differentiability of kinetic energy, or Gronwall
argument is required.

The d>=5 critical admission problem is not asserted here. No native
compiler or certification receipt is claimed by this source.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace AttackOnStokes.Bridges.O2PeriodicKineticDecay

open MeasureTheory Set Filter
open scoped ENNReal BigOperators InnerProductSpace
open D3_QFB.EnergyPath WeakQFDimensional DimensionalGGHMMSM
open O2PeriodicSignedWork O2PeriodicKineticCalibration O2PeriodicGradientReadout

noncomputable section

local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

private theorem torus_measure (d : ℕ) :
    (periodic d).μ = (volume : Measure (UnitAddTorus (Fin d))) := rfl

private instance torusFinite (d : ℕ) : IsFiniteMeasure (periodic d).μ := by
  rw [torus_measure]
  infer_instance

private def coord (d : ℕ) (i : Fin d) : Vec d →L[ℝ] ℂ :=
  Complex.ofRealCLM.comp (PiLp.proj 2 (fun _ : Fin d => ℝ) i)

private def coordField (d : ℕ) (a : Field (periodic d)) (i : Fin d) :
    Lp ℂ 2 (periodic d).μ := (coord d i).compLp a

/-- Full scalar Parseval, using the same coordinate representative as
the native Bessel module. -/
theorem scalar_parseval (d : ℕ) (a : Field (periodic d)) (i : Fin d) :
    HasSum (fun k : Lattice d => ‖(torusFourier d a k) i‖^2)
      (∫ x, ‖a x i‖^2 ∂(periodic d).μ) := by
  have H := UnitAddTorus.hasSum_sq_mFourierCoeff (coordField d a i)
  have hc (k : Lattice d) : (torusFourier d a k) i =
      UnitAddTorus.mFourierCoeff (coordField d a i) k :=
    coefficient_coordinate d a i k
  have hi : (∫ x, ‖coordField d a i x‖^2
      ∂(volume : Measure (UnitAddTorus (Fin d)))) =
      ∫ x, ‖a x i‖^2 ∂(periodic d).μ := by
    rw [← torus_measure d]
    apply integral_congr_ae
    filter_upwards [(coord d i).coeFn_compLp a] with x hx
    have eq : (coordField d a i) x = (a x i : ℂ) := hx
    rw [eq, Complex.norm_real]
  simp_rw [← hc] at H
  exact hi ▸ H

theorem vector_parseval (d : ℕ) (a : Field (periodic d)) :
    HasSum (fun k : Lattice d => ‖torusFourier d a k‖^2) (‖a‖^2) := by
  classical
  have H (F : Finset (Fin d)) :
      HasSum (fun k : Lattice d => ∑ i ∈ F, ‖(torusFourier d a k) i‖^2)
        (∑ i ∈ F, ∫ x, ‖a x i‖^2 ∂(periodic d).μ) := by
    induction F using Finset.induction_on with
    | empty => simp
    | insert i F hi ih =>
      simp only [Finset.sum_insert hi]
      exact (scalar_parseval d a i).add ih
  have hi (i : Fin d) : Integrable (fun x => ‖a x i‖^2) (periodic d).μ :=
    ((Lp.memLp a).continuousLinearMap_comp
      (PiLp.proj 2 (fun _ : Fin d => ℝ) i)).integrable_norm_pow (p:=2) (by decide)
  rw [norm_sq_physical, show (∫ x, ‖a x‖^2 ∂(periodic d).μ) =
      (∫ x, ∑ i : Fin d, ‖a x i‖^2 ∂(periodic d).μ) from by
        simp_rw [PiLp.norm_sq_eq_of_L2 (fun _ : Fin d => ℝ)],
      integral_finsetSum Finset.univ (fun i _ => hi i)]
  simp_rw [PiLp.norm_sq_eq_of_L2 (fun _ : Fin d => ℂ)]
  exact H Finset.univ

theorem zero_mode_of_mean (d : ℕ) (a : Field (periodic d))
    (hmean : (∫ x, a x ∂(periodic d).μ) = 0) :
    torusFourier d a 0 = 0 := by
  unfold torusFourier
  simp only [neg_zero, UnitAddTorus.mFourier_zero,
    ContinuousMap.one_apply, one_smul]
  rw [(complexify d).integral_comp_comm ((Lp.memLp a).integrable (by norm_num)),
    hmean, map_zero]

/-- The nonsharp spectral gap one is sufficient. The actual kinetic
norm is controlled by the actual weak gradient, using full Parseval
rather than the reverse Bessel inequality. -/
theorem physical_poincare (d : ℕ) (a : Field (periodic d))
    (g : Fin d → Field (periodic d))
    (hmean : (∫ x, a x ∂(periodic d).μ) = 0)
    (G : GradientReadout d a g) :
    ‖a‖^2 ≤ ∑ i : Fin d, ‖g i‖^2 := by
  classical
  have hz := zero_mode_of_mean d a hmean
  have H := isLUB_hasSum (fun k : Lattice d => sq_nonneg ‖torusFourier d a k‖)
    (vector_parseval d a)
  apply H.2
  rintro _ ⟨F, rfl⟩
  have hF : (∑ k ∈ F, ‖torusFourier d a k‖^2) = finiteSq d 0 F a := by
    unfold finiteSq
    apply Finset.sum_congr rfl
    intro k _
    by_cases hk : k = 0
    · simp [modeSq, hk, hz]
    · simp [modeSq, hk]
  rw [hF]
  apply le_trans _ (gradient_bessel d a g G F)
  unfold finiteSq
  apply Finset.sum_le_sum
  intro k _
  by_cases hk : k = 0
  · simp [modeSq, hk]
  · simp only [modeSq, hk, if_false]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (waveRadius_one d hk) (by decide : (0 : ℕ) ≤ 2))
      (sq_nonneg _)

/-- Poincare on almost every time of a native LH witness, with the
original raw gradient and mean-zero condition. -/
theorem path_poincare {d : ℕ} {ν : ℝ} {a : Field (periodic d)}
    (p : LHPath (periodic d) ν a) :
    ∀ᵐ t ∂volume.restrict (Ici (0 : ℝ)),
      ‖p.1 t‖^2 ≤ dissip (periodic d) p.2.grad t := by
  filter_upwards [native_gradient_readout d ν a p, ae_restrict_mem measurableSet_Ici]
    with t ht ht0
  obtain ⟨g, same, G⟩ := ht
  have hm : (∫ x, p.1 t x ∂(periodic d).μ) = 0 := calc
    _ = ∫ x, p.2.raw t x ∂(periodic d).μ :=
      integral_congr_ae (p.2.represents t ht0)
    _ = 0 := p.2.mean rfl t ht0
  have h := physical_poincare d (p.1 t) g hm G
  rw [gradient_norm_readout g (p.2.grad t) same] at h
  exact h

private theorem dissip_nonneg {d : ℕ} (g : Gradient (d:=d)
    (Ω:=UnitAddTorus (Fin d))) (t : ℝ) :
    0 ≤ dissip (periodic d) g t :=
  integral_nonneg (fun _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _))

/-- Uniform kinetic decay at every positive time, not just almost every
time. Use the genuine later-energy inequality at almost every earlier
time and integrate the resulting constant lower bound on dissipation. -/
theorem path_kinetic_decay {d : ℕ} {ν : ℝ} {a : Field (periodic d)}
    (p : LHPath (periodic d) ν a) (hν : 0 < ν)
    {t : ℝ} (ht : 0 < t) :
    ‖p.1 t‖^2 ≤ ‖a‖^2/(2*ν*t) := by
  let f := dissip (periodic d) p.2.grad
  have sub : Ioo (0 : ℝ) t ⊆ Ici (0 : ℝ) := fun _ h => h.1.le
  have sub' : Ioo (0 : ℝ) t ⊆ Icc (0 : ℝ) t := fun _ h => ⟨h.1.le,h.2.le⟩
  have fi : IntegrableOn f (Icc 0 t) := p.2.finiteDissipation t ht.le
  have dom : ∀ᵐ s ∂volume.restrict (Ioo (0 : ℝ) t), ‖p.1 t‖^2 ≤ f s := by
    have H := (p.2.laterEnergy.and (path_poincare p)).filter_mono
      (ae_mono (Measure.restrict_mono sub le_rfl))
    filter_upwards [H, ae_restrict_mem measurableSet_Ioo] with s hs hst
    have h := hs.1 t hst.2.le
    have hp : 0 ≤ 2*ν*(∫ r in Icc s t, f r) :=
      mul_nonneg (by positivity) (integral_nonneg (dissip_nonneg p.2.grad))
    have L : ‖p.1 t‖^2 ≤ ‖p.1 s‖^2 := by linarith only [h,hp]
    exact L.trans hs.2
  have H := integral_mono_ae
    (integrableOn_const (s:=Ioo (0:ℝ) t) (C:=‖p.1 t‖^2) (by simp))
    (fi.mono_set sub') dom
  have hconst : (∫ _ : ℝ in Ioo (0:ℝ) t, ‖p.1 t‖^2) = t*‖p.1 t‖^2 := by
    rw [setIntegral_const, Measure.real_def, Real.volume_Ioo, sub_zero,
      ENNReal.toReal_ofReal ht.le, smul_eq_mul]
  rw [hconst] at H
  have L : (∫ s in Ioo (0:ℝ) t, f s) ≤ ∫ s in Icc 0 t, f s :=
    setIntegral_mono_set fi (.of_forall (dissip_nonneg p.2.grad))
      (.of_forall fun _ h => sub' h)
  have cap := p.2.energy t ht.le
  change ‖p.1 t‖^2 + 2*ν*(∫ s in Icc 0 t, f s) ≤ ‖a‖^2 at cap
  apply (le_div_iff₀ (by positivity : 0 < 2*ν*t)).2
  calc
    _ = 2*ν*(t*‖p.1 t‖^2) := by ring
    _ ≤ 2*ν*(∫ s in Icc 0 t, f s) :=
      mul_le_mul_of_nonneg_left (H.trans L) (by positivity)
    _ ≤ _ := by linarith only [cap,sq_nonneg ‖p.1 t‖]

/-- A common late time makes kinetic energy as small as desired on
every physical trajectory and at every later observation. -/
theorem uniform_kinetic_depletion {d : ℕ} {ν : ℝ} (hν : 0 < ν)
    (a : Field (periodic d)) (κ : ℝ) (hκ : 0 < κ) :
    ∃ S : ℝ, 0 < S ∧ ∀ (p : LHPath (periodic d) ν a) (t : ℝ),
      S ≤ t → ‖p.1 t‖^2 ≤ κ := by
  let S : ℝ := 1+‖a‖^2/(2*ν*κ)
  have hS : 0 < S := by dsimp [S]; positivity
  refine ⟨S,hS,?_⟩
  intro p t ht
  have ht0 := hS.trans_le ht
  have ha : ‖a‖^2 ≤ (2*ν*κ)*t := by
    apply (div_le_iff₀ (by positivity : 0 < 2*ν*κ)).mp
    dsimp [S] at ht
    linarith
  apply (path_kinetic_decay p hν ht0).trans
  apply (div_le_iff₀ (by positivity : 0 < 2*ν*t)).mpr
  simpa only [mul_assoc, mul_left_comm, mul_comm] using ha

#check @physical_poincare
#check @path_kinetic_decay
#check @uniform_kinetic_depletion

end
end AttackOnStokes.Bridges.O2PeriodicKineticDecay
