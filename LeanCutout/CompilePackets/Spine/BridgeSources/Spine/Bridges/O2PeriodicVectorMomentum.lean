import Spine.Bridges.O2PeriodicScalarMomentum

/-!
# O2: transverse vector momentum on the original weak path

The residual of the native distributional Fourier equation lies in the
complex transverse subspace. Real and imaginary readouts against every
real transverse amplitude separate this subspace. The scalar identities
proved from the native weak equation therefore give the full vector
identity, with the physical Leray projection and no pressure hypothesis.

Source candidate only. No high-dimensional depletion, native compiler
pass or final certification is asserted.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace AttackOnStokes.Bridges.O2PeriodicVectorMomentum

open MeasureTheory Set Filter Function
open scoped ENNReal Interval BigOperators InnerProductSpace Topology
open D3_QFB.EnergyPath WeakQFDimensional O2PeriodicSignedWork
open O2PeriodicKineticCalibration O2PeriodicGradientReadout
open O2PeriodicModalTests O2PeriodicModalIntegrability O2PeriodicScalarMomentum

noncomputable section

def waveRead (d : ℕ) (k : Lattice d) : CVec d →L[ℝ] ℂ :=
  (innerSL ℂ (modeWave d k)).restrictScalars ℝ

theorem waveRead_apply (d : ℕ) (k : Lattice d) (z : CVec d) :
    waveRead d k z = ⟪modeWave d k,z⟫_ℂ := rfl

theorem path_wave_zero {d : ℕ} {ν : ℝ} {a : Field (periodic d)}
    (p : LHPath (periodic d) ν a) (k : Lattice d) {t : ℝ} (ht : 0 ≤ t) :
    waveRead d k (torusFourier d (p.1 t) k) = 0 := by
  rw [waveRead_apply,wave_inner]
  exact path_transverse p ht k

theorem projected_wave_zero (d : ℕ) (k : Lattice d) (z : CVec d) :
    waveRead d k (modeProject d k z) = 0 :=
  Submodule.mem_orthogonal_singleton_iff_inner_right.mp
    ((ℂ ∙ modeWave d k)ᗮ.starProjection_apply_mem z)

theorem modalRHS_wave_zero {d : ℕ} {ν : ℝ} {a : Field (periodic d)}
    (p : LHPath (periodic d) ν a) (k : Lattice d) {t : ℝ} (ht : 0 ≤ t) :
    waveRead d k (modalRHS d ν p.1 k t) = 0 := by
  unfold modalRHS
  rw [map_sub,projected_wave_zero,map_smul,path_wave_zero p k ht,smul_zero,sub_zero]

/-- Every real transverse amplitude complexifies into the same
orthogonal subspace used by the physical Leray projection. -/
theorem complex_amplitude_fixed (d : ℕ) (k : Lattice d) (b : Vec d)
    (hb : (∑ i : Fin d, angular d k i*b i) = 0) :
    modeProject d k (complexify d b) = complexify d b := by
  apply Submodule.starProjection_eq_self_iff.mpr
  apply Submodule.mem_orthogonal_singleton_iff_inner_right.mpr
  rw [wave_inner]
  simp only [complexify_coordinate,← Complex.ofReal_mul,← Complex.ofReal_sum,
    hb,Complex.ofReal_zero]

theorem read_project (d : ℕ) (k : Lattice d) (b : Vec d)
    (hb : (∑ i : Fin d, angular d k i*b i) = 0)
    (real : Bool) (z : CVec d) :
    read d b real (modeProject d k z) = read d b real z := by
  rw [read_apply,read_apply]
  congr 1
  have H := ((ℂ ∙ modeWave d k)ᗮ).inner_starProjection_left_eq_right
    (complexify d b) z
  change ⟪modeProject d k (complexify d b),z⟫_ℂ =
    ⟪complexify d b,modeProject d k z⟫_ℂ at H
  rw [complex_amplitude_fixed d k b hb] at H
  exact H.symm

theorem modalRHS_read (d : ℕ) (ν : ℝ) (u : ℝ → Field (periodic d))
    (k : Lattice d) (b : Vec d) (hb : (∑ i : Fin d, angular d k i*b i)=0)
    (real : Bool) (t : ℝ) :
    read d b real (modalRHS d ν u k t) =
      read d b real (convForce d (u t) k) -
        ν*waveRadius d k^2*read d b real (torusFourier d (u t) k) := by
  unfold modalRHS
  rw [map_sub,read_project d k b hb real,map_smul,smul_eq_mul]

def realVec (d : ℕ) (z : CVec d) : Vec d :=
  WithLp.toLp 2 (fun i : Fin d => (z i).re)

def imagVec (d : ℕ) (z : CVec d) : Vec d :=
  WithLp.toLp 2 (fun i : Fin d => (z i).im)

theorem real_transverse (d : ℕ) (k : Lattice d) (z : CVec d)
    (hz : waveRead d k z = 0) :
    (∑ i : Fin d, angular d k i*realVec d z i)=0 := by
  rw [waveRead_apply,wave_inner] at hz
  have h := congrArg Complex.re hz
  simpa [realVec,Complex.re_sum,Complex.mul_re] using h

theorem imag_transverse (d : ℕ) (k : Lattice d) (z : CVec d)
    (hz : waveRead d k z = 0) :
    (∑ i : Fin d, angular d k i*imagVec d z i)=0 := by
  rw [waveRead_apply,wave_inner] at hz
  have h := congrArg Complex.im hz
  simpa [imagVec,Complex.im_sum,Complex.mul_im] using h

/-- The two real scalar tests separate the entire complex transverse
subspace. This includes the zero wave, where the subspace is the full
space. -/
theorem transverse_read_separates (d : ℕ) (k : Lattice d) (z : CVec d)
    (hz : waveRead d k z = 0)
    (h : ∀ (b : Vec d), (∑ i : Fin d, angular d k i*b i)=0 →
      ∀ real : Bool, read d b real z = 0) : z = 0 := by
  have hR := h (realVec d z) (real_transverse d k z hz) true
  have hI := h (imagVec d z) (imag_transverse d k z hz) false
  rw [read_apply] at hR hI
  change (⟪complexify d (realVec d z),z⟫_ℂ).re = 0 at hR
  change (⟪complexify d (imagVec d z),z⟫_ℂ).im = 0 at hI
  have hRsq : (∑ i : Fin d, (z i).re^2)=0 := by
    simpa [PiLp.inner_apply,RCLike.inner_apply,complexify_coordinate,realVec,
      Complex.re_sum,Complex.mul_re,pow_two] using hR
  have hIsq : (∑ i : Fin d, (z i).im^2)=0 := by
    simpa [PiLp.inner_apply,RCLike.inner_apply,complexify_coordinate,imagVec,
      Complex.im_sum,Complex.mul_im,pow_two] using hI
  have hRzero : realVec d z = 0 := by
    apply norm_eq_zero.mp
    have H : ‖realVec d z‖^2=0 := by
      rw [PiLp.norm_sq_eq_of_L2 (fun _ : Fin d => ℝ)]
      simpa [realVec,Real.norm_eq_abs,sq_abs] using hRsq
    nlinarith only [H]
  have hIzero : imagVec d z = 0 := by
    apply norm_eq_zero.mp
    have H : ‖imagVec d z‖^2=0 := by
      rw [PiLp.norm_sq_eq_of_L2 (fun _ : Fin d => ℝ)]
      simpa [imagVec,Real.norm_eq_abs,sq_abs] using hIsq
    nlinarith only [H]
  ext i
  · have H := congrArg (fun w : Vec d => w i) hRzero
    simpa [realVec] using H
  · have H := congrArg (fun w : Vec d => w i) hIzero
    simpa [imagVec] using H

/-- The native weak momentum equation, with its actual original
velocity and gradient, supplies the projected vector weak derivative.
No additional distributional mode equation is assumed. -/
theorem native_modal_weakDerivative {d : ℕ} {ν : ℝ} {a : Field (periodic d)}
    (p : LHPath (periodic d) ν a) (hν : 0 < ν)
    (k : Lattice d) {T : ℝ} (hT : 0 < T) :
    WeakTime.WeakDerivativeOn T
      (fun t => torusFourier d (p.1 t) k) (modalRHS d ν p.1 k) := by
  intro η he
  let z (t : ℝ) := torusFourier d (p.1 t) k
  let v (t : ℝ) := modalRHS d ν p.1 k t
  let A (t : ℝ) := deriv η t • z t
  let B (t : ℝ) := η t • v t
  let R : CVec d := (∫ t in 0..T, A t)+(∫ t in 0..T, B t)
  have hz : IntervalIntegrable z volume 0 T :=
    ((modal_continuous p k).mono Icc_subset_Ici_self).intervalIntegrable_of_Icc hT.le
  have hv : IntervalIntegrable v volume 0 T := modalRHS_integrable p hν k hT.le
  have hA : IntervalIntegrable A volume 0 T :=
    hz.continuousOn_smul (he.1.continuous_deriv (by simp)).continuousOn
  have hB : IntervalIntegrable B volume 0 T :=
    hv.continuousOn_smul he.1.continuous.continuousOn
  have hRA : (∫ t in 0..T, waveRead d k (A t))=0 := by
    calc
      _ = ∫ _ in 0..T, (0:ℂ) := by
        apply intervalIntegral.integral_congr
        intro t ht
        rw [uIcc_of_le hT.le] at ht
        dsimp only [A,z]
        rw [map_smul,path_wave_zero p k ht.1,smul_zero]
      _ = _ := by simp
  have hRB : (∫ t in 0..T, waveRead d k (B t))=0 := by
    calc
      _ = ∫ _ in 0..T, (0:ℂ) := by
        apply intervalIntegral.integral_congr
        intro t ht
        rw [uIcc_of_le hT.le] at ht
        dsimp only [B,v]
        rw [map_smul,modalRHS_wave_zero p k ht.1,smul_zero]
      _ = _ := by simp
  have hRwave : waveRead d k R = 0 := by
    dsimp only [R]
    rw [map_add,← (waveRead d k).intervalIntegral_comp_comm hA,
      ← (waveRead d k).intervalIntegral_comp_comm hB,hRA,hRB,add_zero]
  change R = 0
  apply transverse_read_separates d k R hRwave
  intro b hb real
  have H := scalar_modal_weakDerivative p hν k b hb real hT η he
  dsimp only [R]
  rw [map_add,← (read d b real).intervalIntegral_comp_comm hA,
    ← (read d b real).intervalIntegral_comp_comm hB]
  simp only [A,B,z,v,map_smul,modalRHS_read d ν p.1 k b hb real]
  exact H

/-- The original Fourier mode has an exact absolutely continuous
primitive on every closed finite time slab, now without a modal
distributional-equation premise. -/
theorem native_modal_primitive {d : ℕ} {ν : ℝ} {a : Field (periodic d)}
    (p : LHPath (periodic d) ν a) (hν : 0 < ν)
    (k : Lattice d) {T : ℝ} (hT : 0 < T) :
    let y (t : ℝ) := torusFourier d a k + ∫ r in 0..t, modalRHS d ν p.1 k r
    AbsolutelyContinuousOnInterval y 0 T ∧
      EqOn (fun t => torusFourier d (p.1 t) k) y (Icc 0 T) ∧
      ∀ᵐ r, r ∈ Icc 0 T → HasDerivAt y (modalRHS d ν p.1 k r) r := by
  obtain ⟨c,hac,eq,hd⟩ := modal_primitive_of_weak p hν k hT
    (native_modal_weakDerivative p hν k hT)
  have hc : torusFourier d a k = c := by
    have H := eq (show (0:ℝ) ∈ Icc 0 T from ⟨le_rfl,hT.le⟩)
    simpa [p.2.initial] using H
  rw [hc]
  exact ⟨hac,eq,hd⟩

#check @transverse_read_separates
#check @native_modal_weakDerivative
#check @native_modal_primitive

end
end AttackOnStokes.Bridges.O2PeriodicVectorMomentum
