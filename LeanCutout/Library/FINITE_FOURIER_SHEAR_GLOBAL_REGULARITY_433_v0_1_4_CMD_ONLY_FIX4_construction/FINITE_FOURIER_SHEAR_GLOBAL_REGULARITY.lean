import ConcreteABCDUnifiedClosure
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

set_option autoImplicit false

noncomputable section

open Fefferman Fefferman.ConcreteReal
open scoped BigOperators Topology ContDiff

namespace FiniteFourierShear

/-- Integer Fourier wave number on the unit torus. -/
def wave (k : ℕ) : ℝ :=
  2 * Real.pi * (k : ℝ)

/-- Heat decay exponent for one shear mode. -/
def decay (ν : ℝ) (k : ℕ) : ℝ :=
  -ν * (wave k) ^ 2

/-- Time-dependent scalar coefficient. -/
def coeff (ν : ℝ) (c : ℕ → ℝ) (k : ℕ) (t : ℝ) : ℝ :=
  c k * Real.exp (decay ν k * t)

/-- One real cosine shear mode. -/
def mode (ν : ℝ) (c : ℕ → ℝ) (k : ℕ) (t y : ℝ) : ℝ :=
  coeff ν c k t * Real.cos (wave k * y)

/-- Finite Fourier shear profile. -/
def profile (ν : ℝ) (S : Finset ℕ) (c : ℕ → ℝ) (t y : ℝ) : ℝ :=
  Finset.sum S (fun k => mode ν c k t y)

/-- First spatial derivative of the finite shear profile. -/
def slopeTerm (ν : ℝ) (c : ℕ → ℝ) (k : ℕ) (t y : ℝ) : ℝ :=
  (-wave k * coeff ν c k t) * Real.sin (wave k * y)

def slope (ν : ℝ) (S : Finset ℕ) (c : ℕ → ℝ) (t y : ℝ) : ℝ :=
  Finset.sum S (fun k => slopeTerm ν c k t y)

/-- Second spatial derivative of the finite shear profile. -/
def curvatureTerm (ν : ℝ) (c : ℕ → ℝ) (k : ℕ) (t y : ℝ) : ℝ :=
  (-(wave k ^ 2) * coeff ν c k t) * Real.cos (wave k * y)

def curvature (ν : ℝ) (S : Finset ℕ) (c : ℕ → ℝ) (t y : ℝ) : ℝ :=
  Finset.sum S (fun k => curvatureTerm ν c k t y)

/-- Concrete 3D shear velocity: only the first component is active and it
depends only on the second spatial coordinate. -/
def velocity (ν : ℝ) (S : Finset ℕ) (c : ℕ → ℝ) : RVelocity :=
  fun x t i => if i = 0 then profile ν S c t (x 1) else 0

def pressure : RPressure :=
  fun _ _ => 0

def solution (ν : ℝ) (S : Finset ℕ) (c : ℕ → ℝ) :
    Solution realAnalysis where
  velocity := velocity ν S c
  pressure := pressure

/-- The datum is the time-zero finite Fourier shear.  The arbitrary value `1`
for viscosity is harmless because every heat multiplier is one at time zero. -/
def datum (S : Finset ℕ) (c : ℕ → ℝ) : RInitial :=
  fun x => velocity 1 S c x 0

/-- Intrinsic finite-Fourier-shear input class. -/
def FiniteFourierShearClass (u₀ : RInitial) : Prop :=
  ∃ S : Finset ℕ, ∃ c : ℕ → ℝ, u₀ = datum S c

private theorem decay_eq (ν : ℝ) (k : ℕ) :
    decay ν k = -ν * (wave k) ^ 2 := by
  rfl

private theorem mode_hasDerivAt_space
    (ν : ℝ) (c : ℕ → ℝ) (k : ℕ) (t y : ℝ) :
    HasDerivAt (fun s => mode ν c k t s) (slopeTerm ν c k t y) y := by
  have h :=
    ((hasDerivAt_const_mul (x := y) (wave k)).cos).const_mul
      (coeff ν c k t)
  have hs :
      slopeTerm ν c k t y =
        coeff ν c k t * (-Real.sin (wave k * y) * wave k) := by
    unfold slopeTerm
    ring
  rw [hs]
  simpa [mode] using h

private theorem slopeTerm_hasDerivAt_space
    (ν : ℝ) (c : ℕ → ℝ) (k : ℕ) (t y : ℝ) :
    HasDerivAt (fun s => slopeTerm ν c k t s)
      (curvatureTerm ν c k t y) y := by
  have h :=
    ((hasDerivAt_const_mul (x := y) (wave k)).sin).const_mul
      (-wave k * coeff ν c k t)
  have hc :
      curvatureTerm ν c k t y =
        (-wave k * coeff ν c k t) *
          (Real.cos (wave k * y) * wave k) := by
    unfold curvatureTerm
    ring
  rw [hc]
  simpa [slopeTerm] using h

private theorem mode_hasDerivAt_time
    (ν : ℝ) (c : ℕ → ℝ) (k : ℕ) (t y : ℝ) :
    HasDerivAt (fun s => mode ν c k s y)
      (ν * curvatureTerm ν c k t y) t := by
  have h :=
    (((hasDerivAt_const_mul (x := t) (decay ν k)).exp).const_mul
      (c k)).mul_const (Real.cos (wave k * y))
  have ht :
      ν * curvatureTerm ν c k t y =
        (c k * (Real.exp (decay ν k * t) * decay ν k)) *
          Real.cos (wave k * y) := by
    unfold curvatureTerm coeff decay
    ring
  rw [ht]
  simpa [mode, coeff] using h

theorem profile_hasDerivAt_space
    (ν : ℝ) (S : Finset ℕ) (c : ℕ → ℝ) (t y : ℝ) :
    HasDerivAt (profile ν S c t) (slope ν S c t y) y := by
  unfold profile slope
  exact HasDerivAt.fun_sum
    (u := S)
    (A := fun k s => mode ν c k t s)
    (A' := fun k => slopeTerm ν c k t y)
    (fun k _ => mode_hasDerivAt_space ν c k t y)

theorem slope_hasDerivAt_space
    (ν : ℝ) (S : Finset ℕ) (c : ℕ → ℝ) (t y : ℝ) :
    HasDerivAt (slope ν S c t) (curvature ν S c t y) y := by
  unfold slope curvature
  exact HasDerivAt.fun_sum
    (u := S)
    (A := fun k s => slopeTerm ν c k t s)
    (A' := fun k => curvatureTerm ν c k t y)
    (fun k _ => slopeTerm_hasDerivAt_space ν c k t y)

theorem profile_hasDerivAt_time
    (ν : ℝ) (S : Finset ℕ) (c : ℕ → ℝ) (t y : ℝ) :
    HasDerivAt (fun s => profile ν S c s y)
      (ν * curvature ν S c t y) t := by
  have h := HasDerivAt.fun_sum
    (u := S)
    (A := fun k s => mode ν c k s y)
    (A' := fun k => ν * curvatureTerm ν c k t y)
    (fun k _ => mode_hasDerivAt_time ν c k t y)
  unfold profile curvature
  simpa [Finset.mul_sum] using h

theorem profile_joint_contDiff
    (ν : ℝ) (S : Finset ℕ) (c : ℕ → ℝ) :
    ContDiff ℝ ⊤ (fun z : ℝ × ℝ => profile ν S c z.1 z.2) := by
  unfold profile
  apply ContDiff.sum
  intro k hk
  unfold mode coeff decay wave
  fun_prop

theorem velocity_component_contDiff
    (ν : ℝ) (S : Finset ℕ) (c : ℕ → ℝ) (i : Fin 3) :
    ContDiff ℝ ⊤
      (fun z : RSpace × ℝ => velocity ν S c z.1 z.2 i) := by
  by_cases hi : i = 0
  · subst i
    simp only [velocity, if_pos]
    exact (profile_joint_contDiff ν S c).comp
      (contDiff_snd.prodMk
        ((contDiff_apply ℝ ℝ (1 : Fin 3)).comp contDiff_fst))
  · have hzero :
        ContDiff ℝ ⊤ (fun _ : RSpace × ℝ => (0 : ℝ)) :=
      contDiff_const
    simpa [velocity, hi] using hzero

theorem velocity_smooth
    (ν : ℝ) (S : Finset ℕ) (c : ℕ → ℝ) :
    vectorSmooth realAnalysis (velocity ν S c) := by
  intro i
  change ContDiffOn ℝ ⊤
    (fun z : RSpace × ℝ => velocity ν S c z.1 z.2 i)
    {z : RSpace × ℝ | 0 ≤ z.2}
  exact (velocity_component_contDiff ν S c i).contDiffOn

theorem pressure_smooth :
    smoothClosedHalfSpaceReal pressure := by
  change ContDiffOn ℝ ⊤
    (fun _ : RSpace × ℝ => (0 : ℝ))
    {z : RSpace × ℝ | 0 ≤ z.2}
  exact contDiff_const.contDiffOn

private theorem coord_dx
    {f : ℝ → ℝ} {b : ℝ} (j : Fin 3) (x : RSpace)
    (hf : HasDerivAt f b (x 1)) :
    spatialDerivative j (fun y : RSpace => f (y 1)) x =
      if j = 1 then b else 0 := by
  change (fderiv ℝ (f ∘ fun y : RSpace => y 1) x) (basisDirection j) =
    if j = 1 then b else 0
  rw [(hf.comp_hasFDerivAt x
    (hasFDerivAt_apply (𝕜 := ℝ) (1 : Fin 3) x)).fderiv]
  change b * (if (1 : Fin 3) = j then 1 else 0) =
    if j = 1 then b else 0
  by_cases hj : j = 1
  · subst j
    simp
  · simp [hj, Ne.symm hj]

theorem dx_velocity
    (ν : ℝ) (S : Finset ℕ) (c : ℕ → ℝ)
    (j i : Fin 3) (t : ℝ) (x : RSpace) :
    spatialDerivative j (fun y => velocity ν S c y t i) x =
      if i = 0 ∧ j = 1 then slope ν S c t (x 1) else 0 := by
  by_cases hi : i = 0
  · subst i
    simpa [velocity] using
      coord_dx j x (profile_hasDerivAt_space ν S c t (x 1))
  · simp [velocity, hi, spatialDerivative]

theorem dxx_velocity
    (ν : ℝ) (S : Finset ℕ) (c : ℕ → ℝ)
    (j i : Fin 3) (t : ℝ) (x : RSpace) :
    spatialDerivative j
      (fun y => spatialDerivative j
        (fun z => velocity ν S c z t i) y) x =
      if i = 0 ∧ j = 1 then curvature ν S c t (x 1) else 0 := by
  have hfun :
      (fun y => spatialDerivative j
        (fun z => velocity ν S c z t i) y) =
      (fun y => if i = 0 ∧ j = 1
        then slope ν S c t (y 1) else 0) := by
    funext y
    exact dx_velocity ν S c j i t y
  rw [hfun]
  by_cases h : i = 0 ∧ j = 1
  · rcases h with ⟨rfl, rfl⟩
    simpa using coord_dx 1 x
      (slope_hasDerivAt_space ν S c t (x 1))
  · simp [h, spatialDerivative]

theorem laplacian_velocity
    (ν : ℝ) (S : Finset ℕ) (c : ℕ → ℝ)
    (i : Fin 3) (t : ℝ) (x : RSpace) :
    laplacian realAnalysis (fun y => velocity ν S c y t i) x =
      if i = 0 then curvature ν S c t (x 1) else 0 := by
  change
    sum3 realAnalysis
      (fun j => spatialDerivative j
        (fun y => spatialDerivative j
          (fun z => velocity ν S c z t i) y) x) =
      if i = 0 then curvature ν S c t (x 1) else 0
  simp [sum3, realAnalysis, dxx_velocity]

theorem dt_velocity
    (ν : ℝ) (S : Finset ℕ) (c : ℕ → ℝ)
    (i : Fin 3) (t : ℝ) (x : RSpace) :
    timeDerivative (fun r => velocity ν S c x r i) t =
      if i = 0 then ν * curvature ν S c t (x 1) else 0 := by
  unfold timeDerivative
  by_cases hi : i = 0
  · subst i
    simpa [velocity] using
      (profile_hasDerivAt_time ν S c t (x 1)).deriv
  · simpa [velocity, hi] using (hasDerivAt_const t (0 : ℝ)).deriv

/-- Exact vanishing of the nonlinear convection term for the whole finite
Fourier shear class. -/
theorem convection_zero
    (ν : ℝ) (S : Finset ℕ) (c : ℕ → ℝ)
    (i : Fin 3) (t : ℝ) (x : RSpace) :
    sum3 realAnalysis
      (fun j => velocity ν S c x t j *
        spatialDerivative j (fun y => velocity ν S c y t i) x) = 0 := by
  have hdx0 :
      spatialDerivative (0 : Fin 3)
        (fun y => velocity ν S c y t i) x = 0 := by
    rw [dx_velocity]
    simp
  rw [show sum3 realAnalysis
      (fun j => velocity ν S c x t j *
        spatialDerivative j (fun y => velocity ν S c y t i) x) =
      (velocity ν S c x t 0 *
          spatialDerivative 0 (fun y => velocity ν S c y t i) x) +
      (velocity ν S c x t 1 *
          spatialDerivative 1 (fun y => velocity ν S c y t i) x) +
      (velocity ν S c x t 2 *
          spatialDerivative 2 (fun y => velocity ν S c y t i) x) by rfl]
  rw [hdx0]
  simp [velocity]

theorem divergence_zero
    (ν : ℝ) (S : Finset ℕ) (c : ℕ → ℝ)
    (t : ℝ) (x : RSpace) :
    sum3 realAnalysis
      (fun i => spatialDerivative i
        (fun y => velocity ν S c y t i) x) = 0 := by
  rw [show sum3 realAnalysis
      (fun i => spatialDerivative i
        (fun y => velocity ν S c y t i) x) =
      spatialDerivative 0 (fun y => velocity ν S c y t 0) x +
      spatialDerivative 1 (fun y => velocity ν S c y t 1) x +
      spatialDerivative 2 (fun y => velocity ν S c y t 2) x by rfl]
  simp [dx_velocity]

theorem pressure_dx_zero
    (i : Fin 3) (t : ℝ) (x : RSpace) :
    spatialDerivative i (fun y => pressure y t) x = 0 := by
  simp [pressure, spatialDerivative]

theorem momentum
    (ν : PositiveViscosity realAnalysis)
    (S : Finset ℕ) (c : ℕ → ℝ) :
    clause01 realAnalysis ν (zeroForce realAnalysis)
      (solution ν.val S c) := by
  intro x t ht i
  change
    timeDerivative (fun r => velocity ν.val S c x r i) t +
      sum3 realAnalysis
        (fun j => velocity ν.val S c x t j *
          spatialDerivative j
            (fun y => velocity ν.val S c y t i) x)
    =
    ν.val * laplacian realAnalysis
        (fun y => velocity ν.val S c y t i) x
      + -(spatialDerivative i (fun y => pressure y t) x) + 0
  rw [dt_velocity, convection_zero, laplacian_velocity, pressure_dx_zero]
  by_cases hi : i = 0 <;> simp [hi]

theorem solenoidal
    (ν : ℝ) (S : Finset ℕ) (c : ℕ → ℝ) :
    clause02 realAnalysis (solution ν S c) := by
  intro x t ht
  exact divergence_zero ν S c t x

private theorem mode_period_one
    (ν : ℝ) (c : ℕ → ℝ) (k : ℕ) (t y : ℝ) :
    mode ν c k t (y + 1) = mode ν c k t y := by
  unfold mode
  rw [show wave k * (y + 1) =
      wave k * y + (k : ℝ) * (2 * Real.pi) by
        unfold wave
        ring]
  rw [Real.cos_add_nat_mul_two_pi]

theorem profile_period_one
    (ν : ℝ) (S : Finset ℕ) (c : ℕ → ℝ) (t y : ℝ) :
    profile ν S c t (y + 1) = profile ν S c t y := by
  unfold profile
  apply Finset.sum_congr rfl
  intro k hk
  exact mode_period_one ν c k t y

theorem velocity_periodic
    (ν : ℝ) (S : Finset ℕ) (c : ℕ → ℝ) :
    vectorPeriodic realAnalysis (velocity ν S c) := by
  intro x t ht j
  funext i
  by_cases hj : (1 : Fin 3) = j
  · subst j
    simp [velocity, unitShift, realAnalysis, profile_period_one]
  · simp [velocity, unitShift, realAnalysis, hj]

theorem pressure_periodic :
    pressurePeriodic realAnalysis pressure := by
  intro x t ht j
  rfl

theorem velocity_zero_independent
    (ν μ : ℝ) (S : Finset ℕ) (c : ℕ → ℝ) (x : RSpace) :
    velocity ν S c x 0 = velocity μ S c x 0 := by
  funext i
  by_cases hi : i = 0
  · subst i
    simp [velocity, profile, mode, coeff]
  · simp [velocity, hi]

theorem initial_clause
    (ν : ℝ) (S : Finset ℕ) (c : ℕ → ℝ) :
    clause03 realAnalysis (datum S c) (solution ν S c) := by
  intro x
  exact velocity_zero_independent ν 1 S c x

theorem datum_smooth
    (S : Finset ℕ) (c : ℕ → ℝ) :
    initialSmooth realAnalysis (datum S c) := by
  intro i
  change ContDiff ℝ ⊤ (fun x : RSpace => datum S c x i)
  unfold datum
  exact (velocity_component_contDiff 1 S c i).comp
    (contDiff_id.prodMk contDiff_const)

theorem datum_divergenceFree
    (S : Finset ℕ) (c : ℕ → ℝ) :
    initialDivergenceFree realAnalysis (datum S c) := by
  intro x
  change sum3 realAnalysis
    (fun i => spatialDerivative i (fun y => datum S c y i) x) = 0
  simpa [datum] using divergence_zero 1 S c 0 x

theorem datum_periodic
    (S : Finset ℕ) (c : ℕ → ℝ) :
    initialPeriodic realAnalysis (datum S c) := by
  intro x j
  change velocity 1 S c (unitShift realAnalysis x j) 0 =
    velocity 1 S c x 0
  exact velocity_periodic 1 S c x 0 (by norm_num) j

theorem datum_admissible
    (S : Finset ℕ) (c : ℕ → ℝ) :
    admissibleInitial realAnalysis .periodic (datum S c) :=
  ⟨datum_smooth S c, datum_divergenceFree S c, datum_periodic S c⟩

theorem global_solution
    (ν : PositiveViscosity realAnalysis)
    (S : Finset ℕ) (c : ℕ → ℝ) :
    globalSolution realAnalysis .periodic ν
      (datum S c) (zeroForce realAnalysis) (solution ν.val S c) := by
  refine ⟨momentum ν S c, solenoidal ν.val S c,
    initial_clause ν.val S c, velocity_periodic ν.val S c, ?_,
    pressure_periodic⟩
  exact ⟨velocity_smooth ν.val S c, pressure_smooth⟩

theorem has_global_solution
    (ν : PositiveViscosity realAnalysis)
    (S : Finset ℕ) (c : ℕ → ℝ) :
    hasGlobalSolution realAnalysis .periodic ν
      (datum S c) (zeroForce realAnalysis) :=
  ⟨solution ν.val S c, global_solution ν S c⟩

/--
Unconditional concrete periodic NSE regularity of the finite Fourier shear
class.  Fourier support and amplitudes are arbitrary finite data; no smallness
hypothesis occurs.
-/
theorem FINITE_FOURIER_SHEAR_GLOBAL_REGULARITY
    (ν : PositiveViscosity realAnalysis)
    (u₀ : RInitial)
    (hu : FiniteFourierShearClass u₀) :
    admissibleInitial realAnalysis .periodic u₀ ∧
      hasGlobalSolution realAnalysis .periodic ν u₀
        (zeroForce realAnalysis) := by
  rcases hu with ⟨S, c, rfl⟩
  exact ⟨datum_admissible S c, has_global_solution ν S c⟩

/-- Every finite Fourier datum is in the class by construction. -/
theorem datum_mem_class
    (S : Finset ℕ) (c : ℕ → ℝ) :
    FiniteFourierShearClass (datum S c) :=
  ⟨S, c, rfl⟩

end FiniteFourierShear
