import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Spine.Bridges.M9_1

/-! # M9.3 · FDSN_EXPLICIT_REGULAR_WITNESSES

Scope. Take n≥2 and a smooth bump β supported in (a,b)⊂(0,∞) with β(t₀)=1. Use zero pressure and
the zero initial state.

Registered identity. Tⁿ: f=(β′+4π²νβ)sin(2πx₂)e₁. ℝⁿ: u=βw, f=β′w−νβΔw+β²(w·∇)w. In both cases
N(u,0,f)=0.

Proof status in the dossier. Derived on the registered inputs. Manufactures regular forced
witnesses for n≥2. The arbitrary-dimensional spatial derivative identifications are paper
deductions; the copied curl statements are three-dimensional.

Dossier: endpoints/subspines/M9.3.md
-/

namespace AttackOnStokes.Bridges.M9_3

noncomputable section

open MeasureTheory
open scoped Topology ENNReal BigOperators InnerProductSpace

/-- Parameters to identify with the native objects at this bridge and horizon. -/
structure Context (X : Type*) where
  nu : ℝ
  shear : ℕ → X
  bump : ℕ → X
  lapBump : ℕ → X
  advBump : ℕ → X
  beta : ℝ → ℝ
  betaDt : ℝ → ℝ
  periodic : ℕ → (ℝ → X) → (ℝ → X) → Prop
  euclidean : ℕ → (ℝ → X) → (ℝ → X) → Prop

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] (ctx : Context X)

/-- A single shear solves the forced equation on every unit Tⁿ, n≥2. Inputs:
exists_normalized_time_bump. -/
def step1 : Prop :=
  ∀ n, 2 ≤ n → ctx.periodic n (fun t => ctx.beta t • ctx.shear n) (fun t => (ctx.betaDt t + 4 *
    Real.pi ^ 2 * ctx.nu * ctx.beta t) • ctx.shear n)

/-- A compact spatial bump gives a Euclidean solution for every n≥2. Inputs:
exists_normalized_time_bump, divergence_curl, hasCompactSupport_curl. -/
def step2 : Prop :=
  ∀ n, 2 ≤ n → ctx.euclidean n (fun t => ctx.beta t • ctx.bump n) (fun t => ctx.betaDt t • ctx.bump
    n - (ctx.nu * ctx.beta t) • ctx.lapBump n + ctx.beta t ^ 2 • ctx.advBump n)

/-- Both are nonzero global smooth witnesses from rest. Inputs: S1, S2. -/
def step3 : Prop :=
  ∀ n : ℕ, 2 ≤ n →
    let shearPath := fun t => ctx.beta t • ctx.shear n
    let bumpPath := fun t => ctx.beta t • ctx.bump n
    shearPath 0 = 0 ∧ (∃ t, shearPath t ≠ 0) ∧ bumpPath 0 = 0 ∧ (∃ t, bumpPath t ≠ 0)

/-- Scoped conclusion of the dossier. -/
def conclusion : Prop :=
  step1 ctx ∧ step2 ctx ∧ step3 ctx

end

noncomputable section
open M9_1
open scoped ContDiff
variable {d : ℕ}

def timeProfile (β : ℝ → ℝ) (hβ : ContDiff ℝ ∞ β)
    (w : Spatial d → Spatial d) (hw : ContDiff ℝ ∞ w) : Field d :=
  ⟨fun z => β z.1 • w z.2, (hβ.comp contDiff_fst).smul (hw.comp contDiff_snd)⟩

private theorem profileDerivative (β : ℝ → ℝ) (hβ : ContDiff ℝ ∞ β)
    (w : Spatial d → Spatial d) (hw : ContDiff ℝ ∞ w) (z v : Spacetime d) :
    fderiv ℝ (timeProfile β hβ w hw).val z v =
      β z.1 • fderiv ℝ w z.2 v.2 + ((deriv β z.1) * v.1) • w z.2 := by
  let t := ContinuousLinearMap.fst ℝ ℝ (Spatial d)
  let x := ContinuousLinearMap.snd ℝ ℝ (Spatial d)
  have ht := ((hβ.differentiable (by norm_num) z.1).hasDerivAt.hasFDerivAt).comp z
    (t.hasFDerivAt)
  have hx := ((hw.differentiable (by norm_num) z.2).hasFDerivAt).comp z (x.hasFDerivAt)
  have hf := (ht.smul hx).fderiv
  change fderiv ℝ ((β ∘ (Prod.fst : Spacetime d → ℝ)) • (w ∘ (Prod.snd : Spacetime d → Spatial d))) z v = _
  rw [hf]
  simp [t, x, mul_comm]

def spatialDir (e : Spatial d) (w : Spatial d → Spatial d) (x : Spatial d) :=
  fderiv ℝ w x e

private theorem smoothDir (e : Spatial d) {w : Spatial d → Spatial d} (hw : ContDiff ℝ ∞ w) :
    ContDiff ℝ ∞ (spatialDir e w) := (hw.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

private theorem space_profile (β : ℝ → ℝ) (hβ : ContDiff ℝ ∞ β)
    (w : Spatial d → Spatial d) (hw : ContDiff ℝ ∞ w) (e : Spatial d) :
    directional (0, e) (timeProfile β hβ w hw) =
      timeProfile β hβ (spatialDir e w) (smoothDir _ hw) := by
  apply Subtype.ext
  funext z
  change fderiv ℝ _ z (0, e) = _
  rw [profileDerivative]
  simp [timeProfile, spatialDir]

/-- The manufactured force equals the native differential, with the time
derivative, Laplacian and self-transport computed on the same velocity. -/
theorem profile_force (ν : ℝ) (β : ℝ → ℝ) (hβ : ContDiff ℝ ∞ β)
    (w : Spatial d → Spatial d) (hw : ContDiff ℝ ∞ w) (z : Spacetime d) :
    (differential ν (timeProfile β hβ w hw)).val z =
      deriv β z.1 • w z.2 -
        (ν * β z.1) • (∑ i : Fin d, spatialDir (Pi.single i 1) (spatialDir (Pi.single i 1) w) z.2) +
        β z.1 ^ 2 • fderiv ℝ w z.2 (w z.2) := by
  let u := timeProfile β hβ w hw
  have dt : (directional (1, 0) u).val z = deriv β z.1 • w z.2 := by
    change fderiv ℝ _ z (1, 0) = _
    rw [profileDerivative]
    simp
  have adv : (transport u u).val z = β z.1 ^ 2 • fderiv ℝ w z.2 (w z.2) := by
    change fderiv ℝ _ z (0, β z.1 • w z.2) = _
    rw [profileDerivative]
    simp [pow_two, smul_smul]
  have lap : (spatialLaplacian u).val z =
      β z.1 • (∑ i : Fin d, spatialDir (Pi.single i 1) (spatialDir (Pi.single i 1) w) z.2) := by
    simp only [spatialLaplacian, spaceAxis, LinearMap.sum_apply, LinearMap.comp_apply, u, space_profile, Finset.smul_sum]
    simp [timeProfile]
  change (directional (1, 0) u).val z - ν • (spatialLaplacian u).val z + (transport u u).val z = _
  rw [dt, lap, adv, smul_smul]

private def phase (j : Fin d) : Spatial d →L[ℝ] ℝ :=
  (2 * Real.pi) • ContinuousLinearMap.proj j

def sineShear (i j : Fin d) (x : Spatial d) : Spatial d :=
  Real.sin (phase j x) • Pi.single i 1

private def cosineShear (i j : Fin d) (x : Spatial d) : Spatial d :=
  Real.cos (phase j x) • Pi.single i 1

theorem smooth_sineShear (i j : Fin d) : ContDiff ℝ ∞ (sineShear i j) :=
  (Real.contDiff_sin.comp (phase j).contDiff).smul contDiff_const

private theorem sine_derivative (i j : Fin d) (v x : Spatial d) :
    spatialDir v (sineShear i j) x = (2 * Real.pi * v j) • cosineShear i j x := by
  have h := (((phase j).hasFDerivAt (x := x)).sin.smul_const ((Pi.single i 1 : Spatial d))).fderiv
  change fderiv ℝ _ x v = _
  rw [show sineShear i j = fun y => Real.sin (phase j y) • Pi.single i 1 from rfl, h]
  simp [cosineShear, phase, smul_smul, mul_comm, mul_left_comm]
  ring

private theorem cosine_derivative (i j : Fin d) (v x : Spatial d) :
    spatialDir v (cosineShear i j) x = -(2 * Real.pi * v j) • sineShear i j x := by
  have h := (((phase j).hasFDerivAt (x := x)).cos.smul_const ((Pi.single i 1 : Spatial d))).fderiv
  change fderiv ℝ _ x v = _
  rw [show cosineShear i j = fun y => Real.cos (phase j y) • Pi.single i 1 from rfl, h]
  simp [sineShear, phase, smul_smul, mul_comm, mul_left_comm]
  ring

private theorem shear_second (i j k : Fin d) (x : Spatial d) :
    spatialDir (Pi.single k 1) (spatialDir (Pi.single k 1) (sineShear i j)) x =
      if k = j then -(4 * Real.pi ^ 2) • sineShear i j x else 0 := by
  rw [show spatialDir (Pi.single k 1) (sineShear i j) =
    (2 * Real.pi * ((Pi.single k 1 : Spatial d) j)) • cosineShear i j from funext (sine_derivative i j _)]
  have hc : ContDiff ℝ ∞ (cosineShear i j) :=
    (Real.contDiff_cos.comp (phase j).contDiff).smul contDiff_const
  unfold spatialDir
  rw [fderiv_const_smul (hc.differentiable (by norm_num) x)]
  change (2 * Real.pi * ((Pi.single k 1 : Spatial d) j)) • spatialDir (Pi.single k 1) (cosineShear i j) x = _
  rw [cosine_derivative]
  split_ifs with h
  · subst k
    simp only [Pi.single_eq_same, mul_one, smul_smul]
    congr 1
    ring
  · simp [Pi.single_eq_of_ne (Ne.symm h)]

theorem shear_force (ν : ℝ) (i j : Fin d) (hij : i ≠ j) (β : ℝ → ℝ)
    (hβ : ContDiff ℝ ∞ β) (z : Spacetime d) :
    (differential ν (timeProfile β hβ (sineShear i j) (smooth_sineShear i j))).val z =
      (deriv β z.1 + 4 * Real.pi ^ 2 * ν * β z.1) • sineShear i j z.2 := by
  rw [profile_force]
  simp_rw [shear_second]
  have hadv : fderiv ℝ (sineShear i j) z.2 (sineShear i j z.2) = 0 := by
    change spatialDir _ _ _ = _
    rw [sine_derivative]
    simp [sineShear, Pi.single_eq_of_ne hij.symm]
  rw [hadv]
  simp [smul_smul]
  module

/-- In every dimension with distinct coordinates, the two nonzero
components are opposite crossed partial derivatives of the same potential. -/
def curlBump (i j : Fin d) (χ : Spatial d → ℝ) (x : Spatial d) : Spatial d :=
  fderiv ℝ χ x (Pi.single j 1) • Pi.single i 1 -
    fderiv ℝ χ x (Pi.single i 1) • Pi.single j 1

theorem smooth_curlBump (i j : Fin d) {χ : Spatial d → ℝ} (hc : ContDiff ℝ ∞ χ) :
    ContDiff ℝ ∞ (curlBump i j χ) := by
  have smooth (e : Spatial d) : ContDiff ℝ ∞ (fun x => fderiv ℝ χ x e) :=
    (hc.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  exact ((smooth _).smul contDiff_const).sub ((smooth _).smul contDiff_const)

theorem compact_curlBump (i j : Fin d) {χ : Spatial d → ℝ} (hc : HasCompactSupport χ) :
    HasCompactSupport (curlBump i j χ) := by
  exact ((hc.fderiv_apply (𝕜 := ℝ) (Pi.single j 1)).smul_right (f' := fun _ => (Pi.single i 1 : Spatial d))).sub
    ((hc.fderiv_apply (𝕜 := ℝ) (Pi.single i 1)).smul_right (f' := fun _ => (Pi.single j 1 : Spatial d)))

private theorem component_derivative (χ : Spatial d → ℝ) (hc : ContDiff ℝ ∞ χ)
    (x e v : Spatial d) :
    fderiv ℝ (fun y => fderiv ℝ χ y e) x v = (fderiv ℝ (fderiv ℝ χ) x v) e := by
  let ev := ContinuousLinearMap.apply ℝ ℝ e
  have h := ev.hasFDerivAt.comp x ((hc.fderiv_right (m := ∞) (by simp)).differentiable (by norm_num) x).hasFDerivAt
  exact congrArg (fun F : Spatial d →L[ℝ] ℝ => F v) h.fderiv

theorem divergence_curlBump (i j : Fin d) {χ : Spatial d → ℝ} (hc : ContDiff ℝ ∞ χ) (x : Spatial d) :
    ∑ k : Fin d, (spatialDir (Pi.single k 1) (curlBump i j χ) x) k = 0 := by
  let e (k : Fin d) : Spatial d := Pi.single k 1
  let p (k : Fin d) := fun y => fderiv ℝ χ y (e k)
  have hs (k : Fin d) : ContDiff ℝ ∞ (p k) := (hc.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  have hd (k : Fin d) := ((hs k).differentiable (by norm_num) x)
  have derivAt := ((hd j).hasFDerivAt.smul_const (e i)).sub ((hd i).hasFDerivAt.smul_const (e j))
  have formula (k : Fin d) : (spatialDir (e k) (curlBump i j χ) x) k =
      fderiv ℝ (p j) x (e k) * (e i k) - fderiv ℝ (p i) x (e k) * (e j k) := by
    change (fderiv ℝ ((fun y => p j y • e i) - (fun y => p i y • e j)) x (e k)) k = _
    rw [derivAt.fderiv]
    rfl
  change ∑ k, (spatialDir (e k) (curlBump i j χ) x) k = 0
  simp_rw [formula]
  rw [Finset.sum_sub_distrib]
  simp only [e, Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  apply sub_eq_zero.mpr
  simpa only [p, component_derivative χ hc] using
    hc.contDiffAt.isSymmSndFDerivAt (by
      simp only [minSmoothness_of_isRCLikeNormedField]
      exact WithTop.coe_le_coe.mpr (show (2 : ℕ∞) ≤ ⊤ from le_top)) (e i) (e j)

theorem divergence_sineShear (i j : Fin d) (hij : i ≠ j) (x : Spatial d) :
    ∑ k : Fin d, (spatialDir (Pi.single k 1) (sineShear i j) x) k = 0 := by
  apply Finset.sum_eq_zero
  intro k _
  rw [sine_derivative]
  by_cases hk : j = k
  · subst k
    simp [cosineShear, Pi.single_eq_of_ne hij.symm]
  · simp [Pi.single_eq_of_ne hk]

theorem periodic_shear (β : ℝ → ℝ) (hβ : ContDiff ℝ ∞ β) (i j : Fin d) :
    PeriodicLift (timeProfile β hβ (sineShear i j) (smooth_sineShear i j)) := by
  intro k
  apply Subtype.ext
  funext z
  change β (z.1 + 0) • (Real.sin (2 * Real.pi * (z.2 j + (k j : ℝ))) • Pi.single i 1) =
    β z.1 • (Real.sin (2 * Real.pi * z.2 j) • Pi.single i 1)
  rw [mul_add, mul_comm (2 * Real.pi) (k j : ℝ), Real.sin_add_int_mul_two_pi, add_zero]

theorem normalized_curl_potential (i : Fin d) :
    ∃ χ : Spatial d → ℝ, ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧
      fderiv ℝ χ 0 (Pi.single i 1) = 1 := by
  let b : ContDiffBump (0 : Spatial d) := ⟨1, 2, by norm_num, by norm_num⟩
  let c : Spatial d →L[ℝ] ℝ := ContinuousLinearMap.proj i
  let χ := fun x => b x * c x
  have he : χ =ᶠ[nhds 0] c := by
    filter_upwards [b.eventuallyEq_one] with x hx
    change b x * c x = c x
    rw [show b x = 1 from hx, one_mul]
  refine ⟨χ, b.contDiff.mul c.contDiff, b.hasCompactSupport.mul_right, ?_⟩
  rw [he.fderiv_eq (𝕜 := ℝ), c.fderiv]
  simp [c]

theorem normalized_time_profile :
    ∃ β : ℝ → ℝ, ContDiff ℝ ∞ β ∧ HasCompactSupport β ∧
      tsupport β ⊆ Set.Ioi (0 : ℝ) ∧ β 0 = 0 ∧ β 2 = 1 := by
  let b : ContDiffBump (2 : ℝ) := ⟨1/2, 1, by norm_num, by norm_num⟩
  refine ⟨b, b.contDiff, b.hasCompactSupport, ?_, b.zero_of_le_dist (by norm_num [b, Real.dist_eq]),
    b.eventuallyEq_one.self_of_nhds⟩
  intro t ht
  rw [b.tsupport_eq] at ht
  have h : |t - 2| ≤ 1 := by simpa [b, Real.dist_eq, Metric.mem_closedBall] using ht
  change 0 < t
  linarith [(abs_le.mp h).1]

theorem nonzero_profiles (i j : Fin d) (hij : i ≠ j) {β : ℝ → ℝ}
    (hβ : ContDiff ℝ ∞ β) (h0 : β 0 = 0) (h2 : β 2 = 1)
    {χ : Spatial d → ℝ} (hc : ContDiff ℝ ∞ χ) (hn : fderiv ℝ χ 0 (Pi.single i 1) = 1) :
    let a := timeProfile β hβ (sineShear i j) (smooth_sineShear i j)
    let w := timeProfile β hβ (curlBump i j χ) (smooth_curlBump i j hc)
    (∀ x, a.val (0, x) = 0 ∧ w.val (0, x) = 0) ∧
    a.val (2, fun _ => 1/4) i = 1 ∧ w.val (2, 0) j = -1 := by
  dsimp only
  constructor
  · intro x
    simp [timeProfile, h0]
  · have hphase : phase j (fun _ => (4 : ℝ)⁻¹) = Real.pi / 2 := by simp [phase]; ring
    simp [timeProfile, sineShear, curlBump, h2, hphase, Real.sin_pi_div_two, hn,
      Pi.single_eq_of_ne hij.symm]

theorem divergence_profile (β : ℝ → ℝ) (hβ : ContDiff ℝ ∞ β)
    (w : Spatial d → Spatial d) (hw : ContDiff ℝ ∞ w)
    (hdiv : ∀ x, ∑ k : Fin d, spatialDir (Pi.single k 1) w x k = 0) (z : Spacetime d) :
    ∑ k : Fin d, (directional (spaceAxis k) (timeProfile β hβ w hw)).val z k = 0 := by
  simp only [spaceAxis, space_profile]
  change ∑ k, β z.1 * spatialDir (Pi.single k 1) w z.2 k = _
  rw [← Finset.mul_sum, hdiv, mul_zero]

open MeasureTheory

/-- Finite spacetime kinetic energy and dissipation in the coordinate
Euclidean metric, measured componentwise on the indicated spatial domain. -/
def FiniteEnergyDissipation (u : Field d) (μ : Measure (Spatial d)) : Prop :=
  (∀ j, Integrable (fun z : Spacetime d => (u.val z j)^2) (volume.prod μ)) ∧
  ∀ k j, Integrable (fun z : Spacetime d => ((directional (spaceAxis k) u).val z j)^2) (volume.prod μ)

theorem profile_energy (β : ℝ → ℝ) (hβ : ContDiff ℝ ∞ β) (hb : HasCompactSupport β)
    (w : Spatial d → Spatial d) (hw : ContDiff ℝ ∞ w) (μ : Measure (Spatial d))
    (hval : ∀ j, Integrable (fun x => (w x j)^2) μ)
    (hgrad : ∀ k j : Fin d, Integrable (fun x => (spatialDir (Pi.single k 1) w x j)^2) μ) :
    FiniteEnergyDissipation (timeProfile β hβ w hw) μ := by
  have ht : Integrable (fun t => (β t)^2) volume := by
    apply Continuous.integrable_of_hasCompactSupport
    · exact hβ.continuous.pow 2
    · apply hb.mono
      intro t ht hz
      exact ht (by simp [hz])
  constructor
  · intro j
    simpa [timeProfile, mul_pow] using ht.mul_prod (hval j)
  · intro k j
    rw [spaceAxis, space_profile]
    simpa [timeProfile, mul_pow] using ht.mul_prod (hgrad k j)

theorem profile_energy_periodic_cell (β : ℝ → ℝ) (hβ : ContDiff ℝ ∞ β) (hb : HasCompactSupport β)
    (w : Spatial d → Spatial d) (hw : ContDiff ℝ ∞ w) :
    FiniteEnergyDissipation (timeProfile β hβ w hw)
      (volume.restrict (Set.Icc (0 : Spatial d) 1)) := by
  apply profile_energy _ _ hb
  · intro j
    exact (((continuous_apply j).comp hw.continuous).pow 2).integrableOn_Icc
  · intro k j
    exact (((continuous_apply j).comp (smoothDir _ hw).continuous).pow 2).integrableOn_Icc

theorem profile_energy_euclidean (β : ℝ → ℝ) (hβ : ContDiff ℝ ∞ β) (hb : HasCompactSupport β)
    (w : Spatial d → Spatial d) (hw : ContDiff ℝ ∞ w) (hc : HasCompactSupport w) :
    FiniteEnergyDissipation (timeProfile β hβ w hw) volume := by
  have hint (f : Spatial d → Spatial d) (hf : Continuous f) (hcomp : HasCompactSupport f)
      (j : Fin d) : Integrable (fun x => (f x j)^2) volume := by
    apply Continuous.integrable_of_hasCompactSupport
    · exact ((continuous_apply j).comp hf).pow 2
    · apply hcomp.mono
      intro x hx hz
      apply hx
      simp [hz]
  exact profile_energy β hβ hb w hw _ (hint _ hw.continuous hc)
    (fun k => hint _ (smoothDir _ hw).continuous (hc.fderiv_apply (𝕜 := ℝ) _))

/-- Every dimension at least two supplies the two explicit, nonzero
solenoidal profiles from rest. Their forces are `shear_force` and
`profile_force`; the latter retains the nonlinear transport of the bump. -/
theorem witnessesInDimension (d : ℕ) (hd : 2 ≤ d) (ν : ℝ) :
    ∃ (i j : Fin d) (β : ℝ → ℝ) (χ : Spatial d → ℝ)
      (hβ : ContDiff ℝ ∞ β) (hc : ContDiff ℝ ∞ χ),
      let a := timeProfile β hβ (sineShear i j) (smooth_sineShear i j)
      let w := timeProfile β hβ (curlBump i j χ) (smooth_curlBump i j hc)
      HasCompactSupport β ∧ tsupport β ⊆ Set.Ioi (0 : ℝ) ∧ PeriodicLift a ∧
      HasCompactSupport (curlBump i j χ) ∧
      FiniteEnergyDissipation a (volume.restrict (Set.Icc (0 : Spatial d) 1)) ∧
      FiniteEnergyDissipation w volume ∧
      (∀ x, a.val (0, x) = 0 ∧ w.val (0, x) = 0) ∧
      a.val (2, fun _ => 1/4) i = 1 ∧ w.val (2, 0) j = -1 ∧
      (∀ z, (∑ k : Fin d, (directional (spaceAxis k) a).val z k) = 0 ∧
        (∑ k : Fin d, (directional (spaceAxis k) w).val z k) = 0) ∧
      (∀ z, (differential ν a).val z =
        (deriv β z.1 + 4 * Real.pi ^ 2 * ν * β z.1) • sineShear i j z.2) ∧
      (∀ z, (differential ν w).val z =
        deriv β z.1 • curlBump i j χ z.2 -
        (ν * β z.1) • (∑ k : Fin d, spatialDir (Pi.single k 1)
          (spatialDir (Pi.single k 1) (curlBump i j χ)) z.2) +
        β z.1 ^ 2 • fderiv ℝ (curlBump i j χ) z.2 (curlBump i j χ z.2)) := by
  let i : Fin d := ⟨0, by omega⟩
  let j : Fin d := ⟨1, by omega⟩
  have hij : i ≠ j := by intro eq; have h := congrArg Fin.val eq; exact Nat.zero_ne_one h
  obtain ⟨β, hβ, hb, ht, h0, h2⟩ := normalized_time_profile
  obtain ⟨χ, hc, hcomp, hn⟩ := normalized_curl_potential i
  obtain ⟨rest, hn1, hn2⟩ := nonzero_profiles i j hij hβ h0 h2 hc hn
  exact ⟨i, j, β, χ, hβ, hc, hb, ht, periodic_shear β hβ i j,
    compact_curlBump i j hcomp, profile_energy_periodic_cell β hβ hb _ _,
    profile_energy_euclidean β hβ hb _ _ (compact_curlBump i j hcomp), rest, hn1, hn2, fun z =>
      ⟨divergence_profile β hβ _ _ (divergence_sineShear i j hij) z,
       divergence_profile β hβ _ _ (divergence_curlBump i j hc) z⟩,
    shear_force ν i j hij β hβ, profile_force ν β hβ _ _⟩

/-- Three real coefficients encode a linear combination of the spatial bump,
its Laplacian and its self-transport. On a shear only the first coefficient
is needed. Evaluating these coefficients gives the actual fields in each
dimension while the public bridge keeps one coefficient carrier. -/
abbrev Coeff := Fin 3 → ℝ

def manufacturedContext (ν : ℝ) (β : ℝ → ℝ) : Context Coeff where
  nu := ν
  shear _ := Pi.single 0 1
  bump _ := Pi.single 0 1
  lapBump _ := Pi.single 1 1
  advBump _ := Pi.single 2 1
  beta := β
  betaDt := deriv β
  periodic n v f := ∃ (i j : Fin n) (u : Field n), i ≠ j ∧ PeriodicLift u ∧
    (∀ x, u.val (0, x) = 0) ∧ (∃ z, u.val z ≠ 0) ∧
    FiniteEnergyDissipation u (volume.restrict (Set.Icc (0 : Spatial n) 1)) ∧
    (∀ z, ∑ k : Fin n, (directional (spaceAxis k) u).val z k = 0) ∧
    (∀ z, u.val z = v z.1 0 • sineShear i j z.2) ∧
    ∀ z, (differential ν u).val z = f z.1 0 • sineShear i j z.2
  euclidean n v f := ∃ (i j : Fin n) (χ : Spatial n → ℝ) (u : Field n),
    let w := curlBump i j χ
    i ≠ j ∧ ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧ HasCompactSupport w ∧
    (∀ x, u.val (0, x) = 0) ∧ (∃ z, u.val z ≠ 0) ∧ FiniteEnergyDissipation u volume ∧
    (∀ z, ∑ k : Fin n, (directional (spaceAxis k) u).val z k = 0) ∧
    (∀ z, u.val z = v z.1 0 • w z.2) ∧
    ∀ z, (differential ν u).val z = f z.1 0 • w z.2 +
      f z.1 1 • (∑ k : Fin n, spatialDir (Pi.single k 1) (spatialDir (Pi.single k 1) w) z.2) +
      f z.1 2 • fderiv ℝ w z.2 (w z.2)

private theorem distinct_axes (d : ℕ) (hd : 2 ≤ d) : ∃ i j : Fin d, i ≠ j :=
  ⟨⟨0, by omega⟩, ⟨1, by omega⟩, fun h => Nat.zero_ne_one (congrArg Fin.val h)⟩

set_option maxHeartbeats 500000 in
theorem manufacturedConclusion (ν : ℝ) :
    ∃ β : ℝ → ℝ, ContDiff ℝ ∞ β ∧ HasCompactSupport β ∧ tsupport β ⊆ Set.Ioi (0 : ℝ) ∧
      conclusion (manufacturedContext ν β) := by
  obtain ⟨β, hβ, hb, ht, h0, h2⟩ := normalized_time_profile
  refine ⟨β, hβ, hb, ht, ?_, ?_, ?_⟩
  · intro n hn
    obtain ⟨i, j, hij⟩ := distinct_axes n hn
    let u := timeProfile β hβ (sineShear i j) (smooth_sineShear i j)
    refine ⟨i, j, u, hij, periodic_shear β hβ i j, ?_, ?_, profile_energy_periodic_cell β hβ hb _ _,
      divergence_profile β hβ _ _ (divergence_sineShear i j hij), ?_, ?_⟩
    · intro x
      simp [u, timeProfile, h0]
    · refine ⟨(2, fun _ => 1/4), ?_⟩
      intro hz
      have hh := congrFun hz i
      have hphase : phase j (fun _ => (4 : ℝ)⁻¹) = Real.pi / 2 := by simp [phase]; ring
      simp [u, timeProfile, sineShear, hphase, h2] at hh
    · intro z
      simp [u, timeProfile, manufacturedContext]
    · intro z
      simpa [manufacturedContext] using shear_force ν i j hij β hβ z
  · intro n hn
    obtain ⟨i, j, hij⟩ := distinct_axes n hn
    obtain ⟨χ, hc, hcomp, hnz⟩ := normalized_curl_potential i
    let u := timeProfile β hβ (curlBump i j χ) (smooth_curlBump i j hc)
    refine ⟨i, j, χ, u, hij, hc, hcomp, compact_curlBump i j hcomp, ?_, ?_,
      profile_energy_euclidean β hβ hb _ _ (compact_curlBump i j hcomp),
      divergence_profile β hβ _ _ (divergence_curlBump i j hc), ?_, ?_⟩
    · intro x
      simp [u, timeProfile, h0]
    · refine ⟨(2, 0), ?_⟩
      intro hz
      have hh := congrFun hz j
      simp [u, timeProfile, curlBump, h2, hnz, Pi.single_eq_of_ne hij.symm] at hh
    · intro z
      simp [u, timeProfile, manufacturedContext]
    · intro z
      simpa [manufacturedContext, Pi.single_apply, sub_eq_add_neg] using
        profile_force ν β hβ _ (smooth_curlBump i j hc) z
  · intro n _
    have hne : (Pi.single (0 : Fin 3) (1 : ℝ) : Coeff) ≠ 0 := by
      intro h
      have hh := congrFun h 0
      simp at hh
    let e : Coeff := Pi.single 0 1
    have hz : β 0 • e = 0 := by rw [h0, zero_smul]
    have hn : β 2 • e ≠ 0 := by rw [h2, one_smul]; exact hne
    exact ⟨hz, ⟨2, hn⟩, hz, ⟨2, hn⟩⟩

end

end AttackOnStokes.Bridges.M9_3
