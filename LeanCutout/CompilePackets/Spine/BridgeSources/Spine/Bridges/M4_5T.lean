import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Analysis.Normed.Lp.SmoothApprox
import Mathlib.Analysis.InnerProductSpace.PiL2
import Spine.Bridges.M4_1T

/-! # M4.5T · Periodic smooth data and trajectory density

Scope. Fix the periodic Stokes graph and both its data and forcing coordinates. Record the
homogeneous critical metric on the mean-zero torus for CH01, preserving its original data
radius.

Registered identity. On Tⁿ, tr(v_j)=a_j and ‖v_j−u‖²_G=‖a_j−a‖²_s+ν⁻¹‖f_j−f‖²→0. For smooth a
take a_j=a.

Proof status in the dossier. Derived on the registered inputs. The periodic cutout covers
weighted T³ truncation and arbitrary-dimensional smooth Fourier synthesis. Combined with the
Stokes inverse and independent time approximation these give smooth-path density in the whole
graph and each smooth trace fiber.

Dossier: endpoints/subspines/M4.5T.md
-/

namespace AttackOnStokes.Bridges.M4_5T

noncomputable section

open MeasureTheory
open scoped Topology ENNReal BigOperators InnerProductSpace

/-- Parameters to identify with the native objects at this bridge and horizon. -/
structure Context (A F X : Type*) where
  smoothData : Set A
  smoothForce : Set F
  smoothPath : Set X
  trace : X → A
  solve : A → F → X
  nu : ℝ

variable {A F X : Type*} [NormedAddCommGroup A] [NormedAddCommGroup F] [NormedAddCommGroup X] (ctx : Context A F X)

/-- Real smooth transverse data and forcings are dense in the periodic coordinates. Inputs:
criticalSobolevCutoff_tendsto, cutoffCoeff_preserves_reality, cutoffCoeff_preserves_solenoidal. -/
def step1 : Prop :=
  Dense ctx.smoothData ∧ Dense ctx.smoothForce

/-- Each smoothed pair gives a physical reference smooth through the time endpoints. Inputs:
divergence_field, synthesis_smooth. -/
def step2 : Prop :=
  ∀ (a : ℕ → A) (f : ℕ → F) b g, Filter.Tendsto a Filter.atTop (nhds b) → Filter.Tendsto f
    Filter.atTop (nhds g) → (∀ n, ‖ctx.solve (a n) (f n) - ctx.solve b g‖ ^ 2 = ‖a n - b‖ ^ 2 + ‖f n
    - g‖ ^ 2 / ctx.nu) ∧ Filter.Tendsto (fun n => ctx.solve (a n) (f n)) Filter.atTop (nhds
    (ctx.solve b g))

/-- A prescribed smooth trace may be kept exactly. Inputs: S1, S2, physical_moment_summable,
field_coeff. -/
def step3 : Prop :=
  ∀ a ∈ ctx.smoothData, closure {u | u ∈ ctx.smoothPath ∧ ctx.trace u = a} = {u | ctx.trace u = a}

/-- Scoped conclusion of the dossier. -/
def conclusion : Prop :=
  step1 ctx ∧ step2 ctx ∧ step3 ctx

open Set Filter
open scoped ContDiff

/-- Finitely many frequencies with coefficients in a prescribed core. -/
noncomputable def finiteCore {I : Type*} (B : I → Type*) [∀ i, NormedAddCommGroup (B i)]
    (C : (i : I) → Set (B i)) : Set (lp B 2) := by
  classical
  exact {v | ∃ s : Finset I, ∃ f : (i : I) → B i, (∀ i ∈ s, f i ∈ C i) ∧
    v = ∑ i ∈ s, lp.single 2 i (f i)}

theorem denseFiniteCore {I : Type*} (B : I → Type*) [∀ i, NormedAddCommGroup (B i)]
    (C : (i : I) → Set (B i)) (dense : ∀ i, Dense (C i)) : Dense (finiteCore B C) := by
  classical
  intro u
  apply isClosed_closure.mem_of_tendsto (lp.hasSum_single (p := 2) (by norm_num) u)
  apply Eventually.of_forall
  intro s
  let synth (v : (i : I) → B i) := ∑ i ∈ s, lp.single 2 i (v i)
  have hc : Continuous synth := continuous_finsetSum _ fun i _ =>
    (lp.isometry_single (E := B) (p := 2) i).continuous.comp (continuous_apply i)
  have h := mem_closure_image (f := synth) (hc.continuousAt (x := (u : ∀ i, B i)))
    (dense_pi univ (fun i _ => dense i) (u : ∀ i, B i))
  refine closure_mono ?_ h
  rintro _ ⟨v,hv,rfl⟩
  exact ⟨s,v,fun i _ => hv i (mem_univ i),rfl⟩

abbrev Frequency (d : ℕ) := Fin d → ℤ
abbrev RealBlock (d : ℕ) := EuclideanSpace ℝ (Fin d × Fin 2)

/-- One representative for each nonzero pair of modes, independent of Sobolev order. -/
def PositiveModes (d : ℕ) := {k : Frequency d // Encodable.encode k < Encodable.encode (-k)}

/-- Both real and imaginary parts are orthogonal to the same physical wave vector. -/
def transverseBlock {d : ℕ} (k : Frequency d) : Submodule ℝ (RealBlock d) where
  carrier := {v | ∀ b : Fin 2, ∑ i : Fin d, (k i : ℝ) * v (i,b) = 0}
  zero_mem' := by simp
  add_mem' := by
    intro x y hx hy b
    simpa [PiLp.add_apply,mul_add,Finset.sum_add_distrib] using congrArg₂ (·+·) (hx b) (hy b)
  smul_mem' := by
    intro c x hx b
    change ∑ i : Fin d, (k i : ℝ) * (c * x (i,b)) = 0
    simpa [mul_left_comm,Finset.mul_sum] using congrArg (c * ·) (hx b)

/-- Use the homogeneous or inhomogeneous Fourier graph with its own exact data norm. -/
structure SobolevOrder where
  index : ℝ
  homogeneous : Bool

def SobolevOrder.forcingOrder (s : SobolevOrder) : SobolevOrder := ⟨s.index-1,s.homogeneous⟩

/-- The excluded zero mode has coefficient zero in both graphs. -/
def sobolevWeight {d : ℕ} (s : SobolevOrder) (k : Frequency d) : ℝ :=
  (if s.homogeneous && decide (k ≠ 0) then 4 * Real.pi ^ 2 * ∑ i, (k i : ℝ)^2
   else 1 + 4 * Real.pi ^ 2 * ∑ i, (k i : ℝ)^2) ^ (s.index/2)

theorem sobolevWeight_pos {d : ℕ} (s : SobolevOrder) (k : Frequency d) : 0 < sobolevWeight s k := by
  unfold sobolevWeight
  split
  next h =>
    have hk : k ≠ 0 := by simpa using (Bool.and_eq_true_iff.mp h).2
    obtain ⟨i,hi⟩ : ∃ i, k i ≠ 0 := by
      by_contra! h
      exact hk (funext h)
    have hki : (0 : ℝ) < (k i : ℝ)^2 := sq_pos_of_ne_zero (by exact_mod_cast hi)
    have hs := hki.trans_le (Finset.single_le_sum (fun j (_ : j ∈ (Finset.univ : Finset (Fin d))) =>
      sq_nonneg (k j : ℝ)) (Finset.mem_univ i))
    positivity
  next => positivity

theorem sobolevWeight_neg {d : ℕ} (s : SobolevOrder) (k : Frequency d) :
    sobolevWeight s (-k) = sobolevWeight s k := by simp [sobolevWeight]

@[simp] theorem homogeneousWeight_nonzero {d : ℕ} (s : ℝ) (k : Frequency d) (hk : k ≠ 0) :
    sobolevWeight ⟨s,true⟩ k = (4*Real.pi^2 * ∑ i, (k i : ℝ)^2) ^ (s/2) := by
  simp [sobolevWeight,hk]

abbrev FourierData (d : ℕ) := lp (fun k : PositiveModes d => transverseBlock k.val) 2
abbrev FourierForcing (d : ℕ) (T : ℝ) :=
  lp (fun k : PositiveModes d => Lp (transverseBlock k.val) 2 (volume.restrict (Icc 0 T))) 2

/-- Finite symmetric physical modes approximate the full data coordinates. -/
theorem periodicDataDense (d : ℕ) : Dense (finiteCore (fun k : PositiveModes d =>
    (transverseBlock k.val : Type)) (fun _ => univ)) :=
  denseFiniteCore _ _ (fun _ => dense_univ)

/-- Time-smooth, compactly supported coefficients of finitely many paired
spatial modes approximate the entire weighted L² forcing on the slab. -/
theorem periodicForcingDense (d : ℕ) (T : ℝ) :
    let μ := volume.restrict (Icc 0 T)
    Dense (finiteCore (fun k : PositiveModes d => Lp (transverseBlock k.val) 2 μ)
      (fun k => {f | ∃ g : ℝ → transverseBlock k.val,
        f =ᵐ[μ] g ∧ HasCompactSupport g ∧ ContDiff ℝ ∞ g})) := by
  apply denseFiniteCore
  intro k
  exact Lp.dense_hasCompactSupport_contDiff (by norm_num)

private theorem mode_ne_neg {d : ℕ} {k : Frequency d} (hk : k ≠ 0) : k ≠ -k := by
  intro h; apply hk; funext i
  have eq := congrFun h i
  change k i = -k i at eq
  change k i = 0
  omega

def valueAt {d : ℕ} (u : FourierData d) (k : PositiveModes d) : RealBlock d := (u k).val

/-- Synthesize both signs from normalized independent modes. The factor √2
accounts for the two equal contributions to the full-lattice squared norm. -/
noncomputable def coefficient {d : ℕ} (s : SobolevOrder) (u : FourierData d) (k : Frequency d)
    (i : Fin d) (b : Fin 2) : ℝ := by
  classical
  let den := Real.sqrt 2 * sobolevWeight s k
  exact if h : Encodable.encode k < Encodable.encode (-k) then valueAt u ⟨k,h⟩ (i,b) / den
    else if h' : Encodable.encode (-k) < Encodable.encode k then
      (if b = 0 then 1 else -1) * valueAt u ⟨-k,by simpa using h'⟩ (i,b) / den
    else 0

@[simp] theorem coefficient_zero {d : ℕ} (s : SobolevOrder) (u : FourierData d) (i : Fin d) (b : Fin 2) :
    coefficient s u 0 i b = 0 := by simp [coefficient]

theorem coefficient_hermitian {d : ℕ} (s : SobolevOrder) (u : FourierData d) (k : Frequency d)
    (i : Fin d) (b : Fin 2) :
    coefficient s u (-k) i b = (if b = 0 then 1 else -1) * coefficient s u k i b := by
  classical
  by_cases h : Encodable.encode k < Encodable.encode (-k)
  · by_cases hb : b = 0 <;> simp [coefficient,h,h.not_gt,hb,sobolevWeight_neg,neg_div]
  · by_cases h' : Encodable.encode (-k) < Encodable.encode k
    · by_cases hb : b = 0 <;> simp [coefficient,h,h',hb,sobolevWeight_neg,neg_div]
    · simp [coefficient,h,h']

theorem coefficient_transverse {d : ℕ} (s : SobolevOrder) (u : FourierData d) (k : Frequency d) (b : Fin 2) :
    ∑ i : Fin d, (k i : ℝ) * coefficient s u k i b = 0 := by
  classical
  by_cases h : Encodable.encode k < Encodable.encode (-k)
  · simp only [coefficient,dif_pos h,valueAt,← mul_div_assoc,← Finset.sum_div]
    rw [(u ⟨k,h⟩).property b,zero_div]
  · by_cases h' : Encodable.encode (-k) < Encodable.encode k
    · let j : PositiveModes d := ⟨-k,by simpa using h'⟩
      have negSum := (u j).property b
      change ∑ i : Fin d, ((-k) i : ℝ) * _ = 0 at negSum
      simp only [Pi.neg_apply,Int.cast_neg,neg_mul,Finset.sum_neg_distrib,neg_eq_zero] at negSum
      simp only [coefficient,dif_neg h,dif_pos h',valueAt,← mul_div_assoc,← Finset.sum_div]
      calc
        _ = (if b = 0 then 1 else -1) * (∑ i : Fin d, (k i : ℝ) * (u j).val (i,b)) /
            (Real.sqrt 2 * sobolevWeight s k) := by
          congr 1; rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; ring
        _ = 0 := by rw [negSum]; simp
    · simp [coefficient,h,h']

/-- Undoing the normalized weight recovers each independent coefficient in
the original weighted square norm; the negative mode is supplied by reality. -/
theorem weighted_coefficient {d : ℕ} (s : SobolevOrder) (u : FourierData d) (k : PositiveModes d)
    (i : Fin d) (b : Fin 2) :
    (Real.sqrt 2 * sobolevWeight s k.val) * coefficient s u k.val i b = (u k).val (i,b) := by
  have hn : Real.sqrt 2 * sobolevWeight s k.val ≠ 0 :=
    (mul_pos (Real.sqrt_pos.mpr (by norm_num)) (sobolevWeight_pos s k.val)).ne'
  simp only [coefficient,dif_pos k.property]
  rw [mul_comm,div_mul_cancel₀ _ hn]
  rfl

/-- The nonzero lattice is exactly the disjoint set of pairs `k,-k`. -/
noncomputable def signedModes (d : ℕ) :
    PositiveModes d × Bool ≃ {k : Frequency d // k ≠ 0} := by
  classical
  have nz (j : PositiveModes d) : j.val ≠ 0 := by
    intro hz; have h := j.property; simp [hz] at h
  let forward (p : PositiveModes d × Bool) : {k : Frequency d // k ≠ 0} :=
    if p.2 then ⟨p.1.val,nz _⟩ else ⟨-p.1.val,neg_ne_zero.mpr (nz _)⟩
  let back (k : {k : Frequency d // k ≠ 0}) : PositiveModes d × Bool :=
    if h : Encodable.encode k.val < Encodable.encode (-k.val) then (⟨k.val,h⟩,true)
    else (⟨-k.val, by
      rw [neg_neg]
      exact lt_of_le_of_ne (le_of_not_gt h) (fun he =>
        mode_ne_neg k.property (Encodable.encode_injective he.symm))⟩,false)
  refine ⟨forward,back,?_,?_⟩
  · rintro ⟨j,b⟩
    cases b <;> simp [forward,back,j.property,j.property.not_gt] <;> rfl
  · intro j
    dsimp [back]
    split <;> simp [forward]


/-- The weighted physical norm in the nonzero Hermitian coordinates, including
the two signs of every frequency. In the homogeneous critical chart this is
the original Fourier data metric, with no change of radius. -/
theorem sobolev_norm_sq {d : ℕ} (s : SobolevOrder) (u : FourierData d) :
    HasSum (fun k : PositiveModes d => 2 * sobolevWeight s k.val ^ 2 *
      ∑ j : Fin d × Fin 2, coefficient s u k.val j.1 j.2 ^ 2) (‖u‖ ^ 2) := by
  have hn : HasSum (fun k : PositiveModes d => ‖u k‖ ^ 2) (‖u‖ ^ 2) := by
    simpa using (lp.hasSum_norm (p := 2) (by norm_num) u)
  apply hn.congr_fun
  intro k
  symm
  change ‖(u k).val‖ ^ 2 = _
  rw [EuclideanSpace.real_norm_sq_eq, Finset.mul_sum]
  apply Finset.sum_congr rfl
  rintro ⟨i,b⟩ _
  rw [← weighted_coefficient s u k i b]
  have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  ring_nf
  rw [hs]
  ring

end

end AttackOnStokes.Bridges.M4_5T
