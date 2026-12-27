import MMSMPhysical.LocalNative.Spine.Readout
import MMSMPhysical.LocalNative.Spine.Work

/-!
The graph uses the same real Fourier carrier as the launch, but
different weights. No bounded inverse of the homogeneous lift at
zero frequency is postulated.
-/

noncomputable section
open BTierLeanTreeMirror MeasureTheory Set
open scoped ENNReal Interval InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false

namespace MMSMPhysical.LocalNative

variable {d : ℕ} {Ω : Type} [MeasurableSpace Ω] [AddCommGroup Ω]

namespace Chart
variable (M : Chart d Ω)

def bessel (z : Ω) : ℝ := Real.sqrt (1 + M.ρ z ^ 2)

theorem one_le_bessel (z : Ω) : 1 ≤ M.bessel z := by
  have h := Real.sqrt_le_sqrt (show (1 : ℝ) ≤ 1 + M.ρ z ^ 2 from
    le_add_of_nonneg_right (sq_nonneg _))
  simpa only [Real.sqrt_one, bessel] using h

theorem bessel_pos (z : Ω) : 0 < M.bessel z := zero_lt_one.trans_le (M.one_le_bessel z)

def halfSym : M.Symbol where
  g z := Real.sqrt ((M.bessel z)⁻¹)
  mem := by
    have hm := M.meas
    have he : Measurable (fun z => Real.sqrt ((M.bessel z)⁻¹)) := by
      unfold bessel
      fun_prop
    apply memLp_top_of_bound he.aestronglyMeasurable 1
    exact .of_forall fun z => by
      have h : (M.bessel z)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (M.one_le_bessel z)
      rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      exact (Real.sqrt_le_sqrt h).trans_eq Real.sqrt_one
  even z := by simp only [bessel, M.even]

def half : M.X →L[ℝ] M.X := M.act M.halfSym
def lower : M.X →L[ℝ] M.X := M.half.comp M.half

theorem half_ae (x : M.X) : ∀ᵐ z ∂M.μ,
    (M.half x).val z = Real.sqrt ((M.bessel z)⁻¹) • x.val z :=
  M.act_ae M.halfSym x

theorem lower_ae (x : M.X) : ∀ᵐ z ∂M.μ,
    (M.lower x).val z = (M.bessel z)⁻¹ • x.val z := by
  filter_upwards [M.half_ae (M.half x), M.half_ae x] with z h h'
  change (M.half (M.half x)).val z = _
  rw [h, h', smul_smul, ← pow_two, Real.sq_sqrt (inv_nonneg.mpr (M.bessel_pos z).le)]

theorem lower_inj : Function.Injective M.lower := by
  intro x y he
  apply Subtype.ext
  apply Lp.ext
  filter_upwards [M.lower_ae x, M.lower_ae y] with z hx hy
  rw [he,hy] at hx
  have h := congrArg (fun a : Fiber d => M.bessel z • a) hx
  simpa only [smul_smul, mul_inv_cancel₀ (M.bessel_pos z).ne', one_smul] using h.symm

theorem pairing (x : M.X) : ‖M.half x‖ ^ 2 = ⟪M.lower x,x⟫_ℝ := by
  change ‖(M.half x).val‖ ^ 2 = ⟪(M.lower x).val,x.val⟫_ℝ
  rw [M.norm_sq, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [M.half_ae x, M.lower_ae x] with z hm hl
  change ‖(M.half x).val z‖ ^ 2 = ⟪(M.lower x).val z,x.val z⟫_ℝ
  rw [hm,hl,real_inner_smul_left, real_inner_self_eq_norm_sq, norm_smul,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow,
    Real.sq_sqrt (inv_nonneg.mpr (M.bessel_pos z).le)]

/-- The order s+1=d/2 is built from the unweighted coefficients. -/
def raiseRaw (x : M.X) (z : Ω) : Fiber d :=
  Real.sqrt (M.bessel z ^ d) • unpack M x z

def raise (x : M.X) := M.encode (M.raiseRaw x)

def canRaise (x : M.X) : Prop := ∃ y : M.X, y.val =ᵐ[M.μ] M.raiseRaw x

theorem raise_ae (x : M.X) (hx : M.canRaise x) :
    (M.raise x).val =ᵐ[M.μ] M.raiseRaw x := by
  obtain ⟨y,hy⟩ := hx
  rw [raise,M.encode_eq _ y hy]
  exact hy

def higherRaw (m : ℕ) (x : M.X) (z : Ω) : Fiber d := (M.bessel z ^ m) • x.val z
def higher (m : ℕ) (x : M.X) := M.encode (M.higherRaw m x)
def smoothCore : Set M.X := {x | ∀ m : ℕ, ∃ y : M.X, y.val =ᵐ[M.μ] M.higherRaw m x}

theorem higher_zero (x : M.X) : M.higher 0 x = x := by
  refine M.encode_eq (M.higherRaw 0 x) x ?_
  filter_upwards with z
  simp [higherRaw]

/-- Integrate the evolution one order below the continuous trace, where
the unscaled forcing already takes values. -/
def primitive (ν : MMSM.RealViscosity) (a : M.X) (f : ℝ → M.X) (t : ℝ) : M.X :=
  M.S ν t (M.lower a) + ∫ r in (0 : ℝ)..t, M.S ν (t-r) (f r)

def solve (ν : MMSM.RealViscosity) (a : M.X) (f : ℝ → M.X) (t : ℝ) : M.X :=
  Function.invFun M.lower (M.primitive ν a f t)

theorem solve_of_eq (ν : MMSM.RealViscosity) {a b : M.X} {f : ℝ → M.X} {t : ℝ}
    (h : M.primitive ν a f t = M.lower b) : M.solve ν a f t = b := by
  unfold solve
  rw [h]
  exact Function.leftInverse_invFun M.lower_inj b

theorem solve_initial (ν : MMSM.RealViscosity) (a : M.X) (f : ℝ → M.X) :
    M.solve ν a f 0 = a := by
  apply M.solve_of_eq
  simp [primitive, M.S_zero]

theorem solve_local (ν : MMSM.RealViscosity) (a : M.X) (f g : ℝ → M.X)
    (t : ℝ) (ht : 0 ≤ t) (h : f =ᵐ[volume.restrict (Icc 0 t)] g) :
    M.solve ν a f t = M.solve ν a g t := by
  have he : f =ᵐ[volume.restrict (Ioc 0 t)] g :=
    ae_mono (Measure.restrict_mono Ioc_subset_Icc_self le_rfl) h
  unfold solve primitive
  rw [intervalIntegral.integral_of_le ht, intervalIntegral.integral_of_le ht]
  apply congrArg (Function.invFun M.lower)
  apply congrArg (M.S ν t (M.lower a) + ·)
  apply integral_congr_ae
  filter_upwards [he] with r hr
  rw [hr]

end Chart

/-- Linear estimates to specialize from the forced heat mode budget.
The displayed primitive is fixed, including the initial endpoint. The
range condition excludes use of an arbitrary inverse off its range. -/
structure LinearEstimates (M : Chart d Ω) (ν : MMSM.RealViscosity) where
  upper : ∀ h, GraphState M.X h →L[ℝ] Forcing M.X h
  range : ∀ h (x : GraphState M.X h), ∀ t ∈ Icc (0 : ℝ) (slabLength h),
    M.primitive ν x.fst (GraphState.raw ν x) t ∈ Set.range M.lower
  modes : ∀ h (x : GraphState M.X h), ∀ᵐ t ∂slabMeasure h,
    M.primitive ν x.fst (GraphState.raw ν x) t = M.lower (M.lower (upper h x t))
  energy : ∀ h (x : GraphState M.X h), ∀ t ∈ Icc (0 : ℝ) (slabLength h),
    ‖M.solve ν x.fst (GraphState.raw ν x) t‖ ^ 2 =
      ‖x.fst‖ ^ 2 + ∫ r in (0 : ℝ)..t, work ν M.lower (upper h x) (GraphState.raw ν x) r

variable {M : Chart d Ω} {ν : MMSM.RealViscosity}

theorem LinearEstimates.trace (L : LinearEstimates M ν) {h : ℝ}
    (x : GraphState M.X h) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) (slabLength h)) :
    M.lower (M.solve ν x.fst (GraphState.raw ν x) t) =
      M.primitive ν x.fst (GraphState.raw ν x) t := by
  obtain ⟨b,hb⟩ := L.range h x t ht
  rw [M.solve_of_eq ν hb.symm]
  exact hb

def LinearEstimates.linear (L : LinearEstimates M ν) : LinearEvolution ν M.X where
  J := M.lower
  J_inj := M.lower_inj
  M := M.half
  pairing := M.pairing
  evolve := M.solve ν
  origin := M.solve_initial ν
  local_eq := M.solve_local ν
  upper := L.upper
  lower_eq h x := (L.modes h x).mono fun _ e => M.solve_of_eq ν e
  ac h x := (work_calculus (h := h)
    (e := fun t => ‖M.solve ν x.fst (GraphState.raw ν x) t‖ ^ 2) (‖x.fst‖ ^ 2)
    (work_integrable ν M.lower (L.upper h x) x) (L.energy h x)).1
  balance := by
    intro h x
    have B := (work_calculus (h := h)
      (e := fun t => ‖M.solve ν x.fst (GraphState.raw ν x) t‖ ^ 2) (‖x.fst‖ ^ 2)
      (work_integrable ν M.lower (L.upper h x) x) (L.energy h x)).2
    filter_upwards [B, L.modes h x] with t hb hm
    rw [M.solve_of_eq ν hm, hb, work, sub_add_cancel]

/-- All indices share the same upper state z. Its lower data and
the homogeneous lift use different weights, even at initial time. -/
structure SpatialEstimates (i : MMSM.Case) (ν : MMSM.RealViscosity)
    (M : Chart d Ω) (lift : SpaceField i → M.X) where
  datum : Data i →L[ℝ] M.X
  flux : M.X →L[ℝ] M.X →L[ℝ] M.X
  decode : M.X → SpaceField i × ScalarField i
  datum_eq : ∀ a, datum a = M.lower (M.raise (lift (initial i a)))
  datum_read : ∀ a, (decode (datum a)).1 = initial i a
  charge : ∀ z, MMSMPhysical.charge i (decode (M.lower z)).1 ≤ ENNReal.ofReal (‖M.half z‖ ^ 2)
  regular : ∀ a u p H, Solves i ν a u p H → ∀ h, 0 < h → h < H →
    MemLp (fun t => M.half (M.raise (lift (u t)))) 4 (slabMeasure h)
  projected : ∀ a u p H, Solves i ν a u p H → ∀ t ∈ Ico (0 : ℝ) H,
    let mid := fun s => M.half (M.raise (lift (u s)))
    M.primitive ν (datum a) (fun s => -(flux (mid s) (mid s))) t =
      M.lower (M.lower (M.raise (lift (u t))))
  reconstruction : ∀ a u p H, Solves i ν a u p H → CXCore.Gauge i p H →
    ∀ t ∈ Ico (0 : ℝ) H, decode (M.lower (M.raise (lift (u t)))) = (u t,p t)

variable {i : MMSM.Case} {lift : SpaceField i → M.X}

def SpatialEstimates.graph (D : SpatialEstimates i ν M lift) (L : LinearEstimates M ν) :
    GraphInputs i ν where
  V := M.X
  physical := {
    toLinearEvolution := L.linear
    datum := D.datum
    flux := D.flux
    decode := D.decode
    charge_le := D.charge
    smooth := fun v => M.raise (lift v)
    regular := D.regular
    projected := fun a u p H sol t ht => M.solve_of_eq ν (D.projected a u p H sol t ht)
    reconstruction := D.reconstruction }

def SpatialEstimates.order (D : SpatialEstimates i ν M lift) (L : LinearEstimates M ν)
    (N : Tensor M) (h : ∀ u, ENNReal.ofReal (‖lift u‖ ^ 2) ≤ MMSMPhysical.charge i u) :
    ChangeOfOrder (N.realize ν i lift h) (D.graph L) where
  high := M.raise
  domain := {y | M.canRaise y ∧ M.raise y ∈ M.smoothCore}
  core := M.smoothCore
  orders := M.higher
  datum a := by
    change (D.decode (M.lower (M.raise (lift (initial i a))))).1 = _
    rw [← D.datum_eq]
    exact D.datum_read a
  competitor _ _ _ _ _ _ _ := rfl

end MMSMPhysical.LocalNative
end
