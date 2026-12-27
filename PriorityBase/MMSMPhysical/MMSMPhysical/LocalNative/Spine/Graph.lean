import MMSMPhysical.CXCore.main
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSpace.Complete

/-!
LA-BX04 and LA-BX07. The forcing component of a graph vector is divided
by √ν. Its representative can be read only almost everywhere. The lower
trace is a common function of the initial datum and the force.
-/

noncomputable section
open BTierLeanTreeMirror MMSMQuantumExclusion MeasureTheory Set Filter
open scoped ENNReal InnerProductSpace
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 80000
set_option maxHeartbeats 800000

namespace MMSMPhysical.LocalNative

def slabLength (h : ℝ) : ℝ := if 0 < h then h else 1

theorem length_pos (h : ℝ) : 0 < slabLength h := by
  unfold slabLength
  split
  · assumption
  · exact zero_lt_one

theorem length_eq {h : ℝ} (hh : 0 < h) : slabLength h = h := if_pos hh

abbrev slabMeasure (h : ℝ) := volume.restrict (Icc (0 : ℝ) (slabLength h))

abbrev Forcing (V : Type) [NormedAddCommGroup V] (h : ℝ) := Lp V 2 (slabMeasure h)
abbrev GraphState (V : Type) [NormedAddCommGroup V] (h : ℝ) :=
  WithLp 2 (V × Forcing V h)

section Restrict

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
variable {h r : ℝ}

theorem measure_le (hr : 0 < r) (le : r ≤ h) : slabMeasure r ≤ slabMeasure h := by
  have hl : slabLength r ≤ slabLength h := by
    rw [length_eq hr, length_eq (hr.trans_le le)]
    exact le
  exact Measure.restrict_mono (Icc_subset_Icc_right hl) le_rfl

def restrictForce (hr : 0 < r) (le : r ≤ h) (v : Forcing V h) : Forcing V r :=
  ((Lp.memLp v).mono_measure (measure_le hr le)).toLp v

omit [NormedSpace ℝ V] in
theorem restrictForce_ae (hr : 0 < r) (le : r ≤ h) (v : Forcing V h) :
    (restrictForce hr le v : ℝ → V) =ᵐ[slabMeasure r] v :=
  ((Lp.memLp v).mono_measure (measure_le hr le)).coeFn_toLp

def restrictForceL (hr : 0 < r) (le : r ≤ h) : Forcing V h →ₗ[ℝ] Forcing V r where
  toFun := restrictForce hr le
  map_add' x y := by
    apply Lp.ext
    have H := ae_mono (measure_le hr le) (Lp.coeFn_add x y)
    filter_upwards [restrictForce_ae hr le (x+y), H, restrictForce_ae hr le x,
      restrictForce_ae hr le y, Lp.coeFn_add (restrictForce hr le x) (restrictForce hr le y)]
      with t ha hb hc hd he
    exact ha.trans (hb.trans ((congrArg₂ (· + ·) hc.symm hd.symm).trans he.symm))
  map_smul' c x := by
    apply Lp.ext
    have H := ae_mono (measure_le hr le) (Lp.coeFn_smul c x)
    filter_upwards [restrictForce_ae hr le (c • x), H, restrictForce_ae hr le x,
      Lp.coeFn_smul c (restrictForce hr le x)] with t ha hb hc hd
    exact ha.trans (hb.trans ((congrArg (fun z : V => c • z) hc.symm).trans hd.symm))

/-- Map just the forcing coordinate. Compose existing linear maps before
specializing the two factors to different restricted L² spaces. -/
private def mapForce (E : Type) [AddCommGroup E] [Module ℝ E]
    {F G : Type} [AddCommGroup F] [Module ℝ F]
    [AddCommGroup G] [Module ℝ G] (L : F →ₗ[ℝ] G) :
    WithLp 2 (E × F) →ₗ[ℝ] WithLp 2 (E × G) :=
  LinearMap.withLpMap 2 ((LinearMap.fst ℝ E F).prod (L.comp (LinearMap.snd ℝ E F)))

def restrictState (hr : 0 < r) (le : r ≤ h) : GraphState V h →ₗ[ℝ] GraphState V r :=
  mapForce V (restrictForceL (V := V) hr le)

end Restrict

namespace GraphState

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
variable {h : ℝ} {ν : MMSM.RealViscosity}

abbrev space (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    (h : ℝ) : WindowSpace where
  X := GraphState V h

def raw (ν : MMSM.RealViscosity) (x : GraphState V h) (t : ℝ) :=
  Real.sqrt ν.val • x.snd t

omit [CompleteSpace V] in
theorem raw_sq (ν : MMSM.RealViscosity) (x : GraphState V h) (t : ℝ) :
    ‖raw ν x t‖ ^ 2 / ν.val = ‖x.snd t‖ ^ 2 := by
  rw [raw, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow,
    Real.sq_sqrt ν.property.le]
  field_simp [ν.property.ne']

theorem raw_integrable (ν : MMSM.RealViscosity) (x : GraphState V h) :
    IntervalIntegrable (fun t => ‖raw ν x t‖ ^ 2 / ν.val) volume 0 (slabLength h) := by
  simp_rw [raw_sq]
  exact (intervalIntegrable_iff_integrableOn_Icc_of_le (length_pos h).le).mpr
    ((Lp.memLp x.snd).integrable_norm_pow (p := 2) (by decide))

theorem state_norm (ν : MMSM.RealViscosity) (x : GraphState V h) :
    ‖x‖ ^ 2 = ‖x.fst‖ ^ 2 + ∫ t in (0 : ℝ)..slabLength h, ‖raw ν x t‖ ^ 2 / ν.val := by
  simp_rw [raw_sq]
  rw [WithLp.prod_norm_sq_eq_of_L2, intervalIntegral.integral_of_le (length_pos h).le,
    setIntegral_congr_set (μ := volume) Ioc_ae_eq_Icc]
  congr 1
  rw [← real_inner_self_eq_norm_sq x.snd, L2.inner_def]
  exact integral_congr_ae (.of_forall fun _ => real_inner_self_eq_norm_sq _)

end GraphState

/-- Symmetric projected convection in the stored forcing coordinate.
The two inputs have order s+1/2 and the output has order s−1. -/
def signedFlux {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (ν : MMSM.RealViscosity) (B : V →L[ℝ] V →L[ℝ] V) :=
  (-(Real.sqrt ν.val)⁻¹ / 2 : ℝ) • (B + B.flip)

theorem signed_diag {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (ν : MMSM.RealViscosity) (B : V →L[ℝ] V →L[ℝ] V) (x : V) :
    Real.sqrt ν.val • signedFlux ν B x x = -(B x x) := by
  change Real.sqrt ν.val • ((-(Real.sqrt ν.val)⁻¹ / 2 : ℝ) • (B x x + B x x)) = _
  rw [← two_smul ℝ (B x x), smul_smul (-(Real.sqrt ν.val)⁻¹ / 2 : ℝ) (2 : ℝ), smul_smul]
  have h : Real.sqrt ν.val * (-(Real.sqrt ν.val)⁻¹ / 2 * 2) = -1 := by
    field_simp [(Real.sqrt_pos.mpr ν.property).ne']
  rw [h, neg_one_smul]

theorem signed_pair {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (ν : MMSM.RealViscosity) (B : V →L[ℝ] V →L[ℝ] V) (x y : V) :
    Real.sqrt ν.val • (signedFlux ν B x y + signedFlux ν B y x) =
      -(B x y + B y x) := by
  let c : ℝ := -(Real.sqrt ν.val)⁻¹ / 2
  change Real.sqrt ν.val • (c • (B x y + B y x) + c • (B y x + B x y)) = _
  rw [add_comm (B y x) (B x y), ← add_smul, smul_smul]
  have H : Real.sqrt ν.val * (c+c) = -1 := by
    dsimp [c]
    field_simp [(Real.sqrt_pos.mpr ν.property).ne']
    ring
  rw [H, neg_one_smul]

theorem pair_bound {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (B : V →L[ℝ] V →L[ℝ] V) (x y : V) :
    ‖-(B x y + B y x)‖ ^ 2 ≤ 4 * (‖B‖ + 1) ^ 2 * ‖x‖ ^ 2 * ‖y‖ ^ 2 := by
  rw [norm_neg]
  have h : ‖B x y + B y x‖ ≤ 2 * (‖B‖ + 1) * ‖x‖ * ‖y‖ := by
    apply (norm_add_le _ _).trans
    apply (add_le_add (B.le_opNorm₂ x y) (B.le_opNorm₂ y x)).trans
    nlinarith only [mul_nonneg (norm_nonneg x) (norm_nonneg y)]
  exact (pow_le_pow_left₀ (norm_nonneg _) h 2).trans_eq (by ring)

/-- Young's inequality applied to the unshifted trace balance. -/
theorem trace_bound {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (ν : MMSM.RealViscosity) (u f : V) (y d : ℝ)
    (bal : d + 2 * ν.val * (‖u‖ ^ 2 - y) = 2 * ⟪u,f⟫_ℝ) :
    d + ν.val * ‖u‖ ^ 2 ≤ 2 * ν.val * y + ‖f‖ ^ 2 / ν.val := by
  have H : 2 * ‖u‖ * ‖f‖ ≤ ν.val * ‖u‖ ^ 2 + ‖f‖ ^ 2 / ν.val := by
    rw [← sub_le_iff_le_add', le_div_iff₀ ν.property]
    nlinarith only [sq_nonneg (ν.val * ‖u‖ - ‖f‖)]
  linarith only [bal, real_inner_le_norm u f, H]

end MMSMPhysical.LocalNative
end
