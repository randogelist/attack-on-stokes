import MMSMPhysical.LocalNative.Deterministic.Spine.Volterra
import MMSMPhysical.LocalNative.Deterministic.Spine.Transfer
import MMSMPhysical.LocalNative.Deterministic.Spine.Moving

/-! Solve the mixed linear equation on the full unit interval.
Identify the given path by uniqueness in the homogeneous variables. -/
noncomputable section
open BTierLeanTreeMirror ModifiedNSE MeasureTheory Filter Set FourierTransform
open scoped ENNReal Interval ContDiff Topology FourierTransform
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option maxRecDepth 3500

namespace MMSMPhysical.LocalNative.Deterministic
open CXCore CXCore.HeatKernel
variable {d : ℕ} {Ω : Type} [MeasurableSpace Ω] [AddCommGroup Ω]
variable {i : MMSM.Case} {ν : MMSM.RealViscosity} {M : Chart d Ω}

abbrev Paths (M : Chart d Ω) := C(UnitTime,M.X)
abbrev Response (M : Chart d Ω) := Paths M →L[ℝ] Paths M →L[ℝ] Paths M

def heatPath (M : Chart d Ω) (ν : MMSM.RealViscosity) (δ : ℝ) (b : M.X) : Paths M where
  toFun t := M.S ν (δ*t.val) b
  continuous_toFun := (M.S_strong ν b).comp (by fun_prop : Continuous (fun t : UnitTime => δ*t.val))

theorem theta_le (M : Chart d Ω) (x : M.X) : ‖theta M x‖ ≤ ‖x‖ := by
  rw [← one_mul ‖x‖]
  apply M.scale_bound _ _ zero_le_one
  filter_upwards [theta_ae M x] with z h
  rw [h,norm_smul]
  exact mul_le_mul_of_nonneg_right (theta_bound M z) (norm_nonneg _)

def thetaPath (M : Chart d Ω) : Paths M →L[ℝ] Paths M :=
  LinearMap.mkContinuous
    ({ toFun := fun x => ⟨fun t => theta M (x t),(theta M).continuous.comp x.continuous⟩
       map_add' := fun x y => ContinuousMap.ext fun t => map_add (theta M) (x t) (y t)
       map_smul' := fun r x => ContinuousMap.ext fun t => map_smul (theta M) r (x t) }
      : Paths M →ₗ[ℝ] Paths M) 1 (by
        intro x
        rw [one_mul]
        apply (ContinuousMap.norm_le _ (norm_nonneg x)).mpr
        intro t
        exact (theta_le M _).trans (x.norm_coe_le_norm t))

variable {δ : ℝ}
def mixedQ (P : ProductFacts M) (ν : MMSM.RealViscosity) (δ : ℝ) : Response M :=
  (mixedKernel P ν δ).Q δ

def nativeQ (N : Tensor M) (ν : MMSM.RealViscosity) (δ : ℝ) : Response M :=
  (N.kernel ν).Q δ

def graphQ (P : ProductFacts M) (ν : MMSM.RealViscosity) (δ : ℝ) : Response M :=
  (mixedQ P ν δ).comp (thetaPath M)

theorem intertwine (hd : 2 ≤ d) (P : ProductFacts M) (N : Tensor M)
    (ν : MMSM.RealViscosity) (hδ : 0 < δ) (x y : Paths M) :
    thetaPath M (mixedQ P ν δ x y) = nativeQ N ν δ x (thetaPath M y) := by
  let H := mixedKernel P ν δ
  apply ContinuousMap.ext
  intro t
  change theta M ((show H.Path from H.Q δ x y) t) =
    (show (N.kernel ν).Path from (N.kernel ν).Q δ x (thetaPath M y)) t
  rw [H.Q_apply hδ, (N.kernel ν).Q_apply hδ,← (theta M).intervalIntegral_comp_comm
    (H.integrable hδ x y t)]
  apply intervalIntegral.integral_congr
  intro q hq
  rw [uIcc_of_le zero_le_one] at hq
  have ht := t.property.1
  have h₀ : 0 ≤ δ*t.val*q^4 := by positivity
  have h₁ : δ*t.val*q^4 ≤ δ :=
    (mul_le_of_le_one_right (mul_nonneg hδ.le ht) (pow_le_one₀ hq.1 hq.2)).trans
      (mul_le_of_le_one_right hδ.le t.property.2)
  let r := earlier t q
  change theta M ((4 / q : ℝ) • (mixedKernel P ν δ).P (δ*t.val*q^4) (x r) (y r)) =
    (4 / q : ℝ) • N.P ν (δ*t.val*q^4) (x r) (theta M (y r))
  rw [map_smul,mixed_transfer P N ν hd δ _ h₀ h₁]

theorem lift_path (hd : 2 ≤ d) (P : ProductFacts M) (N : Tensor M)
    (ν : MMSM.RealViscosity) (hδ : 0 < δ) (b : M.X) (x : Paths M)
    (hx : x = heatPath M ν δ (bridge M b) + nativeQ N ν δ x x) :
    ∃ y : Paths M, thetaPath M y = x ∧
      y = heatPath M ν δ (M.half b) + graphQ P ν δ y y := by
  have hc : Volterra.CausalBound (mixedQ P ν δ x) :=
    Volterra.left (mixedKernel P ν δ) hδ x
  obtain ⟨y,hy,_⟩ := Volterra.solve hc (heatPath M ν δ (M.half b))
  have hi : thetaPath M (heatPath M ν δ (M.half b)) = heatPath M ν δ (bridge M b) := by
    apply ContinuousMap.ext
    intro t
    change theta M (M.S ν (δ*t.val) (M.half b)) = _
    rw [theta_heat,theta_half M (by omega)] <;> rfl
  have he := congrArg (thetaPath M) hy
  rw [map_add,hi,intertwine hd P N ν hδ] at he
  have hn : Volterra.CausalBound (nativeQ N ν δ x) := Volterra.left (N.kernel ν) hδ x
  have h := (Volterra.solve hn (heatPath M ν δ (bridge M b))).unique he hx
  refine ⟨y,h,?_⟩
  change y = _ + mixedQ P ν δ (thetaPath M y) y
  rwa [h]

theorem graph_inverse (P : ProductFacts M) (ν : MMSM.RealViscosity)
    (hδ : 0 < δ) (x : Paths M) : ∃ e : Paths M ≃L[ℝ] Paths M,
      ∀ u, e u = u - (graphQ P ν δ x u + graphQ P ν δ u x) := by
  let H := mixedKernel P ν δ
  have hl : Volterra.CausalBound (graphQ P ν δ x) := Volterra.left H hδ (thetaPath M x)
  have hr : Volterra.CausalBound ((graphQ P ν δ).flip x) := by
    obtain ⟨C,hC,h⟩ := Volterra.right H hδ x
    refine ⟨C,hC,?_⟩
    intro a ha ha' u D hD hu r
    exact h a ha ha' (thetaPath M u) D hD (fun t => (theta_le M _).trans (hu t)) r
  exact Volterra.inverse (hl.add hr)

/-- Actual Fourier translations. No scalar even-symbol hypothesis for phases. -/
def phase (M : Chart d Ω) (a : Fin d → ℝ) (x : M.X) : M.X :=
  M.encode fun k => Complex.exp (Complex.I * ((∑ j, M.k k j * a j : ℝ) : ℂ)) • x.val k

theorem phase_zero (x : M.X) : phase M 0 x = x := by
  apply M.encode_eq
  filter_upwards with k
  simp

/-- All three tests are on arbitrary paths or individual spatial vectors. -/
structure PhaseFacts (P : ProductFacts M) (ν : MMSM.RealViscosity) (δ : ℝ) where
  translate : (Fin d → ℝ) → Paths M →L[ℝ] Paths M
  at_time : ∀ a y t, translate a y t = phase M a (y t)
  ae : ∀ a y t, ∀ᵐ k ∂M.μ, (translate a y t).val k =
    Complex.exp (Complex.I * ((∑ j, M.k k j * a j : ℝ) : ℂ)) • (y t).val k
  cont : ∀ y, Continuous (fun a => translate a y)
  heat : ∀ b ∈ M.smoothCore, ContDiff ℝ ∞
    (fun a => translate a (heatPath M ν δ (M.half b)))
  product : ∀ a u v, translate a (graphQ P ν δ u v) =
    graphQ P ν δ (translate a u) (translate a v)

theorem orbit_smooth {P : ProductFacts M} (hδ : 0 < δ) (p : PhaseFacts P ν δ)
    {b : M.X} (hb : b ∈ M.smoothCore) {y : Paths M}
    (hy : y = heatPath M ν δ (M.half b) + graphQ P ν δ y y) :
    ContDiff ℝ ∞ (fun a => p.translate a y) := by
  have htranslated (a : Fin d → ℝ) :
      p.translate a y = p.translate a (heatPath M ν δ (M.half b)) +
        graphQ P ν δ (p.translate a y) (p.translate a y) := by
    have e := congrArg (p.translate a) hy
    rw [map_add, p.product] at e
    exact e
  exact smooth_moving (d := d) (Y := Paths M) (graphQ (M := M) P ν δ)
    (fun a => p.translate a y)
    (fun a => p.translate a (heatPath M ν δ (M.half b)))
    (p.cont y) (p.heat b hb) htranslated
    (fun a => graph_inverse (M := M) P ν hδ (p.translate a y))

end MMSMPhysical.LocalNative.Deterministic
end
