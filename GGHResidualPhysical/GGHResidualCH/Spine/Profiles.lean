import GGHResidualCH.Spine.Construction

/-! Specialization to the momentum equation and two profile tests. -/
noncomputable section
namespace GGHResidualCH
open Set RiemannWetzel
set_option autoImplicit false

variable {W Z : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]

def momentumGraph (ν : ℝ) (D A : W →L[ℝ] Z) (B : W →L[ℝ] W →L[ℝ] Z) : Graph W Z :=
  ⟨D, ν • A, B⟩

theorem momentumGraph_apply (ν : ℝ) (D A : W →L[ℝ] Z) (B : W →L[ℝ] W →L[ℝ] Z)
    (u : ℝ → W) (t : ℝ) :
    (momentumGraph ν D A B).momentum u t =
      D (deriv u t) + ν • A (u t) + B (u t) (u t) := rfl

/-- Smoothness is a property of the spatial realization. It only has to be
checked on the tensor product of an entire amplitude with this one field. -/
def SmoothProfile (smooth : (ℝ → W) → Prop) (h : W) : Prop :=
  ∀ c : ℝ, 0 < c → ∀ f : Fn, Seed f → smooth (loop h c f)

theorem Graph.contains (G : Graph W Z) {smooth : (ℝ → W) → Prop}
    {h : W} (hs : SmoothProfile smooth h) :
    ContainsProfile (G.realized smooth) (G.D h) (G.L h) (G.B h h) :=
  fun c hc f hf => graph_realized G smooth h c hf (hs c hc f hf)

theorem bx10_nonlinear {q : Z} (hq : q ≠ 0) {c : ℝ} (hc : 0 < c)
    {f : Fn} (hf : Seed f) :
    ∃ t ∈ unitTimes, (amp c f t)^2 • q ≠ 0 := by
  by_contra! hz
  have ha : EqOn (amp c f) (0 : ℝ → ℝ) unitTimes := by
    intro x hx
    have h := (smul_eq_zero.mp (hz x hx)).resolve_right hq
    exact (sq_eq_zero_iff.mp h)
  have he := eq_of_real_interval (amp_analytic c hf) (s := (0 : ℝ → ℝ))
    (fun _ _ => analyticAt_const) ha
  apply hf.nonzero
  apply amp_ext (g := 0) hc hf.entire (differentiable_const (0 : ℂ)) (real_value hf)
  · intro t
    simp
  · intro t
    rw [he]
    simp [amp]

/-- Components of convection for (sin(2y), sin x). -/
def advX (x y : ℝ) := 2 * Real.sin x * Real.cos (2*y)
def advY (x y : ℝ) := Real.sin (2*y) * Real.cos x

theorem bx10_curl (x y : ℝ) :
    deriv (fun s => advY s y) x - deriv (advX x) y =
      3 * Real.sin x * Real.sin (2*y) := by
  have hx := (Real.hasDerivAt_cos x).const_mul (Real.sin (2*y))
  have hy := (((hasDerivAt_id' y).const_mul (2:ℝ)).cos).const_mul (2 * Real.sin x)
  unfold advX advY
  rw [hx.deriv, hy.deriv]
  ring

theorem bx10_curl_nonzero :
    ∃ x y : ℝ, deriv (fun s => advY s y) x - deriv (advX x) y ≠ 0 := by
  refine ⟨Real.pi / 2, Real.pi / 4, ?_⟩
  rw [bx10_curl, show 2 * (Real.pi / 4) = Real.pi / 2 by ring, Real.sin_pi_div_two]
  norm_num

/-- The normalized one-dimensional shear coefficient satisfies a' + νa. -/
def shearGraph (ν : ℝ) : Graph ℝ ℝ :=
  momentumGraph ν (ContinuousLinearMap.id ℝ ℝ) (ContinuousLinearMap.id ℝ ℝ) 0

theorem shear_equation (ν : ℝ) (u : ℝ → ℝ) (t : ℝ) :
    (shearGraph ν).momentum u t = deriv u t + ν * u t := by
  simp [shearGraph, momentumGraph_apply, smul_eq_mul]

def timeAnalytic (u : ℝ → ℝ) : Prop := AnalyticOnNhd ℝ u unitTimes

theorem shear_smooth : SmoothProfile timeAnalytic (1:ℝ) := by
  intro c _ f hf t _
  exact (amp_analytic c hf t (mem_univ t)).smul (analyticAt_const (v := (1:ℝ)))

theorem bx10_shear (ν : ℝ) :
    CH ↔ GGH_RESIDUAL_WETZEL (shearGraph ν) timeAnalytic :=
  bx08 (show (shearGraph ν).D 1 ≠ 0 from one_ne_zero) ((shearGraph ν).contains shear_smooth)

end GGHResidualCH
end
