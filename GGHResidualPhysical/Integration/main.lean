import Integration.Endpoints

/-!
# GGH_RESIDUAL_PHYSICAL, native torus root

The parameters below are the remaining analytic constructions. They
are not supplied by an earlier work pass. The conclusion constructs the
r4 records and identifies the strict cut and exceptional set in one model.
-/
noncomputable section
namespace GGHResidualPhysical.Native
open BTierLeanTreeMirror MMSMPhysical Set Filter
open GGHResidualCH GGHResidualCH.Window
open scoped ENNReal Topology
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
set_option maxRecDepth 4000

variable {H W Z ι : Type} [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [CompleteSpace Z] [Countable ι]
  {D : {m : ℕ // 2 ≤ m}} {m : ℕ} {ν : MMSM.RealViscosity}
  {X : Scale (Data (D, .torus)) H W Z} {P : X.Spatial D.val m}

structure PeriodicInputs (P : X.Spatial D.val m) (ν : MMSM.RealViscosity) (ι : Type) where
  order : D.val + 2 < 2 * m
  axes : Scale.Coordinates P ι
  B : H →L[ℝ] H →L[ℝ] Z
  agree : ∀ u p, X.D u = X.incl p → X.B u u = B p p
  linear : ∀ s t : ℝ, 0 ≤ s → s < t → Nonempty (X.TailSolver s t)
  stripData : CompactFourier P ν

namespace PeriodicInputs
variable (I : PeriodicInputs P ν ι)

def theory : X.LinearTheory := Scale.linearTheory_of_tail I.axes.forms I.B I.agree I.linear

def model : Window.Model (Data (D, .torus)) (ℝ → Z) budget :=
  Scale.model I.axes.forms I.theory

theorem physical_matches :
    Matches I.model X.chart (momentumGraph ν.val X.D X.A X.B) ν.val := by
  have Hm := I.stripData.p00 I.axes.forms I.theory
  have he : momentumGraph ν.val X.D X.A X.B = X.graph := by
    unfold Scale.graph
    rw [I.stripData.viscosity]
  rw [he]
  exact Hm

/-- The exact argument formerly called attach in the project adapter. -/
theorem attachment (a : Data (D, .torus)) (n : ℕ) :
    Survives I.model a n ↔ ((n+1 : ℕ) : ℝ≥0∞) < CXCore.duration (D, .torus) ν a :=
  I.stripData.p01 I.axes.forms I.theory a n

theorem exceptional {Γ : Set (ℝ → Z)} (hc : ∀ r ∈ Γ, ContinuousOn r unitTimes)
    (ha : Accum budget Γ) :
    X.chart.exceptional X.graph ν.val Γ = Res I.model Γ ∧
    Res I.model Γ = ⋃ n : ℕ, {a | CXCore.duration (D, .torus) ν a ≤ ((n+1 : ℕ) : ℝ≥0∞)} ∧
    (Res I.model Γ)ᶜ = MMSMPhysical.Regular (D, .torus) ν ∧
    (Res I.model Γ)ᶜ = (LocalNative.Deterministic.PW.analysis.selected (D, .torus) ν).admitted :=
  I.stripData.p02 I.axes.forms I.theory hc ha

include I in
theorem regularity_domain {Γ : Set (ℝ → Z)} (hc : ∀ r ∈ Γ, ContinuousOn r unitTimes)
    (ha : Accum budget Γ) :
    (X.chart.exceptional X.graph ν.val Γ)ᶜ = MMSMPhysical.Regular (D, .torus) ν :=
  chart_eq (I.stripData.p00 I.axes.forms I.theory) I.stripData.restriction hc ha

theorem fixed_tests (A : Scale.FirstMode P) :
    ∃ g : ℕ → ℝ → Z, Function.Injective g ∧
      (∀ j, X.graph.realized (fun u => AnalyticOnNhd ℝ u unitTimes) (g j)) ∧
      (X.chart.exceptional X.graph ν.val (range g))ᶜ = MMSMPhysical.Regular (D, .torus) ν ∧
      ∀ a n, Tendsto (fun j => Quant.J I.model a n (g j)) atTop (𝓝 (action (D, .torus) ν n a)) ∧
        ((((n+1 : ℕ) : ℝ≥0∞) < CXCore.duration (D, .torus) ν a) ↔
          ∃ j, Quant.Q I.model (2 * I.axes.forms.C) a n (g j) < 1) ∧
        ((((n+1 : ℕ) : ℝ≥0∞) < CXCore.duration (D, .torus) ν a) →
          Tendsto (fun j => Quant.Q I.model (2 * I.axes.forms.C) a n (g j)) atTop (𝓝 0)) ∧
        (CXCore.duration (D, .torus) ν a ≤ ((n+1 : ℕ) : ℝ≥0∞) →
          Tendsto (fun j => Quant.Q I.model (2 * I.axes.forms.C) a n (g j)) atTop (𝓝 ∞)) :=
  I.stripData.p03 I.axes.forms I.theory A


open MeasureTheory

include I in
theorem open_window (hc : Continuous X.data) (n : ℕ) :
    IsOpen {a | ((n+1 : ℕ) : ℝ≥0∞) < CXCore.duration (D, .torus) ν a} := by
  have he : {a | ((n+1 : ℕ) : ℝ≥0∞) < CXCore.duration (D, .torus) ν a} =
      {a | Survives I.model a n} := Set.ext fun a => (I.attachment a n).symm
  rw [he]
  exact Scale.open_survival I.axes.forms I.theory hc n

theorem measure_formula (hc : Continuous X.data) (μ : Measure (Data (D, .torus)))
    [IsFiniteMeasure μ] {g : ℕ → ℝ → Z} (hg : Tendsto (fun j => budget (g j)) atTop (𝓝 0))
    (n : ℕ) :
    let E := {a | CXCore.duration (D, .torus) ν a ≤ ((n+1 : ℕ) : ℝ≥0∞)}
    MeasurableSet E ∧
    Tendsto (fun j => μ (Quant.failedTest I.model g n j)) atTop (𝓝 (μ E)) ∧
    μ E = ⨅ j, μ (Quant.failedTest I.model g n j) := by
  have he : {a | CXCore.duration (D, .torus) ν a ≤ ((n+1 : ℕ) : ℝ≥0∞)} =
      {a | ¬ Survives I.model a n} := by
    ext a
    simp only [Set.mem_setOf_eq, I.attachment, not_lt]
  dsimp only
  rw [he]
  exact Scale.test_law I.axes.forms I.theory hc μ hg n

end PeriodicInputs
end GGHResidualPhysical.Native
end
