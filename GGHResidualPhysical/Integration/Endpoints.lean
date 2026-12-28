import Integration.NativeTrace

/-! P00–P03 for the assembled model. Only the torus branch enters. -/
noncomputable section
namespace GGHResidualPhysical.Native
open BTierLeanTreeMirror MMSMPhysical MeasureTheory Filter Set
open GGHResidualCH GGHResidualCH.Window
open scoped ENNReal Topology
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
set_option maxRecDepth 4000

variable {H W Z : Type} [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [CompleteSpace Z]
  {D : {m : ℕ // 2 ≤ m}} {m : ℕ} {ν : MMSM.RealViscosity}
  {X : Scale (Data (D, .torus)) H W Z} {P : X.Spatial D.val m}

namespace CompactFourier
variable (U : CompactFourier P ν) (F : X.Forms) (R : X.LinearTheory)
local notation "M" => Scale.model F R

include U in
theorem p00 : Matches M X.chart X.graph ν.val := by
  rw [← U.viscosity]
  exact Scale.model_matches F R

include U in
theorem p01 (a : Data (D, .torus)) (n : ℕ) :
    Survives M a n ↔ ((n+1 : ℕ) : ℝ≥0∞) < CXCore.duration (D, .torus) ν a :=
  bx16 (U.p00 F R) U.restriction a n

include U F R in
theorem p02 {Γ : Set (ℝ → Z)} (hc : ∀ r ∈ Γ, ContinuousOn r unitTimes)
    (ha : Accum budget Γ) :
    X.chart.exceptional X.graph ν.val Γ = Res M Γ ∧
    Res M Γ = ⋃ n : ℕ, {a | CXCore.duration (D, .torus) ν a ≤ ((n+1 : ℕ) : ℝ≥0∞)} ∧
    (Res M Γ)ᶜ = MMSMPhysical.Regular (D, .torus) ν ∧
    (Res M Γ)ᶜ = (LocalNative.Deterministic.PW.analysis.selected (D, .torus) ν).admitted := by
  have Hm := U.p00 F R
  refine ⟨Hm.exceptional_eq hc, ?_, regular_eq Hm U.restriction ha,
    selected_eq Hm U.restriction ha⟩
  ext a
  rw [mem_iUnion]
  exact exists_congr fun n => diverges_iff Hm U.restriction ha a n

include U in
theorem action_value (a : Data (D, .torus)) (n : ℕ) :
    Quant.A M a n = action (D, .torus) ν n a := by
  by_cases hs : Survives M a n
  · obtain ⟨v, hv⟩ := hs
    rw [Quant.A, Quant.value_eq M hv, action_eq (U.p00 F R) U.restriction hv]
  · exact ((Quant.A_top M a n).mpr hs).trans
      ((action_top_iff (U.p00 F R) U.restriction a n).mpr hs).symm

include U in
theorem native_limit {ι : Type*} {l : Filter ι} {r : ι → ℝ → Z}
    (hr : Tendsto (fun j => budget (r j)) l (𝓝 0)) (a : Data (D, .torus)) (n : ℕ) :
    Tendsto (fun j => Quant.J M a n (r j)) l (𝓝 (action (D, .torus) ν n a)) := by
  rw [← U.action_value F R]
  exact Quant.bx17_limit M hr a n

include U in
theorem p03 (A : Scale.FirstMode P) :
    ∃ g : ℕ → ℝ → Z, Function.Injective g ∧
      (∀ j, X.graph.realized (fun u => AnalyticOnNhd ℝ u unitTimes) (g j)) ∧
      (X.chart.exceptional X.graph ν.val (range g))ᶜ = MMSMPhysical.Regular (D, .torus) ν ∧
      ∀ a n, Tendsto (fun j => Quant.J M a n (g j)) atTop (𝓝 (action (D, .torus) ν n a)) ∧
        ((((n+1 : ℕ) : ℝ≥0∞) < CXCore.duration (D, .torus) ν a) ↔
          ∃ j, Quant.Q M (2 * F.C) a n (g j) < 1) ∧
        ((((n+1 : ℕ) : ℝ≥0∞) < CXCore.duration (D, .torus) ν a) →
          Tendsto (fun j => Quant.Q M (2 * F.C) a n (g j)) atTop (𝓝 0)) ∧
        (CXCore.duration (D, .torus) ν a ≤ ((n+1 : ℕ) : ℝ≥0∞) →
          Tendsto (fun j => Quant.Q M (2 * F.C) a n (g j)) atTop (𝓝 ∞)) := by
  let c := X.ν * (2 * Real.pi)^2
  obtain ⟨_, hc, ha⟩ := Quant.shear_family c A.unit_norm
  have hg := Quant.shear_small c A.unit_norm
  refine ⟨_, Quant.shear_injective c A.unit_norm, A.realized,
    chart_eq (U.p00 F R) U.restriction (fun r hr => (hc r hr).1) ha, ?_⟩
  intro a n
  have hs := U.p01 F R a n
  exact ⟨U.native_limit F R hg a n, hs.symm.trans (Scale.passes F R hg a n),
    fun h => Quant.bx18_zero M hg (hs.mpr h),
    fun h => Quant.bx18_infty M hg (fun hv => h.not_gt (hs.mp hv))⟩

include U F R in
theorem wetzel {smooth : (ℝ → W) → Prop} {h : W} (hd : X.D h ≠ 0)
    (hs : SmoothProfile smooth h) (a : Data (D, .torus)) :
    RiemannWetzel.CH ∧ a ∈ MMSMPhysical.Regular (D, .torus) ν ↔
      ∃ Γ : Set (ℝ → Z), Coherent (X.graph.realized smooth) Γ ∧
        ∀ n : ℕ, ∃ K : ℝ, ∀ ε : ℝ, 0 < ε →
          ¬ {r | r ∈ Γ ∧ budget r < ε ∧
            ∃ v, X.chart.solves X.graph a n (horizon n) (some r) v ∧
              X.chart.cost ν.val (horizon n) v ≤ K}.Countable := by
  have Hm := U.p00 F R
  have he : X.chart.regular X.graph = MMSMPhysical.Regular (D, .torus) ν := by
    have ha := accumulating_without_ch X.graph hd hs
    rw [Hm.regular_eq, ← regular_eq Hm U.restriction ha, Window.bx16 M ha]
  rw [← he]
  exact Hm.bx18_chart hd hs a

end CompactFourier
end GGHResidualPhysical.Native
end
