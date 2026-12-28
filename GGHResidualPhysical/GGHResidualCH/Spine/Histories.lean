import GGHResidualCH.Spine.Cardinal

/-!
Physical graph with values in a real normed space. Histories use functions
on the real line to express derivatives at the endpoints. Separation below
always tests the actual restriction to the closed observation interval.
-/
noncomputable section
namespace GGHResidualCH
open Set Filter RiemannWetzel
open scoped Topology
set_option autoImplicit false

def unitTimes : Set ℝ := Icc 0 1

variable {W Z : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- At the periodic specialization D is the Sobolev inclusion, L = ν A,
and B is the projected convection map. -/
structure Graph (W Z : Type) [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] where
  D : W →L[ℝ] Z
  L : W →L[ℝ] Z
  B : W →L[ℝ] W →L[ℝ] Z

def Graph.momentum (G : Graph W Z) (u : ℝ → W) (t : ℝ) : Z :=
  G.D (deriv u t) + G.L (u t) + G.B (u t) (u t)

def Graph.realized (G : Graph W Z) (smooth : (ℝ → W) → Prop) (r : ℝ → Z) : Prop :=
  ∃ u : ℝ → W, smooth u ∧ AnalyticOnNhd ℝ u unitTimes ∧ u 0 = 0 ∧ u 1 = 0 ∧
    (∀ t ∈ unitTimes, u (1-t) = u t) ∧ r = G.momentum u

theorem bx01_graph [CompleteSpace W] (G : Graph W Z) {u : ℝ → W}
    (hu : AnalyticOnNhd ℝ u unitTimes) :
    AnalyticOnNhd ℝ (G.momentum u) unitTimes := by
  intro t ht
  have ha := hu t ht
  exact (((G.D.analyticAt (deriv u t)).comp ha.deriv).add
    ((G.L.analyticAt (u t)).comp ha)).add
      ((G.B.analyticAt_bilinear (u t, u t)).comp₂ (f := u) (g := u) (x := t) ha ha)

def budget (r : ℝ → Z) : ℝ := Real.sqrt (∫ t in (0:ℝ)..1, ‖r t‖ ^ 2)

def PointCount (E : Set ℝ) (Γ : Set (ℝ → Z)) : Prop :=
  ∀ t ∈ E, ((fun r : ℝ → Z => r t) '' Γ).Countable

def Separate (Γ : Set (ℝ → Z)) : Prop :=
  ∀ r ∈ Γ, ∀ s ∈ Γ, EqOn r s unitTimes → r = s

structure Family (P : (ℝ → Z) → Prop) (E : Set ℝ) (Γ : Set (ℝ → Z)) : Prop where
  realizes : ∀ r ∈ Γ, P r
  analytic : ∀ r ∈ Γ, AnalyticOnNhd ℝ r unitTimes
  positive : ∀ r ∈ Γ, 0 < budget r
  separates : Separate Γ
  counts : PointCount E Γ

def GW (P : (ℝ → Z) → Prop) (E : Set ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ Γ : Set (ℝ → Z), ¬ Γ.Countable ∧ Family P E Γ ∧
    ∀ r ∈ Γ, budget r < ε

def GGH_RESIDUAL_WETZEL (G : Graph W Z) (smooth : (ℝ → W) → Prop) : Prop :=
  GW (G.realized smooth) unitTimes

theorem bx01_finite {r s : ℝ → Z} (hr : AnalyticOnNhd ℝ r unitTimes)
    (hs : AnalyticOnNhd ℝ s unitTimes) (hne : ¬ EqOn r s unitTimes) :
    {t | t ∈ unitTimes ∧ r t = s t}.Finite := by
  have hmem : {t : ℝ | r t = s t}ᶜ ∈ codiscreteWithin unitTimes :=
    (hr.eqOn_or_eventually_ne_of_preconnected hs isPreconnected_Icc).resolve_left hne
  have hK : IsCompact unitTimes := isCompact_Icc
  apply (hK.finite_sdiff_of_mem_codiscreteWithin hmem).subset
  exact fun _ ht => ⟨ht.1, fun h => h ht.2⟩

theorem bx01_coincidence {r s : ℝ → Z} (hr : AnalyticOnNhd ℝ r unitTimes)
    (hs : AnalyticOnNhd ℝ s unitTimes) (hne : ¬ EqOn r s unitTimes) :
    {t | t ∈ unitTimes ∧ r t = s t}.Countable :=
  (bx01_finite hr hs hne).countable

theorem bx03_upper {P : (ℝ → Z) → Prop} {E : Set ℝ} (hE : E ⊆ unitTimes)
    {Γ : Set (ℝ → Z)} (h : Family P E Γ) (hu : ¬ Γ.Countable) :
    Cardinal.mk E ≤ Cardinal.aleph 1 := by
  apply upper hu h.counts
  intro r hr s hs hne
  have hc := bx01_coincidence (h.analytic r hr) (h.analytic s hs)
    (fun e => hne (h.separates r hr s hs e))
  apply hc.mono
  intro t ht
  exact And.intro (hE ht.1) ht.2

theorem bx03 {P : (ℝ → Z) → Prop} {E : Set ℝ} (hE : E ⊆ unitTimes)
    (h : GW P E) : Cardinal.mk E ≤ Cardinal.aleph 1 := by
  obtain ⟨_, hu, hf, _⟩ := h 1 one_pos
  exact bx03_upper hE hf hu

theorem eq_of_real_interval {r s : ℝ → Z} (hr : AnalyticOnNhd ℝ r univ)
    (hs : AnalyticOnNhd ℝ s univ) (e : EqOn r s unitTimes) : r = s := by
  have hi : unitTimes ∈ 𝓝 (1/2 : ℝ) := Icc_mem_nhds (by norm_num) (by norm_num)
  exact hr.eq_of_eventuallyEq hs (show r =ᶠ[𝓝 (1/2 : ℝ)] s from
    Filter.eventually_of_mem hi (fun _ ht => e ht))

theorem bx07_full_jet [CompleteSpace Z] {r s : ℝ → Z}
    (hr : AnalyticOnNhd ℝ r unitTimes) (hs : AnalyticOnNhd ℝ s unitTimes)
    {t : ℝ} (ht : t ∈ unitTimes)
    (h : ∀ n : ℕ, iteratedDeriv n r t = iteratedDeriv n s t) : EqOn r s unitTimes := by
  have ha := hr t ht
  have hb := hs t ht
  have htop : analyticOrderAt (r - s) t = ⊤ := by
    apply ENat.eq_top_iff_forall_ge.mpr
    intro n
    apply (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero (ha.sub hb)).mpr
    intro i _
    rw [iteratedDeriv_sub ha.contDiffAt hb.contDiffAt, h i, sub_self]
  apply hr.eqOn_of_preconnected_of_eventuallyEq hs isPreconnected_Icc ht
  exact (analyticOrderAt_eq_top.mp htop).mono fun _ e => sub_eq_zero.mp e

theorem Family.jet_injective [CompleteSpace Z] {P : (ℝ → Z) → Prop}
    {E : Set ℝ} {Γ : Set (ℝ → Z)} (h : Family P E Γ)
    {t : ℝ} (ht : t ∈ unitTimes) :
    InjOn (fun r : ℝ → Z => fun n : ℕ => iteratedDeriv n r t) Γ := by
  intro r hr s hs e
  exact h.separates r hr s hs
    (bx07_full_jet (h.analytic r hr) (h.analytic s hs) ht (fun n => congrFun e n))

end GGHResidualCH
end
