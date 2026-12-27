import MMSMPhysical.LocalNative.Deterministic.Spine.Lift
import MMSMPhysical.LocalNative.Deterministic.Spine.Upgrade

/-! Recover upper states on the whole closed slab, including both endpoints. -/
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
variable {P : ProductFacts M} {δ : ℝ}

def Orbit (p : PhaseFacts P ν δ) (y : Paths M) :=
  ContDiff ℝ ∞ (fun a => p.translate a y)

/-- One application of 1 minus the spatial Laplacian to a smooth orbit. -/
def LaplaceRule (p : PhaseFacts P ν δ) : Prop :=
  ∀ y : Paths M, Orbit p y → ∃ w : Paths M, Orbit p w ∧
    ∀ t, (w t).val =ᵐ[M.μ] M.higherRaw 2 (y t)

def Tower (M : Chart d Ω) (y : Paths M) : Prop :=
  ∀ m : ℕ, ∃ w : Paths M, ∀ t, (w t).val =ᵐ[M.μ] M.higherRaw m (y t)

theorem tower_of_orbit {p : PhaseFacts P ν δ} (h : LaplaceRule p)
    {y : Paths M} (hy : Orbit p y) : Tower M y := by
  have he (m : ℕ) : ∃ w : Paths M, Orbit p w ∧
      ∀ t, (w t).val =ᵐ[M.μ] M.higherRaw (2*m) (y t) := by
    induction m with
    | zero =>
      refine ⟨y,hy,?_⟩
      intro t
      filter_upwards with k
      simp [Chart.higherRaw]
    | succ m ih =>
      obtain ⟨v,hv,he⟩ := ih
      obtain ⟨w,hw,hw'⟩ := h v hv
      refine ⟨w,hw,?_⟩
      intro t
      filter_upwards [hw' t,he t] with k hk hl
      rw [hk, Chart.higherRaw, hl, Chart.higherRaw, Chart.higherRaw, smul_smul,
        show 2 * (m + 1) = 2 + 2*m by omega, pow_add]
  intro m
  obtain ⟨v,_,hv⟩ := he ((m+1)/2)
  by_cases hm : 2*((m+1)/2) = m
  · rw [hm] at hv
    exact ⟨v,hv⟩
  have h' : 2*((m+1)/2) = m+1 := by omega
  rw [h'] at hv
  refine ⟨⟨fun t => M.lower (v t), M.lower.continuous.comp v.continuous⟩,?_⟩
  intro t
  change (M.lower (v t)).val =ᵐ[M.μ] _
  filter_upwards [M.lower_ae (v t),hv t] with k hk hl
  rw [hk, hl, Chart.higherRaw, Chart.higherRaw, smul_smul, pow_succ',
    ← mul_assoc, inv_mul_cancel₀ (M.bessel_pos k).ne', one_mul]

theorem upper_of_tower (hd : 2 ≤ d) {x y : Paths M} (hx : thetaPath M y = x)
    (hy : Tower M y) :
    (∀ t, M.canRaise (x t) ∧ M.raise (x t) ∈ M.smoothCore ∧ M.half (M.raise (x t)) = y t) ∧
    ∀ m, Continuous (fun t => M.higher m (M.raise (x t))) := by
  obtain ⟨v,hv⟩ := hy 1
  have he (t : UnitTime) : M.lower (v t) = y t := by
    apply Subtype.ext
    apply Lp.ext
    filter_upwards [M.lower_ae (v t),hv t] with k hl h
    rw [hl,h,Chart.higherRaw,pow_one,smul_smul,inv_mul_cancel₀ (M.bessel_pos k).ne',one_smul]
  have hb (t : UnitTime) : bridge M (M.half (v t)) = x t := by
    rw [← theta_half M (by omega)]
    change theta M (M.lower (v t)) = _
    rw [he, ← hx]
    rfl
  have hr (t : UnitTime) : M.raise (x t) = M.half (v t) := by rw [← hb,raise_bridge]
  have ho (m : ℕ) : ∃ w : Paths M,
      ∀ t, (w t).val =ᵐ[M.μ] M.higherRaw m (M.raise (x t)) := by
    obtain ⟨u,hu⟩ := hy (m+1)
    refine ⟨⟨fun t => M.half (u t),M.half.continuous.comp u.continuous⟩,?_⟩
    intro t
    rw [hr]
    change (M.half (u t)).val =ᵐ[M.μ] _
    filter_upwards [M.half_ae (u t),M.half_ae (v t),hu t,hv t] with k h₁ h₂ h₃ h₄
    simp only [Chart.higherRaw] at h₃ h₄ ⊢
    rw [h₁,h₂,h₃,h₄,pow_succ,pow_one]
    simp only [smul_smul]
    congr 1
    ring
  constructor
  · intro t
    refine ⟨?_,?_,?_⟩
    · rw [← hb t]; exact can_bridge M _
    · intro m
      obtain ⟨w,hw⟩ := ho m
      exact ⟨w t,hw t⟩
    · rw [hr]; exact he t
  · intro m
    obtain ⟨w,hw⟩ := ho m
    have e : (fun t => M.higher m (M.raise (x t))) = fun t => w t :=
      funext fun t => M.encode_eq _ _ (hw t)
    rw [e]
    exact w.continuous

def SmoothSlab (M : Chart d Ω) (s T : ℝ) (z : ℝ → M.X) : Prop :=
  (∀ t ∈ Icc s T, z t ∈ M.smoothCore) ∧
  ∀ m, ContDiffOn ℝ ∞ (fun t => M.higher m (z t)) (Icc s T)

def ModeSlab (P : ProductFacts M) (ν : MMSM.RealViscosity) (s T : ℝ) (z : ℝ → M.X) : Prop :=
  ∀ t ∈ tailSet s T, HasDerivWithinAt (fun r => twice M (z r))
    (timeRHS P ν (z t)) (Ici 0) t

/-- Finite-band tests are for the graph equation. They never refer to a
homogeneous fixed point, a physical solution or a stochastic input. -/
structure PathFacts (P : ProductFacts M) (ν : MMSM.RealViscosity) where
  phaseData : ∀ δ : ℝ, 0 < δ → PhaseFacts P ν δ
  laplace : ∀ δ hδ, LaplaceRule (phaseData δ hδ)
  evolution : ∀ s δ : ℝ, 0 ≤ s → 0 < δ → ∀ b ∈ M.smoothCore, ∀ y : Paths M,
    y = heatPath M ν δ (M.half b) + graphQ P ν δ y y →
    ∀ z : ℝ → M.X, (∀ t, M.half (z t) = y (clock s δ t)) →
    (∀ t ∈ Icc s (s+δ), z t ∈ M.smoothCore) →
    (∀ m, ContinuousOn (fun t => M.higher m (z t)) (Icc s (s+δ))) →
    TimeFacts P ν s (s+δ) z

def raised (M : Chart d Ω) (s δ : ℝ) (x : Paths M) (t : ℝ) := M.raise (x (clock s δ t))

theorem full_slab {S : Model i M} (hd : 2 ≤ d) (c : CoreLaw S) (a₀ : InitialFacts S)
    (r : SliceFacts S P ν) (D : PathFacts P ν) (N : Tensor M)
    {a : Data i} {s : ℝ} {b : SpaceField i} (seed : Seed i ν a s b)
    (hδ : 0 < δ) (x : Paths M)
    (hx : Fixed (N.realize ν i S.lift S.bound) b δ x) :
    (∀ t, M.canRaise (x t) ∧ M.raise (x t) ∈ M.smoothCore) ∧
    SmoothSlab M s (s+δ) (raised M s δ x) ∧ ModeSlab P ν s (s+δ) (raised M s δ x) := by
  obtain ⟨hb,_,he⟩ := S.identify c (seed_represented a₀ r seed)
  have init : x = heatPath M ν δ (bridge M (S.high b)) + nativeQ N ν δ x x := by
    rw [he]; exact hx
  obtain ⟨y,hy,hy'⟩ := lift_path hd P N ν hδ _ _ init
  have sm := orbit_smooth hδ (D.phaseData δ hδ) hb hy'
  obtain ⟨dom,cont⟩ := upper_of_tower hd hy (tower_of_orbit (D.laplace δ hδ) sm)
  let z := raised M s δ x
  have hs : 0 ≤ s := by
    rcases seed with ⟨e,_⟩ | ⟨h,_⟩
    · exact e.ge
    · exact h
  have hcl : Continuous (clock s δ) :=
    continuous_projIcc.comp (by fun_prop : Continuous (fun t : ℝ => (t-s)/δ))
  have hz : ∀ t ∈ Icc s (s+δ), z t ∈ M.smoothCore := fun t _ => (dom _).2.1
  have hc : ∀ m, ContinuousOn (fun t => M.higher m (z t)) (Icc s (s+δ)) :=
    fun m => ((cont m).comp hcl).continuousOn
  have tf := D.evolution s δ hs hδ _ hb y hy' z (fun t => (dom _).2.2) hz hc
  obtain ⟨hsm,hmd⟩ := upgrade hs (by linarith) hz hc tf
  exact ⟨fun t => ⟨(dom t).1,(dom t).2.1⟩,⟨hz,hsm⟩,hmd⟩

end MMSMPhysical.LocalNative.Deterministic
end
