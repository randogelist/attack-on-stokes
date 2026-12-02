import ModifiedNSE.CofinalEstimates
import MethbokeAddon.WeakFouriermanB.LocalGalerkinLimit

/-! Compactness of a selected sequence of canonical Galerkin flows on one time window. -/

set_option autoImplicit false

open Set Filter Metric MeasureTheory SingularClosure
open MethbokeAddon.WeakFouriermanB
open scoped Topology BoundedContinuousFunction Interval

noncomputable section
namespace ModifiedNSE.Cofinal

local instance compactCofinalInterval (T : ℝ) : CompactSpace (Icc (0 : ℝ) T) :=
  isCompact_iff_compactSpace.mp isCompact_Icc

/-- Extract a uniformly convergent subsequence entirely within the selected cutoffs. -/
theorem canonical_H0_subsequence
    (ν : ℝ) (hν : 0 < ν) (a : Field) (ha : SmoothSigmaZero a)
    (φ : ℕ → ℕ) (T : ℝ) (hT : 0 < T) (S : ℝ) (hS : 0 ≤ S)
    (hH2 : ∀ n : ℕ, (∫ t in (0 : ℝ)..T,
      ‖(canonicalGalerkinSolution ν hν a ha (φ n + 1)).sobolevState 2 t‖ ^ 2) ≤ S) :
    ∃ u : C(Icc (0 : ℝ) T, TorusSobolev 0), ∃ ψ : ℕ → ℕ,
      StrictMono ψ ∧ TendstoUniformly
        (fun n (t : Icc (0 : ℝ) T) =>
          (canonicalGalerkinSolution ν hν a ha (φ (ψ n) + 1)).sobolevState 0 t.val)
        u atTop := by
  let g := fun n => canonicalGalerkinSolution ν hν a ha (φ n + 1)
  obtain ⟨B, hB, hbound⟩ :=
    ModifiedNSE.Cofinal.local_galerkin_high_order_pointwise ν hν a ha φ g T hT S hS hH2 1
  obtain ⟨M, hM, hmod⟩ :=
    ModifiedNSE.Cofinal.local_galerkin_high_order_time_modulus ν hν a ha φ g T hT S hS hH2 0
  let F : ℕ → (Icc (0 : ℝ) T) →ᵇ TorusSobolev 0 :=
    fun n => canonicalSobolevCurveBounded ν hν a ha T (φ n)
  let K : Set (TorusSobolev 0) := closure ((torusSobolevInclusion 0) ''
    closedBall (0 : TorusSobolev 1) (B + 1))
  have hK : IsCompact K :=
    (torusSobolevInclusion_compact 0).isCompact_closure_image_closedBall (B + 1)
  have hrange (n : ℕ) (t : Icc (0 : ℝ) T) : F n t ∈ K := by
    apply subset_closure
    refine ⟨(g n).sobolevState 1 t.val, ?_, ?_⟩
    · rw [mem_closedBall, dist_zero_right]
      have hb := hbound n t.val t.property
      nlinarith [sq_nonneg (‖(g n).sobolevState 1 t.val‖ - 1)]
    · exact (g n).sobolevState_inclusion 0 t.val
  have huni : UniformEquicontinuous (fun n (t : Icc (0 : ℝ) T) => F n t) := by
    rw [Metric.uniformEquicontinuous_iff]
    intro ε hε
    refine ⟨ε ^ 2 / (M + 1), div_pos (sq_pos_of_pos hε) (by linarith), ?_⟩
    intro x y hxy n
    change dist (x.val : ℝ) y.val < ε ^ 2 / (M + 1) at hxy
    rw [Real.dist_eq] at hxy
    have hsmall : (M + 1) * |x.val - y.val| < ε ^ 2 := by
      have h := (lt_div_iff₀ (by linarith : 0 < M + 1)).mp hxy
      simpa only [mul_comm] using h
    have hb := hmod n y.val y.property x.val x.property
    rw [dist_eq_norm]
    change ‖(g n).sobolevState 0 x.val - (g n).sobolevState 0 y.val‖ < ε
    nlinarith [abs_nonneg (x.val - y.val), norm_nonneg
      ((g n).sobolevState 0 x.val - (g n).sobolevState 0 y.val)]
  have hequi : Equicontinuous ((↑) : (Set.range F) → (Icc (0 : ℝ) T) → TorusSobolev 0) := by
    have he : ((↑) : (Set.range F) → (Icc (0 : ℝ) T) → TorusSobolev 0) =
        (fun f : Set.range F => fun t => F f.property.choose t) := by
      funext f t
      exact congrArg (fun q : (Icc (0 : ℝ) T) →ᵇ TorusSobolev 0 => q t)
        f.property.choose_spec.symm
    rw [he]
    exact huni.equicontinuous.comp (fun f : Set.range F => f.property.choose)
  have hcompact : IsCompact (closure (Set.range F)) :=
    BoundedContinuousFunction.arzela_ascoli K hK (Set.range F)
      (by intro f t hf; obtain ⟨n, rfl⟩ := hf; exact hrange n t) hequi
  obtain ⟨u, _, ψ, hψ, hconv⟩ := hcompact.tendsto_subseq
    (fun n => subset_closure (Set.mem_range_self n))
  refine ⟨u.toContinuousMap, ψ, hψ, ?_⟩
  change TendstoUniformly (fun n t => F (ψ n) t) (fun t => u t) atTop
  simpa only [Function.comp_def] using
    (BoundedContinuousFunction.tendsto_iff_tendstoUniformly.mp hconv)

/-- An H² time-integral bound along one strictly increasing canonical sequence
constructs the untruncated local Sobolev flow with the original Fourier data. -/
theorem local_sobolev_flow_of_cofinal_H2
    (ν : ℝ) (hν : 0 < ν) (a : Field) (ha : SmoothSigmaZero a)
    (φ : ℕ → ℕ) (hφ : StrictMono φ) (T : ℝ) (hT : 0 < T) (S : ℝ) (hS : 0 ≤ S)
    (hH2 : ∀ n : ℕ, (∫ t in (0 : ℝ)..T,
      ‖(canonicalGalerkinSolution ν hν a ha (φ n + 1)).sobolevState 2 t‖ ^ 2) ≤ S) :
    ∃ L : LocalSobolevFlow ν T, (L.state 0 0).val = datumFourierCoeff a := by
  classical
  obtain ⟨v, ψ, hψ, hv⟩ := canonical_H0_subsequence ν hν a ha φ T hT S hS hH2
  let θ := φ ∘ ψ
  have hθ : StrictMono θ := hφ.comp hψ
  let g := fun n => canonicalGalerkinSolution ν hν a ha (θ n + 1)
  let u : ℝ → TorusSobolev 0 := fun t =>
    if ht : t ∈ Icc (0 : ℝ) T then v ⟨t, ht⟩ else 0
  have hrestrict : (fun t : Icc (0 : ℝ) T => u t.val) = v := by
    funext t
    simp only [u, dif_pos t.property]
  have hconv : TendstoUniformlyOn (fun n t => (g n).sobolevState 0 t)
      u atTop (Icc (0 : ℝ) T) := by
    apply tendstoUniformlyOn_iff_tendstoUniformly_comp_coe.mpr
    change TendstoUniformly (fun n (t : Icc (0 : ℝ) T) => (g n).sobolevState 0 t.val)
      (fun t : Icc (0 : ℝ) T => u t.val) atTop
    rw [hrestrict]
    exact hv
  have hu : ContinuousOn u (Icc (0 : ℝ) T) :=
    hconv.continuousOn (Filter.Eventually.of_forall
      (fun n => ((g n).sobolevState_continuousOn 0).mono (fun t ht => ht.1))).frequently
  have hbound (s : ℕ) : ∃ B : ℝ, 0 ≤ B ∧
      ∀ (n : ℕ) (t : ℝ), t ∈ Icc (0 : ℝ) T → ‖(g n).sobolevState s t‖ ≤ B := by
    obtain ⟨B, hB, hb⟩ := ModifiedNSE.Cofinal.local_galerkin_high_order_pointwise
      ν hν a ha θ g T hT S hS (fun n => hH2 (ψ n)) s
    refine ⟨B + 1, by linarith, ?_⟩
    intro n t ht
    have hn := hb n t ht
    nlinarith [sq_nonneg (‖(g n).sobolevState s t‖ - 1)]
  obtain ⟨L, hL⟩ := local_sobolev_flow_of_galerkin_limit ν a θ hθ g T hT u hu hconv hbound
  refine ⟨L, ?_⟩
  have hzero : (0 : ℝ) ∈ Icc (0 : ℝ) T := ⟨le_rfl, hT.le⟩
  rw [hL 0 hzero]
  change (u 0).val = datumFourierCoeff a
  have hu0 : u 0 = v ⟨0, hzero⟩ := dif_pos hzero
  rw [hu0]
  exact canonicalSobolevLimit_initial_coeff ν hν a ha T hT.le v θ hθ hv

/-- The same initial trace in physical torus L². -/
theorem local_sobolev_flow_initial_physical_of_cofinal_H2
    (ν : ℝ) (hν : 0 < ν) (a : Field) (ha : SmoothSigmaZero a)
    (φ : ℕ → ℕ) (hφ : StrictMono φ) (T : ℝ) (hT : 0 < T) (S : ℝ) (hS : 0 ≤ S)
    (hH2 : ∀ n : ℕ, (∫ t in (0 : ℝ)..T,
      ‖(canonicalGalerkinSolution ν hν a ha (φ n + 1)).sobolevState 2 t‖ ^ 2) ≤ S) :
    ∃ L : LocalSobolevFlow ν T, (L.state 0 0).val = datumFourierCoeff a ∧
      torusSobolevL2 (L.state 0 0) = torusPhysicalDatumL2 a ha.smooth.continuous := by
  obtain ⟨L, hL⟩ := local_sobolev_flow_of_cofinal_H2 ν hν a ha φ hφ T hT S hS hH2
  refine ⟨L, hL, torusSobolevL2_eq_of_fourierCoeff _ _ ?_⟩
  rw [torusPhysicalDatumL2_fourierCoeff, hL]

end ModifiedNSE.Cofinal
end
