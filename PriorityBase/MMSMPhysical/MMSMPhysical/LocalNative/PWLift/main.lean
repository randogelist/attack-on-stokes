import MMSMPhysical.LocalNative.PWLift.Spine.Force

/-!
PhysicalTests / WholeFacts preindex r4, shared rate and bilinear lift.

P07 and P15 use the same spatial proof. P08 and P16 retain the
finite-band time derivative at every interior time. The quantitative
estimates here concern Fourier coordinates, before physical synthesis.
-/
noncomputable section
open BTierLeanTreeMirror ModifiedNSE MeasureTheory Set
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 150000
set_option maxHeartbeats 2400000
set_option maxRecDepth 3500

namespace MMSMPhysical.LocalNative.Deterministic.PWLift
open CXCore CXCore.HeatKernel Band
variable {d : ℕ} {Ω : Type} [MeasurableSpace Ω] [AddCommGroup Ω]
variable {M : Chart d Ω}

/-- Projected part only, under exactly the hypotheses of TimeTests. -/
def ProjectedTests (P : ProductFacts M) (ν : MMSM.RealViscosity) : Prop :=
  ∀ s δ : ℝ, 0 ≤ s → 0 < δ → ∀ b ∈ M.smoothCore, ∀ y : Paths M,
    y = heatPath M ν δ (M.half b) + graphQ P ν δ y y →
    ∀ z : ℝ → M.X, (∀ t, M.half (z t) = y (clock s δ t)) →
    (∀ t ∈ Icc s (s+δ), z t ∈ M.smoothCore) →
    (∀ m, ContinuousOn (fun t => M.higher m (z t)) (Icc s (s+δ))) →
    ∀ n : ℕ, ∀ t ∈ Ioo s (s+δ),
      HasDerivAt (fun r => B M n (twice M (z r))) (B M n (timeRHS P ν (z t))) t

theorem time_iff_projected (P : ProductFacts M) (h : Translation.AdditiveWave M)
    (ν : MMSM.RealViscosity) : TimeTests P ν ↔ ProjectedTests P ν := by
  constructor
  · intro ht s δ hs hδ b hb y hy z hz hc hd
    exact (ht s δ hs hδ b hb y hy z hz hc hd).projected
  · intro hp s δ hs hδ b hb y hy z hz hc hd
    exact timeFacts_of_projected P h ν hc (hp s δ hs hδ b hb y hy z hz hc hd)

/-- Quantitative version of graph_tower, including order zero. -/
theorem graph_lift (P : ProductFacts M) (h : Translation.AdditiveWave M) (n : ℕ) :
    ∃ F : Bil M, ‖windowBil M F‖ ≤ (4 / 3 : ℝ) ^ n * ‖windowBil M (graphBase P)‖ ∧
      ∀ x y, graphFlux P (M.half ((twice M ^ n) x)) (M.half ((twice M ^ n) y)) =
        (twice M ^ n) (F x y) :=
  ⟨iterateUp P (graphBase P) n, iterate_bound P _ n, iterate_eq P (graph_cov P h) n⟩

/-- Both charts reduce to their projected derivative. No probabilistic input. -/
theorem main (d : ℕ) (hd : 2 ≤ d) (ν : MMSM.RealViscosity) :
    (TimeTests (TP d hd) ν ↔ ProjectedTests (TP d hd) ν) ∧
    (TimeTests (WP d hd) ν ↔ ProjectedTests (WP d hd) ν) :=
  ⟨time_iff_projected _ (Translation.periodic_wave d) ν,
   time_iff_projected _ (Translation.whole_wave d) ν⟩

end MMSMPhysical.LocalNative.Deterministic.PWLift
end
