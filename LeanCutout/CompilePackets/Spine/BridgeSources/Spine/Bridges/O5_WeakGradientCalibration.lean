import Spine.Bridges.O5_FourierDissipation
import Spine.Bridges.O5_CompactSolenoidalCutoff

/-! # O5: native weak-gradient tests

The native weakGradient accepts all compact smooth vector tests,
not merely solenoidal momentum tests. On R^d the compact cutoff
of a real Schwartz vector test therefore suffices. Passing in
L² for both the test and its directional derivative extends the
original witness identity to every real Schwartz vector test.

No approximation of the original velocity, no energy equality,
and no Navier--Stokes regularity theorem is required here.

The Fourier dissipation handoff still needs complexification of
these identities, the periodic character derivative adapter, and
the reverse gradient realization. This file prepares the real
native-test bridge and does not assert a compiler receipt.
-/

set_option autoImplicit false

namespace AttackOnStokes.Bridges.DimensionalGGHMMSM.O5

open MeasureTheory Set Filter LineDeriv
open scoped ENNReal Topology SchwartzMap InnerProductSpace ContDiff FourierTransform
open D3_QFB.EnergyPath WeakQFDimensional

noncomputable section

/-- On the original Euclidean model, dx is the usual directional
derivative. This is a definitional identification, not a rescaling. -/
theorem euclidean_dx_lineDeriv (d : ℕ) {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (φ : Vec d → F) (i : Fin d) (x : Vec d) :
    dx (euclidean d) φ i x =
      lineDeriv ℝ φ x (EuclideanSpace.single i 1) := rfl

theorem euclidean_test_iff (d : ℕ) {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (φ : Vec d → F) :
    test (euclidean d) φ ↔ HasCompactSupport φ ∧ ContDiff ℝ ∞ φ := by
  constructor
  · intro h
    refine ⟨h.1, ?_⟩
    simpa [euclidean] using h.2 (0 : Vec d)
  · rintro ⟨hc, hs⟩
    refine ⟨hc, fun x => ?_⟩
    change ContDiff ℝ ∞ (fun z : Vec d => φ (x+z))
    exact hs.comp (contDiff_const.add contDiff_id)

/-- Directional differentiation is continuous on the real Schwartz
test space. The native dx agrees pointwise on these tests. -/
def vectorTestDerivative (d : ℕ) (i : Fin d) :
    𝓢(Vec d,Vec d) →L[ℝ] 𝓢(Vec d,Vec d) :=
  (SchwartzMap.evalCLM ℝ (Vec d) (Vec d) (EuclideanSpace.single i 1)).comp
    (SchwartzMap.fderivCLM ℝ (Vec d) (Vec d))

theorem vectorTestDerivative_eq_dx (d : ℕ) (i : Fin d)
    (φ : 𝓢(Vec d,Vec d)) :
    (vectorTestDerivative d i φ : Vec d → Vec d) =
      dx (euclidean d) φ i := by
  funext x
  rw [euclidean_dx_lineDeriv, φ.differentiableAt.lineDeriv_eq_fderiv]
  rfl

/-- Transfer a native weak-gradient test to the genuine L² pairing,
accounting for the original raw representative and the Lp gradient.
No integrability is manufactured by assigning a default integral. -/
theorem weakGradient_L2_test
    {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] [TopologicalSpace Ω]
    (M : Space d Ω) (u : Field M) (raw : Ω → Vec d)
    (g : Fin d → Ω → Vec d)
    (hu : (fun x => u x) =ᵐ[M.μ] raw)
    (hg : ∀ i, MemLp (g i) 2 M.μ)
    (hw : weakGradient M raw g)
    (i : Fin d) (φ : Ω → Vec d) (ht : test M φ)
    (hφ : MemLp φ 2 M.μ) (hD : MemLp (dx M φ i) 2 M.μ) :
    ⟪(hg i).toLp (g i),hφ.toLp φ⟫_ℝ =
      -⟪u,hD.toLp (dx M φ i)⟫_ℝ := by
  rw [L2.inner_def, L2.inner_def]
  calc
    _ = ∫ x, ⟪g i x,φ x⟫_ℝ ∂M.μ := by
      apply integral_congr_ae
      filter_upwards [(hg i).coeFn_toLp, hφ.coeFn_toLp] with x hx hy
      rw [hx,hy]
    _ = -(∫ x, ⟪raw x,dx M φ i x⟫_ℝ ∂M.μ) := hw i φ ht
    _ = _ := by
      congr 1
      apply integral_congr_ae
      filter_upwards [hu,hD.coeFn_toLp] with x hx hy
      rw [hx,hy]

/-- Compact smooth Schwartz tests are a core for the pair
(test, its derivative) in L² x L². This is exactly the test
approximation needed by the original weakGradient identity. -/
theorem euclidean_test_core (d : ℕ) (i : Fin d)
    (φ : 𝓢(Vec d,Vec d)) :
    ∃ φN : ℕ → 𝓢(Vec d,Vec d),
      (∀ N,test (euclidean d) (φN N : Vec d → Vec d)) ∧
      Tendsto (fun N => (φN N).toLp 2 volume) atTop (𝓝 (φ.toLp 2 volume)) ∧
      Tendsto (fun N => (vectorTestDerivative d i (φN N)).toLp 2 volume)
        atTop (𝓝 ((vectorTestDerivative d i φ).toLp 2 volume)) := by
  let φN : ℕ → 𝓢(Vec d,Vec d) := fun N => cutoffSchwartz N φ
  have hc : Tendsto φN atTop (𝓝 φ) := cutoffSchwartz_tendsto φ
  let L : 𝓢(Vec d,Vec d) →L[ℝ] Field (euclidean d) :=
    SchwartzMap.toLpCLM ℝ (Vec d) 2 volume
  refine ⟨φN, ?_, ?_, ?_⟩
  · intro N
    exact (euclidean_test_iff d _).2
      ⟨cutoffSchwartz_compact N φ, (φN N).smooth ∞⟩
  · exact (L.continuous.tendsto φ).comp hc
  · exact ((L.comp (vectorTestDerivative d i)).continuous.tendsto φ).comp hc

/-- The native weakGradient relation extends to all real Schwartz
vector tests by L² continuity of the two dual pairings. -/
theorem euclidean_weakGradient_schwartz
    (d : ℕ) (u : Field (euclidean d)) (raw : Vec d → Vec d)
    (g : Fin d → Vec d → Vec d)
    (hu : (fun x => u x) =ᵐ[(euclidean d).μ] raw)
    (hg : ∀ i, MemLp (g i) 2 (euclidean d).μ)
    (hw : weakGradient (euclidean d) raw g)
    (i : Fin d) (φ : 𝓢(Vec d,Vec d)) :
    ⟪(hg i).toLp (g i),φ.toLp 2 volume⟫_ℝ =
      -⟪u,(vectorTestDerivative d i φ).toLp 2 volume⟫_ℝ := by
  obtain ⟨φN,ht,hφ,hD⟩ := euclidean_test_core d i φ
  have hN (N : ℕ) :
      ⟪(hg i).toLp (g i),(φN N).toLp 2 volume⟫_ℝ =
        -⟪u,(vectorTestDerivative d i (φN N)).toLp 2 volume⟫_ℝ := by
    have hd := (vectorTestDerivative d i (φN N)).memLp 2 volume
    have he := vectorTestDerivative_eq_dx d i (φN N)
    have hd' : MemLp (dx (euclidean d) (φN N) i) 2 (euclidean d).μ := by
      rw [← he]
      exact hd
    have H := weakGradient_L2_test (euclidean d) u raw g hu hg hw i
      (φN N) (ht N) ((φN N).memLp 2 volume) hd'
    have hto : hd'.toLp (dx (euclidean d) (φN N) i) =
        (vectorTestDerivative d i (φN N)).toLp 2 volume := by
      apply Lp.ext
      filter_upwards [hd'.coeFn_toLp, hd.coeFn_toLp] with x hx hy
      rw [hx,hy,← he]
    rw [hto] at H
    exact H
  have hleft := (continuous_const.inner continuous_id :
      Continuous (fun z : Field (euclidean d) => ⟪(hg i).toLp (g i),z⟫_ℝ))
  have hright := (continuous_const.inner continuous_id :
      Continuous (fun z : Field (euclidean d) => ⟪u,z⟫_ℝ)).neg
  have hL := (hleft.tendsto (φ.toLp 2 volume)).comp hφ
  have hR := (hright.tendsto ((vectorTestDerivative d i φ).toLp 2 volume)).comp hD
  exact tendsto_nhds_unique
    (hL.congr' (Eventually.of_forall hN)) hR

/-- This receiving statement transports the exact original Euclidean
gradient identity to Fourier dissipation, once the real-to-complex
Schwartz test adapter has been supplied. It makes the remaining
adapter explicit rather than assuming a norm equality. -/
def RealSchwartzGradientAdapter (d : ℕ) : Prop :=
  ∀ (u v : Field (euclidean d)) (i : Fin d),
    (∀ φ : 𝓢(Vec d,Vec d),
      ⟪v,φ.toLp 2 volume⟫_ℝ =
        -⟪u,(vectorTestDerivative d i φ).toLp 2 volume⟫_ℝ) →
    ∂_{EuclideanSpace.single i (1:ℝ)}
        (((complexify d).compLp u : Lp (CVec d) 2 (volume : Measure (Vec d))) :
          𝓢'(Vec d,CVec d)) =
        (((complexify d).compLp v : Lp (CVec d) 2 (volume : Measure (Vec d))) :
          𝓢'(Vec d,CVec d))

theorem wholeSq_eq_native_weakGradient_of_adapter
    (d : ℕ) (A : RealSchwartzGradientAdapter d)
    (u : Field (euclidean d)) (raw : Vec d → Vec d)
    (g : Fin d → Vec d → Vec d)
    (hu : (fun x => u x) =ᵐ[(euclidean d).μ] raw)
    (hg : ∀ i,MemLp (g i) 2 (euclidean d).μ)
    (hw : weakGradient (euclidean d) raw g) :
    wholeSq d 2 u = ∑ i, ENNReal.ofReal (‖(hg i).toLp (g i)‖^2) := by
  apply wholeSq_eq_distributional_gradient d u (fun i => (hg i).toLp (g i))
  intro i
  exact A u ((hg i).toLp (g i)) i
    (euclidean_weakGradient_schwartz d u raw g hu hg hw i)

theorem wholeSq_eq_native_dissipation_of_adapter
    (d : ℕ) (A : RealSchwartzGradientAdapter d)
    {ν : ℝ} {a : Field (euclidean d)}
    (p : LHPath (euclidean d) ν a) :
    ∀ᵐ t ∂volume.restrict (Ici (0:ℝ)),
      wholeSq d 2 (p.1 t) =
        ENNReal.ofReal (dissip (euclidean d) p.2.grad t) :=
  witness_dissipation_of_spatial_identity (euclidean d) (wholeSq d 2)
    (fun u raw g hu hg hw =>
      wholeSq_eq_native_weakGradient_of_adapter d A u raw g hu hg hw) p

#check @euclidean_test_iff
#check @weakGradient_L2_test
#check @euclidean_test_core
#check @euclidean_weakGradient_schwartz
#check @wholeSq_eq_native_dissipation_of_adapter

end
end AttackOnStokes.Bridges.DimensionalGGHMMSM.O5
