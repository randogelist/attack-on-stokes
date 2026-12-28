import Ramanujanse.T3SparseGeneratorDefect.Spine.Minimax

/-! Continuity in the stronger topology, the torus dilation and thin probes. -/

noncomputable section

set_option autoImplicit false

open Set Filter
open scoped ENNReal Topology

namespace T3SparseGeneratorDefect

variable {H X : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] {ν : ℝ}

/-- In the intended realization, rational contains the nonzero rational Fourier
polynomials. The pass criterion selects exactly its regular members. -/
structure Geometry [TopologicalSpace X] (D : Model H X ν) where
  rational : Set X
  countable : rational.Countable
  dense : Dense rational
  pass : ∀ x, x ∈ D.seeds ↔ x ∈ rational ∧ D.embed x ∈ D.regular
  probe_regular : ∀ x ∈ D.seeds, D.embed (D.dilate x) ∈ D.regular
  embed_cont : Continuous D.embed
  generator_cont : Continuous D.F
  enstrophy_cont : Continuous D.Z
  regular_open : IsOpen D.regular

namespace Model

variable (D : Model H X ν)

theorem probes_closure_null [MeasurableSpace H] (μ : MeasureTheory.Measure H)
    (L : H →L[ℝ] ℝ) (hL : ∀ a, L (D.J a) = 0)
    (hμ : μ {a : H | L a = 0} = 0) : μ (closure D.probes) = 0 := by
  refine MeasureTheory.measure_mono_null (closure_minimal ?_
    (isClosed_eq L.continuous (continuous_const : Continuous (fun _ : H => (0 : ℝ))))) hμ
  rintro _ ⟨x, _, rfl⟩
  change L (D.embed (D.dilate x)) = 0
  rw [D.embed_dilate, hL]

variable [TopologicalSpace X] (G : Geometry D)

include G

theorem probes_countable : D.probes.Countable := by
  have hs : D.seeds ⊆ G.rational := fun x hx => ((G.pass x).mp hx).1
  exact (G.countable.mono hs).image _

theorem probes_regular : D.probes ⊆ D.regular := by
  rintro _ ⟨x, hx, rfl⟩
  exact G.probe_regular x hx

theorem seed_approx {x : X} (hx : D.embed x ∈ D.regular) :
    x ∈ closure D.seeds := by
  apply mem_closure_iff.mpr
  intro o ho hxo
  have hu : IsOpen (D.embed ⁻¹' D.regular) := G.regular_open.preimage G.embed_cont
  obtain ⟨y, ⟨hyo, hyr⟩, hyq⟩ :=
    mem_closure_iff.mp (G.dense x) _ (ho.inter hu) ⟨hxo, hx⟩
  exact ⟨y, hyo, (G.pass y).mpr ⟨hyq, hyr⟩⟩

theorem pullSlope_continuous (V : Potential H) : Continuous (D.pullSlope V) := by
  have h := V.property.1.continuous_fderiv_apply one_ne_zero
  exact h.comp ((D.J.continuous.comp G.embed_cont).prodMk
    (D.J.continuous.comp G.generator_cont))

theorem q_continuous : Continuous D.q := by
  exact (G.enstrophy_cont.pow 2).div_const _

/-- 4 comes from the generator, 256 from the action rate. -/
theorem pull_bound {V : Potential H} {c : ℝ} (hc : D.Coercive V c)
    {x : X} (hx : D.embed x ∈ D.regular) :
    D.pullSlope V x + (64 * c) * D.q x ≤ 0 := by
  let S : Set X := {y | D.pullSlope V y + (64 * c) * D.q y ≤ 0}
  have hclosed : IsClosed S :=
    isClosed_le ((D.pullSlope_continuous G V).add
      (continuous_const.mul (D.q_continuous G))) continuous_const
  have hsub : D.seeds ⊆ S := by
    intro b hb
    have hh : D.slope V (D.dilate b) ≤ -c * D.q (D.dilate b) := hc ⟨b, hb⟩
    rw [D.slope_dilate, D.q_dilate] at hh
    change D.pullSlope V b + (64 * c) * D.q b ≤ 0
    linarith only [hh]
  exact closure_minimal hsub hclosed (D.seed_approx G hx)

end Model

end T3SparseGeneratorDefect

end
