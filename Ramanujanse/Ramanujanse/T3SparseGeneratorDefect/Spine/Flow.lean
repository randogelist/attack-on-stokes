import Ramanujanse.T3SparseGeneratorDefect.Spine.Geometry

/-! A positive-time chain rule and the action majorant on the regular set. -/

noncomputable section

set_option autoImplicit false

open Set Filter
open scoped ENNReal Topology

namespace T3SparseGeneratorDefect

variable {H X : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] {ν : ℝ}

/-- Only regular starts have an orbit in this interface. The strong initial
trace need not belong to X. The paid action starts at zero and has rate q. -/
structure Orbit (D : Model H X ν) (a : H) where
  path : ℝ → H
  paid : ℝ → ℝ
  start : path 0 = a
  paid_start : paid 0 = 0
  path_cont : ContinuousOn path (Ici 0)
  paid_cont : ContinuousOn paid (Ici 0)
  evolution : ∀ t : ℝ, 0 < t → ∃ x : X,
    D.embed x = path t ∧ D.embed x ∈ D.regular ∧
    HasDerivAt path (D.F x) t ∧ HasDerivAt paid (D.q x) t
  decay : Tendsto path atTop (𝓝 0)
  total : Tendsto paid atTop (𝓝 (D.action a))

/-- The extension of action off the regular domain is irrelevant. -/
structure Forward (D : Model H X ν) : Prop where
  zero_regular : (0 : H) ∈ D.regular
  caps : ∀ n : ℕ, IsClosed {a | a ∈ D.regular ∧ D.action a ≤ (n : ℝ)}
  orbits : ∀ a ∈ D.regular, Nonempty (Orbit D a)

theorem endpoint_le_start {g : ℝ → ℝ} {L : ℝ} (hc : ContinuousOn g (Ici 0))
    (hd : ∀ t : ℝ, 0 < t → ∃ r : ℝ, HasDerivAt g r t ∧ r ≤ 0)
    (hL : Tendsto g atTop (𝓝 L)) : L ≤ g 0 := by
  have hm : AntitoneOn g (Ici 0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici (0 : ℝ)) hc ?_ ?_
    · rw [interior_Ici]
      intro t ht
      obtain ⟨_, h, _⟩ := hd t ht
      exact h.differentiableAt.differentiableWithinAt
    · rw [interior_Ici]
      intro t ht
      obtain ⟨_, h, hr⟩ := hd t ht
      rw [h.deriv]
      exact hr
  apply le_of_tendsto hL
  exact eventually_atTop.2 ⟨0, fun t ht => hm (mem_Ici.mpr le_rfl) (mem_Ici.mpr ht) ht⟩

namespace Model

variable [TopologicalSpace X] (D : Model H X ν)

theorem action_majorant (G : Geometry D) {V : Potential H} {c : ℝ}
    (hc : D.Coercive V c) {a : H} (p : Orbit D a) :
    (64 * c) * D.action a ≤ V.val (D.J a) := by
  let g : ℝ → ℝ := fun t => V.val (D.J (p.path t)) + (64 * c) * p.paid t
  have hVJ : Continuous (fun x => V.val (D.J x)) :=
    V.property.1.continuous.comp D.J.continuous
  have hcont : ContinuousOn g (Ici 0) :=
    (hVJ.comp_continuousOn p.path_cont).add (continuousOn_const.mul p.paid_cont)
  have hder : ∀ t : ℝ, 0 < t → ∃ r : ℝ, HasDerivAt g r t ∧ r ≤ 0 := by
    intro t ht
    obtain ⟨x, he, hx, hp, hq⟩ := p.evolution t ht
    refine ⟨D.pullSlope V x + (64 * c) * D.q x, ?_, D.pull_bound G hc hx⟩
    have hJ : HasDerivAt (D.J ∘ p.path) (D.J (D.F x)) t :=
      D.J.hasFDerivAt.comp_hasDerivAt t hp
    have hV := (V.property.1.differentiable one_ne_zero (D.J (p.path t))).hasFDerivAt
    have hcomp : HasDerivAt (fun s => V.val (D.J (p.path s)))
        (fderiv ℝ V.val (D.J (p.path t)) (D.J (D.F x))) t :=
      hV.comp_hasDerivAt t hJ
    rw [← he] at hcomp
    exact hcomp.add (hq.const_mul (64 * c))
  have hend : Tendsto g atTop (𝓝 (V.val (D.J 0) + (64 * c) * D.action a)) :=
    ((hVJ.tendsto 0).comp p.decay).add (tendsto_const_nhds.mul p.total)
  have h := endpoint_le_start hcont hder hend
  simpa only [g, p.start, p.paid_start, map_zero, V.property.2, zero_add, mul_zero,
    add_zero] using h

end Model

end T3SparseGeneratorDefect

end
