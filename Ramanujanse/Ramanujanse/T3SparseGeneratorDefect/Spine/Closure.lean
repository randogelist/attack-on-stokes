import Ramanujanse.T3SparseGeneratorDefect.Spine.Flow

/-! Continuation by closed action sublevels. The converse uses the action
balance along smooth starts and a right derivative at zero. -/

noncomputable section

set_option autoImplicit false

open Set Filter
open scoped ENNReal Topology

namespace T3SparseGeneratorDefect

variable {H X : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] {ν : ℝ}

theorem closed_of_action_majorant {Y : Type*} [TopologicalSpace Y]
    {R : Set Y} {A U : Y → ℝ}
    (hcap : ∀ n : ℕ, IsClosed {a | a ∈ R ∧ A a ≤ (n : ℝ)})
    (hu : Continuous U) (hbound : ∀ a ∈ R, A a ≤ U a) : IsClosed R := by
  have heq : R = ⋂ n : ℕ,
      ({a | a ∈ R ∧ A a ≤ (n : ℝ)} ∪ {a | (n : ℝ) ≤ U a}) := by
    ext a
    rw [mem_iInter]
    constructor
    · intro ha n
      rcases le_total (U a) (n : ℝ) with h | h
      · exact Or.inl ⟨ha, (hbound a ha).trans h⟩
      · exact Or.inr h
    · intro h
      obtain ⟨n, hn⟩ := exists_nat_gt (U a)
      rcases h n with hgood | hbad
      · exact hgood.1
      · exact (hn.not_ge hbad).elim
  rw [heq]
  exact isClosed_iInter fun n => (hcap n).union (isClosed_le continuous_const hu)

/-- The extra regular-domain facts used to recover an exact potential.
No assertion about a singular trajectory is required. -/
structure Recovery (D : Model H X ν) : Prop where
  action_zero : D.action 0 = 0
  action_C1 : ContDiffOn ℝ 1 D.action D.regular
  smooth_start : ∀ x : X, D.embed x ∈ D.regular →
    ∃ p : Orbit D (D.embed x),
      HasDerivWithinAt p.path (D.F x) (Ici 0) 0 ∧
      HasDerivWithinAt p.paid (D.q x) (Ici 0) 0 ∧
      ∀ t ∈ Ici (0 : ℝ), D.action (p.path t) = D.action (D.embed x) - p.paid t

namespace Model

variable (D : Model H X ν)

theorem action_slope (B : Recovery D) (hA : ContDiff ℝ 1 D.action)
    {x : X} (hx : D.embed x ∈ D.regular) :
    fderiv ℝ D.action (D.embed x) (D.F x) = -D.q x := by
  obtain ⟨p, hp, hq, hbalance⟩ := B.smooth_start x hx
  have hchain : HasDerivWithinAt (D.action ∘ p.path)
      (fderiv ℝ D.action (D.embed x) (D.F x)) (Ici 0) 0 :=
    (hA.differentiable one_ne_zero (D.embed x)).hasFDerivAt.comp_hasDerivWithinAt_of_eq
      0 hp p.start.symm
  have hdrop : HasDerivWithinAt (D.action ∘ p.path) (-D.q x) (Ici 0) 0 :=
    (hq.const_sub (D.action (D.embed x))).congr_of_mem hbalance (mem_Ici.mpr le_rfl)
  exact (hchain.derivWithin (uniqueDiffWithinAt_Ici 0)).symm.trans
    (hdrop.derivWithin (uniqueDiffWithinAt_Ici 0))

variable [TopologicalSpace X]

theorem global_of_coercive (G : Geometry D) (P : Forward D)
    {V : Potential H} {c : ℝ} (hc : 0 < c) (hV : D.Coercive V c) :
    D.Global := by
  let U : H → ℝ := fun a => V.val (D.J a) / (64 * c)
  have hu : Continuous U := (V.property.1.continuous.comp D.J.continuous).div_const _
  have hbound : ∀ a ∈ D.regular, D.action a ≤ U a := by
    intro a ha
    obtain ⟨p⟩ := P.orbits a ha
    change D.action a ≤ V.val (D.J a) / (64 * c)
    apply (le_div_iff₀ (show 0 < 64 * c by positivity)).mpr
    rw [mul_comm]
    exact D.action_majorant G hV p
  have hclosed := closed_of_action_majorant P.caps hu hbound
  have hclopen : IsClopen D.regular := ⟨hclosed, G.regular_open⟩
  letI : PreconnectedSpace H := ⟨(convex_univ : Convex ℝ (univ : Set H)).isPreconnected⟩
  exact hclopen.eq_univ ⟨0, P.zero_regular⟩

theorem exact_of_global (G : Geometry D) (B : Recovery D) (h : D.Global) :
    CX_T3_SPARSE_GENERATOR D := by
  have hA := B.action_C1
  unfold Global at h
  rw [h, contDiffOn_univ] at hA
  refine ⟨⟨D.action, hA, B.action_zero⟩, ?_⟩
  intro b
  exact D.action_slope B hA (G.probe_regular b.val b.property)

end Model

end T3SparseGeneratorDefect

end
