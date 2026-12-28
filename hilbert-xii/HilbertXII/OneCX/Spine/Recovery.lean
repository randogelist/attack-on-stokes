import HilbertXII.OneCX.Spine.LogComparison
import HilbertXII.OneCX.Spine.Primitive

/-! BX84. The finite arithmetic presentation is an input. An inertia ratio
determines each lifted unit uniquely. A spanning list for the faithful
class representation then provides the linear tests in BX85. -/

noncomputable section
namespace HilbertXII.RayIdentification

open Filter
open scoped Topology

variable {n ν : ℕ} {K M Ω : Type*} [Field K] [Field M] [Field Ω] [Algebra K M]

/-- The arithmetic data for (137). The rows are integral after clearing
denominators. The ambient field contains the algebraic units and a copy
of the tagged field. The power rule is fixed for all candidates. -/
structure InertiaRows (T : LogComparison n) (M Ω : Type*) [Field M] [Field Ω]
    (ν : ℕ) where
  embed : M →+* Ω
  complexPlace : Ω →+* ℂ
  beta : Fin n → Ωˣ
  lift_beta : ∀ i, complexPlace (beta i : Ω) = (T.units i : ℂ)
  powers : MvPolynomial (Fin n) ℚ → Fin ν → Fin n → ℤ
  inertia : Ω ≃+* Ω

variable {T : LogComparison n} (R : InertiaRows T M Ω ν)

def InertiaRows.entry (Q : MvPolynomial (Fin n) ℚ) (i : Fin ν) : Ω :=
  ∏ j : Fin n, (R.beta j : Ω) ^ R.powers Q i j

def InertiaRows.ratio (Q : MvPolynomial (Fin n) ℚ) (i : Fin ν) : Ω :=
  R.entry Q i / R.inertia (R.entry Q i)

def InertiaRows.Lifts (Q : MvPolynomial (Fin n) ℚ) (y : Fin ν → Mˣ) : Prop :=
  ∀ i, R.embed (y i : M) = R.ratio Q i

theorem InertiaRows.lift_unique {Q : MvPolynomial (Fin n) ℚ} {y z : Fin ν → Mˣ}
    (hy : R.Lifts Q y) (hz : R.Lifts Q z) : y = z := by
  funext i
  exact Units.ext (R.embed.injective ((hy i).trans (hz i).symm))

theorem InertiaRows.entry_complex (Q : MvPolynomial (Fin n) ℚ) (i : Fin ν) :
    R.complexPlace (R.entry Q i) =
      ∏ j : Fin n, (T.units j : ℂ) ^ R.powers Q i j := by
  simp only [InertiaRows.entry, map_prod, map_zpow₀, R.lift_beta]

/-- Input from the genuine support and inertia computation in (116), (122),
(137). V is coordinatized by Fin ν → ℚ. No primitive or normal element
is part of this interface. -/
structure UnitCoordinates (K : Type*) [Field K] [Algebra K M] (ν : ℕ) where
  cl : Additive Mˣ →+ (Fin ν → ℚ)
  act : (M ≃ₐ[K] M) → (Fin ν → ℚ) →ₗ[ℚ] (Fin ν → ℚ)
  faithful : ∀ σ, σ ≠ 1 → ∃ v, act σ v ≠ v
  compat : ∀ σ (u : Mˣ),
    act σ (cl (Additive.ofMul u)) = cl (Additive.ofMul (unitTransport σ u))

variable (U : UnitCoordinates (M := M) K ν)

def UnitCoordinates.Spans (y : Fin ν → Mˣ) : Prop :=
  Submodule.span ℚ (Set.range (fun i => U.cl (Additive.ofMul (y i)))) = ⊤

theorem UnitCoordinates.separates (y : Fin ν → Mˣ) (hy : U.Spans y) :
    SeparatesUnits K y := by
  apply separatesUnits_of_moved_classes y U.cl
  intro σ hσ
  obtain ⟨v, hv⟩ := U.faithful σ hσ
  by_contra! h
  let L : (Fin ν → ℚ) →ₗ[ℚ] (Fin ν → ℚ) := U.act σ - LinearMap.id
  have hk : Submodule.span ℚ (Set.range (fun i => U.cl (Additive.ofMul (y i)))) ≤
      LinearMap.ker L := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    change U.cl (Additive.ofMul (y i)) ∈ LinearMap.ker L
    apply LinearMap.mem_ker.mpr
    change U.act σ (U.cl (Additive.ofMul (y i))) - U.cl (Additive.ofMul (y i)) = 0
    rw [U.compat, h i, sub_self]
  unfold UnitCoordinates.Spans at hy
  rw [hy] at hk
  have hz : L v = 0 := LinearMap.mem_ker.mp (hk (show v ∈ (⊤ : Submodule ℚ (Fin ν → ℚ)) from trivial))
  exact hv (sub_eq_zero.mp hz)

/-- Existence for one genuine presentation only. Other exact numerical
matches are not assumed to be genuine. -/
def InertiaRows.Presented : Prop :=
  ∃ Q, T.Fits Q ∧ ∃ y, R.Lifts Q y ∧ U.Spans y

/-- A successful comparison suffices without CX, including at an early stage. -/
theorem InertiaRows.recover_at_stop (h : R.Presented U)
    {r z : ℚ} {c : MvPolynomial (Fin n) ℚ → ℚ} (hb : T.Encloses r z c)
    {Q : MvPolynomial (Fin n) ℚ} (hs : T.survivors r z c = {Q}) :
    ∃! y, R.Lifts Q y ∧ SeparatesUnits K y := by
  obtain ⟨Q₀, h₀, y, hy, hv⟩ := h
  have he := (T.stop_sound hb hs).2 Q₀ h₀
  subst Q₀
  exact ⟨y, ⟨hy, U.separates y hv⟩, fun _ hz => R.lift_unique hz.1 hy⟩

/-- At every sufficiently late sample a single fixed rational radius
identifies the joint tensor. The limit is a separate analytic hypothesis. -/
theorem InertiaRows.recover_near (cx : CX_H12_LOG) (h : R.Presented U)
    (x : ℕ → ℝ) (hx : Tendsto x atTop (𝓝 T.Z)) :
    ∃ Q, T.Fits Q ∧ ∃ y, R.Lifts Q y ∧ SeparatesUnits K y ∧
      ∃ δ : ℚ, 0 < δ ∧ ∀ᶠ j in atTop, ∀ P ∈ T.candidates,
        (|logValue T.units P - x j| ≤ (δ : ℝ) ↔ P = Q) := by
  obtain ⟨Q, hQ, y, hy, hv⟩ := h
  obtain ⟨Q', hQ', d, hd, hg⟩ := T.separate cx
  have he : Q = Q' := (T.identify cx).unique hQ hQ'
  subst Q'
  have hd' : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  refine ⟨Q, hQ, y, hy, U.separates y hv, d / 2, by positivity, ?_⟩
  have hb : ∀ᶠ j in atTop, dist (x j) T.Z < (d : ℝ) / 2 :=
    (Metric.tendsto_nhds.mp hx) _ (half_pos hd')
  filter_upwards [hb] with j hj
  rw [Real.dist_eq] at hj
  intro P hp
  have hr : ((d / 2 : ℚ) : ℝ) = (d : ℝ) / 2 := by push_cast <;> rfl
  rw [hr]
  constructor
  · intro hm
    apply hg P hp
    linarith only [hm, hj, abs_sub_le (logValue T.units P) (x j) T.Z]
  · rintro rfl
    rw [hQ.2, abs_sub_comm]
    exact hj.le

end HilbertXII.RayIdentification
end
