import Mathlib

/-!
The one explicit completeness input is sequential completeness of the reals.
The bracket construction uses only order, field operations and geometric decay.
-/
noncomputable section
namespace AHVRReal
open Filter Set ProbabilityTheory MeasureTheory
open scoped Topology

def CX_COMPLETENESS_R : Prop :=
  ∀ u : ℕ → ℝ, CauchySeq u → ∃ a : ℝ, Tendsto u atTop (𝓝 a)

private def step (S : Set ℝ) (p : ℝ × ℝ) : ℝ × ℝ := by
  classical
  exact if (p.1 + p.2) / 2 ∈ upperBounds S
    then (p.1, (p.1 + p.2) / 2)
    else ((p.1 + p.2) / 2, p.2)

private def bracket (S : Set ℝ) (x b : ℝ) : ℕ → ℝ × ℝ
  | 0 => (x,b)
  | n+1 => step S (bracket S x b n)

def lower (S : Set ℝ) (x b : ℝ) (n : ℕ) : ℝ := (bracket S x b n).1

private theorem bounds {S : Set ℝ} {x b : ℝ} (hx : x ∈ S) (hb : b ∈ upperBounds S)
    (n : ℕ) :
    (bracket S x b n).2 ∈ upperBounds S ∧
    (∀ y ∈ upperBounds S, (bracket S x b n).1 ≤ y) ∧
    (bracket S x b n).2 - (bracket S x b n).1 = (b-x) * (1/2:ℝ)^n := by
  classical
  induction n with
  | zero =>
    refine ⟨hb, fun _ hy => hy hx, ?_⟩
    change b - x = (b-x) * (1/2:ℝ)^0
    ring
  | succ n ih =>
    rw [bracket, pow_succ, ← mul_assoc, ← ih.2.2]
    unfold step
    split
    · rename_i h
      exact ⟨h, ih.2.1, by (try dsimp only); ring⟩
    · rename_i h
      refine ⟨ih.1, ?_, by (try dsimp only); ring⟩
      intro y hy
      apply le_of_not_gt
      intro hlt
      apply h
      intro z hz
      exact le_trans (hy hz) hlt.le

private theorem widths {S : Set ℝ} {x b : ℝ} (hx : x ∈ S) (hb : b ∈ upperBounds S) :
    Tendsto (fun n => (bracket S x b n).2 - (bracket S x b n).1) atTop (𝓝 0) := by
  have he := funext (fun n => (bounds hx hb n).2.2)
  rw [he]
  simpa only [mul_zero] using
    (tendsto_pow_atTop_nhds_zero_of_lt_one
      (show (0:ℝ) ≤ 1 / 2 by norm_num) (by norm_num)).const_mul (b-x)

theorem lower_cauchy {S : Set ℝ} {x b : ℝ} (hx : x ∈ S) (hb : b ∈ upperBounds S) :
    CauchySeq (lower S x b) := by
  apply Metric.cauchySeq_iff.mpr
  intro ε hε
  obtain ⟨N, hN⟩ := eventually_atTop.1 ((widths hx hb).eventually (gt_mem_nhds hε))
  refine ⟨N, ?_⟩
  intro m hm n hn
  rw [Real.dist_eq, abs_lt]
  unfold lower
  have hmn := (bounds hx hb m).2.1 _ (bounds hx hb n).1
  have hnm := (bounds hx hb n).2.1 _ (bounds hx hb m).1
  have hm' : (bracket S x b m).2 - (bracket S x b m).1 < ε := hN m hm
  have hn' : (bracket S x b n).2 - (bracket S x b n).1 < ε := hN n hn
  constructor <;> linarith

theorem limit_isLUB {S : Set ℝ} {x b a : ℝ} (hx : x ∈ S) (hb : b ∈ upperBounds S)
    (hl : Tendsto (lower S x b) atTop (𝓝 a)) : IsLUB S a := by
  unfold lower at hl
  have hu : Tendsto (fun n => (bracket S x b n).2) atTop (𝓝 a) := by
    simpa only [sub_add_cancel, zero_add] using (widths hx hb).add hl
  constructor
  · intro y hy
    exact ge_of_tendsto hu (Eventually.of_forall fun n => (bounds hx hb n).1 hy)
  · intro y hy
    exact le_of_tendsto hl (Eventually.of_forall fun n => (bounds hx hb n).2.1 y hy)

/-- The bad exponents of the Laplace transform, with a prescribed lower floor. -/
def bad (μ : Measure ℝ) (β : ℝ) : Set ℝ :=
  insert β ((integrableExpSet (fun v : ℝ => -|v|) μ)ᶜ)

def witness (μ : Measure ℝ) (β : ℝ) : ℕ → ℝ :=
  lower (bad μ β) β (2 + β)

theorem witness_cauchy {μ : Measure ℝ} {β : ℝ}
    (hu : 2 + β ∈ upperBounds (bad μ β)) : CauchySeq (witness μ β) :=
  lower_cauchy (show β ∈ bad μ β from Or.inl rfl) hu

def CutLimits : Prop :=
  ∀ (μ : Measure ℝ) (β : ℝ), 0 < β → 2 + β ∈ upperBounds (bad μ β) →
    ∃ a : ℝ, Tendsto (witness μ β) atTop (𝓝 a)

theorem cutLUB (cuts : CutLimits) (μ : Measure ℝ) (β : ℝ) (hβ : 0 < β)
    (hu : 2 + β ∈ upperBounds (bad μ β)) : ∃ a, IsLUB (bad μ β) a := by
  obtain ⟨a, ha⟩ := cuts μ β hβ hu
  exact ⟨a, limit_isLUB (show β ∈ bad μ β from Or.inl rfl) hu ha⟩

end AHVRReal
end
