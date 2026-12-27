import FRONTIER10C.CFNodes

/-! A different real parameter may be assigned to every finite prefix.
The fractional part of that parameter supplies a tail in the closed unit interval. -/

namespace FRONTIER10C.DTA
noncomputable section
open Filter Topology
set_option autoImplicit false

def cfTree (x : CFNode → ℝ) (w : CFNode) : ℝ := cfNodeValue w (x w)

theorem cfTree_stage (x : CFNode → ℝ) (a : CFCode) (n : ℕ) :
    cfTree x (cfNode a n) = cfStage a (Int.fract (x (cfNode a n))) n :=
  cfNodeValue_eq a n _

/-- Uniform in the entire choice of parameters, including rational ones. -/
theorem cfTree_error (x : CFNode → ℝ) (a : CFCode) (n : ℕ) :
    |cfTree x (cfNode a n) - (cfEquiv a).val| ≤ 1 / (Nat.fib (n+1) : ℝ)^2 := by
  rw [cfTree_stage]
  exact cfStage_error a n ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩

theorem cfTree_tendsto (x : CFNode → ℝ) (a : CFCode) :
    Tendsto (fun n => cfTree x (cfNode a n)) atTop (𝓝 (cfEquiv a).val) := by
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero (fun n => dist_nonneg) ?_ cfFib_tendsto
  intro n
  rw [Real.dist_eq]
  exact cfTree_error x a n

theorem cfTree_exact (x : CFNode → ℝ) (y : ℝ) :
    Irrational y ↔
      ∃! a : CFCode, Tendsto (fun n => cfTree x (cfNode a n)) atTop (𝓝 y) := by
  constructor
  · intro hy
    obtain ⟨a, ha⟩ := cfEquiv.surjective (⟨y,hy⟩ : {r : ℝ // Irrational r})
    have he : (cfEquiv a).val = y := congrArg Subtype.val ha
    refine ⟨a, he ▸ cfTree_tendsto x a, ?_⟩
    intro b hb
    exact cfEquiv.injective
      (Subtype.ext ((tendsto_nhds_unique (cfTree_tendsto x b) hb).trans he.symm))
  · rintro ⟨a, ha, _⟩
    have he : (cfEquiv a).val = y := tendsto_nhds_unique (cfTree_tendsto x a) ha
    exact he ▸ (cfEquiv a).property

/-- The set of individual node values is dense, even though no branch
converges to a rational number. -/
theorem cfTree_dense (x : CFNode → ℝ) : DenseRange (cfTree x) := by
  have hc : {y : ℝ | Irrational y} ⊆ closure (Set.range (cfTree x)) := by
    intro y hy
    obtain ⟨a,ha,_⟩ := (cfTree_exact x y).mp hy
    exact mem_closure_of_tendsto ha (Eventually.of_forall fun n => ⟨cfNode a n, rfl⟩)
  intro y
  exact closure_minimal hc isClosed_closure (dense_irrational y)

end
end FRONTIER10C.DTA
