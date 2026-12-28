import Ramanujanse.T3SparseGeneratorDefect.Spine.Closure

/-! The dichotomy and the stronger, individual-probe obstruction. -/

noncomputable section

set_option autoImplicit false

open Set Filter
open scoped ENNReal Topology

namespace T3SparseGeneratorDefect

variable {H X : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] {ν : ℝ}
variable [TopologicalSpace X]

theorem T3_SPARSE_GENERATOR_IFF (D : Model H X ν) (G : Geometry D)
    (P : Forward D) (B : Recovery D) :
    CX_T3_SPARSE_GENERATOR D ↔ D.Global := by
  constructor
  · rintro ⟨V, hV⟩
    exact D.global_of_coercive G P zero_lt_one (D.exact_coercive hV)
  · exact D.exact_of_global G B

theorem T3_SPARSE_DEFECT_LT_ONE (D : Model H X ν) (G : Geometry D)
    (P : Forward D) (h : D.defect < 1) : D.Global := by
  obtain ⟨V, c, hc, hV⟩ := D.coercive_of_defect_lt_one h
  exact D.global_of_coercive G P hc hV

/-- This conclusion uses only the forward analytical hypotheses. -/
structure Obstruction (D : Model H X ν) : Prop where
  no_generator : ¬ CX_T3_SPARSE_GENERATOR D
  value : D.defect = 1
  every_row : ∀ V : Potential H, 1 ≤ D.rowLoss V
  bad_probe : ∀ V : Potential H, ∀ c : ℝ, 0 < c → ∃ b : D.seeds,
    -c * D.q (D.dilate b.val) < D.slope V (D.dilate b.val)

theorem T3_SPARSE_OBSTRUCTION (D : Model H X ν) (G : Geometry D)
    (P : Forward D) (h : ¬ D.Global) : Obstruction D := by
  have hn : ∀ V : Potential H, ∀ c : ℝ, 0 < c → ¬ D.Coercive V c :=
    fun _ _ hc hV => h (D.global_of_coercive G P hc hV)
  have hrows : ∀ V : Potential H, 1 ≤ D.rowLoss V := by
    intro V
    apply le_of_not_gt
    intro hlt
    obtain ⟨c, hc, hV⟩ := D.coercive_of_row_lt_one hlt
    exact hn V c hc hV
  refine ⟨?_, D.defect_one_of_rows hrows, hrows, ?_⟩
  · rintro ⟨V, hV⟩
    exact hn V 1 zero_lt_one (D.exact_coercive hV)
  · intro V c hc
    by_contra hnone
    apply hn V c hc
    intro b
    exact le_of_not_gt (fun hbad => hnone ⟨b, hbad⟩)

/-- The general form allows the standalone source to consume a separately
supplied obstruction theorem. The project main file uses the native theorem. -/
theorem T3_OBSTRUCTION_TRANSFER (D : Model H X ν) (G : Geometry D)
    (P : Forward D) {S N : Prop} (realize : D.Global → N)
    (hexclude : S → ¬ N) (hs : S) : Obstruction D :=
  T3_SPARSE_OBSTRUCTION D G P (fun h => hexclude hs (realize h))

theorem T3_SPARSE_DEFECT_DICHOTOMY (D : Model H X ν) (G : Geometry D)
    (P : Forward D) (B : Recovery D) :
    (D.defect = 0 ↔ D.Global) ∧ (D.defect = 1 ↔ ¬ D.Global) ∧
      (D.defect = 0 ∨ D.defect = 1) := by
  have hz : D.Global → D.defect = 0 :=
    fun h => D.defect_of_exact (D.exact_of_global G B h)
  have ho : ¬ D.Global → D.defect = 1 :=
    fun h => (T3_SPARSE_OBSTRUCTION D G P h).value
  refine ⟨⟨?_, hz⟩, ⟨?_, ho⟩, ?_⟩
  · intro h
    apply T3_SPARSE_DEFECT_LT_ONE D G P
    rw [h]
    exact zero_lt_one
  · intro h hg
    exact zero_ne_one ((hz hg).symm.trans h)
  · by_cases hg : D.Global
    · exact Or.inl (hz hg)
    · exact Or.inr (ho hg)

/-- The infimum is attained on both branches of the dichotomy. -/
theorem T3_SPARSE_DEFECT_ATTAINED (D : Model H X ν) (G : Geometry D)
    (P : Forward D) (B : Recovery D) :
    ∃ V : Potential H, D.rowLoss V = D.defect := by
  by_cases hg : D.Global
  · obtain ⟨V, hV⟩ := D.exact_of_global G B hg
    exact ⟨V, (D.exact_row_zero hV).trans (D.defect_of_exact ⟨V, hV⟩).symm⟩
  · have h := T3_SPARSE_OBSTRUCTION D G P hg
    refine ⟨zeroPotential, le_antisymm ?_ (D.defect_le_row _)⟩
    rw [h.value]
    unfold Model.rowLoss
    exact iSup_le fun b => by simp [Model.error, D.zero_slope]

end T3SparseGeneratorDefect

end
