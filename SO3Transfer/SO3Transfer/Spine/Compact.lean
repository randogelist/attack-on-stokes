import SO3Transfer.Spine.Rotation

/-!
# The real rotation group and its rational translations

Over the real numbers the star operation on matrices is transpose. The
determinant-one unitary subgroup is therefore the ordinary rotation group.
-/

namespace SO3Transfer

set_option autoImplicit false

noncomputable section

abbrev Rot := Matrix.specialUnitaryGroup Axis ℝ

private theorem rotVal_continuous :
    Continuous (fun g : Rot => (g.val : Matrix Axis Axis ℝ)) :=
  continuous_subtype_val

scoped instance rotTop : IsTopologicalGroup Rot where
  continuous_mul := by
    refine Topology.IsInducing.subtypeVal.continuous_iff.mpr ?_
    exact (rotVal_continuous.comp continuous_fst).mul (rotVal_continuous.comp continuous_snd)
  continuous_inv := by
    refine Topology.IsInducing.subtypeVal.continuous_iff.mpr ?_
    exact rotVal_continuous.star

private theorem rotSet_closed :
    IsClosed {A : Matrix Axis Axis ℝ | A ∈ Matrix.specialUnitaryGroup Axis ℝ} := by
  have h₁ : Continuous (fun A : Matrix Axis Axis ℝ => A * star A) :=
    continuous_id.mul continuous_star
  have h₂ : Continuous (fun A : Matrix Axis Axis ℝ => A.det) :=
    continuous_id.matrix_det
  simp only [Matrix.mem_specialUnitaryGroup_iff, Matrix.mem_unitaryGroup_iff]
  change IsClosed ({A : Matrix Axis Axis ℝ | A * star A = 1} ∩
    {A : Matrix Axis Axis ℝ | A.det = 1})
  exact (isClosed_eq h₁ continuous_const).inter (isClosed_eq h₂ continuous_const)

private theorem rotSet_compact :
    IsCompact {A : Matrix Axis Axis ℝ | A ∈ Matrix.specialUnitaryGroup Axis ℝ} := by
  have hc : IsCompact ((Metric.closedBall (0 : ℝ) 1).matrix : Set (Matrix Axis Axis ℝ)) :=
    (isCompact_closedBall (0 : ℝ) 1).matrix
  refine hc.of_isClosed_subset rotSet_closed ?_
  intro A hA i j
  change A ∈ Matrix.specialUnitaryGroup Axis ℝ at hA
  change A i j ∈ Metric.closedBall (0 : ℝ) 1
  rw [Metric.mem_closedBall, dist_zero_right]
  exact entry_norm_bound_of_unitary (Matrix.mem_specialUnitaryGroup_iff.mp hA).1 i j

scoped instance rotCompact : CompactSpace Rot :=
  isCompact_iff_compactSpace.mp rotSet_compact

def coords (g : Rot) (i j : Axis) : ℂ := (g.val i j : ℂ)

theorem coords_continuous (i j : Axis) : Continuous (fun g : Rot => coords g i j) :=
  Complex.continuous_ofReal.comp (rotVal_continuous.matrix_elem i j)

theorem coords_injective : Function.Injective coords := by
  intro g h heq
  apply Subtype.ext
  apply Matrix.ext
  intro i j
  exact Complex.ofReal_injective (congrFun (congrFun heq i) j)

theorem coords_star (g : Rot) (i j : Axis) : star (coords g i j) = coords g i j :=
  Complex.conj_ofReal (g.val i j)

structure RationalRotation where
  g : Rot
  q : Axis → Axis → ℚ
  rational : ∀ i j, coords g i j = (q i j : ℂ)

theorem RationalRotation.translate (u : RationalRotation) (g : Rot) :
    coords (u.g * g) = fun i j => ∑ k, (u.q i k : ℂ) * coords g k j := by
  funext i j
  change (((u.g.val * g.val) i j : ℝ) : ℂ) = _
  rw [Matrix.mul_apply, Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [Complex.ofReal_mul]
  change coords u.g i k * coords g k j = _
  rw [u.rational]

end

end SO3Transfer
