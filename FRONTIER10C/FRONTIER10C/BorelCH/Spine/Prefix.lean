import FRONTIER10C.BorelCH.Spine.Statements

namespace FRONTIER10C.BorelCH

set_option autoImplicit false

variable {I : Type}

/-- Within each input cylinder, equality of the next digit is preserved and reflected. -/
def PrefixIso (e : W I → W I) : Prop :=
  ∀ (x y : W I) (n : ℕ), (∀ k : ℕ, k < n → x k = y k) →
    (e x n = e y n ↔ x n = y n)

theorem prefix_firstDiff {e : W I → W I} (he : PrefixIso e)
    {x y : W I} (hxy : x ≠ y) :
    e x ≠ e y ∧ PiNat.firstDiff (e x) (e y) = PiNat.firstDiff x y := by
  let n := PiNat.firstDiff x y
  have hp : ∀ k : ℕ, k < n → x k = y k := PiNat.mem_cylinder_firstDiff x y
  have hn : e x n ≠ e y n := fun h =>
    PiNat.apply_firstDiff_ne hxy ((he x y n hp).mp h)
  have hne : e x ≠ e y := fun h => hn (congrFun h n)
  refine ⟨hne, le_antisymm ?_ ?_⟩
  · exact le_of_not_gt fun h => hn (PiNat.apply_eq_of_lt_firstDiff h)
  · apply (PiNat.mem_cylinder_iff_le_firstDiff hne n).mp
    intro k hk
    exact (he x y k (fun j hj => hp j (lt_trans hj hk))).mpr (hp k hk)

/-- An isometric image is contained in the jth member for some j.
The order of the two existential quantifiers matches MonochromaticCopy. -/
def CoverCopy {J : Type} [TopologicalSpace I] [DiscreteTopology I]
    (U : J → Set (W I)) : Prop :=
  letI : MetricSpace (W I) := PiNat.metricSpace (E := fun _ : ℕ => I)
  ∃ (e : W I → W I) (j : J), Isometry e ∧ ∀ x, e x ∈ U j

theorem copy_of_prefix {J : Type} [TopologicalSpace I] [DiscreteTopology I]
    {U : J → Set (W I)} {e : W I → W I} {j : J} (he : PrefixIso e)
    (hc : ∀ x, e x ∈ U j) : CoverCopy U := by
  letI : MetricSpace (W I) := PiNat.metricSpace (E := fun _ : ℕ => I)
  have hi : Isometry e := by
    apply isometry_iff_dist_eq.mpr
    intro x y
    by_cases hxy : x = y
    · subst y
      simp
    obtain ⟨hne, hfd⟩ := prefix_firstDiff he hxy
    exact (PiNat.dist_eq_of_ne hne).trans
      ((congrArg (fun k : ℕ => (1 / 2 : ℝ) ^ k) hfd).trans
        (PiNat.dist_eq_of_ne hxy).symm)
  exact ⟨e, j, hi, hc⟩

end FRONTIER10C.BorelCH
