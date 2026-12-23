import FRONTIER10B.Spine.C01
import FRONTIER10B.Spine.C02
import FRONTIER10B.Spine.C03
import FRONTIER10B.Spine.C04
import FRONTIER10B.Spine.C05
import FRONTIER10B.Spine.C06
import FRONTIER10B.Spine.C07
import FRONTIER10B.Spine.C08
import FRONTIER10B.Spine.C09
import FRONTIER10B.Spine.Prefix
import FRONTIER10B.Spine.C10Mesh
import FRONTIER10B.Spine.C10Witnesses

/-! FRONTIER10B. The root keeps the prescribed registry and its zeta anchor.
All witnesses, coefficient estimates and providers are explicitly quantified. -/
set_option autoImplicit false
namespace FRONTIER10B

open URHConditional URHConditional.Registry URHConditional.StageOne TheEndOfRH
open C10

variable {F : RHFamilyData}

theorem row_iff (u : Row) (hs : Size u) :
    Cofinal u ↔ AllFits u ∧ UnboundedFits u ∧
      ∀ n : ℕ, u.cutoff ≤ n → FiniteFit u.code n := by
  constructor
  · intro h
    exact ⟨(cofinal_iff_all_fits u hs).mp h, (cofinal_iff_unbounded_fits u hs).mp h,
      (cofinal_iff_finite u hs).mp h⟩
  · exact fun h => cofinal_of_unbounded h.2.1

theorem stageOne_of_cofinalFit (P : Providers F) (h : CofinalFit (full P)) :
    StageOne.Goal P := partA_of_cofinalFit h

/-- This uses only the linear coefficient bounds on the selected source.
Each size n uses exactly n bounded pairs of integers, with padding allowed. -/
theorem stageOne_iff_finite (P : Providers F) (hs : ∀ a, Size (source P a)) :
    StageOne.Goal P ↔ ∀ a n, (source P a).cutoff ≤ n →
      FiniteFit (source P a).code n := by
  rw [stage_one_iff P hs]
  constructor
  · intro h a
    exact (cofinal_iff_finite (source P a) (hs a)).mp (cofinal_of_unbounded (h a))
  · intro h a
    exact (cofinal_iff_unbounded_fits (source P a) (hs a)).mp
      ((cofinal_iff_finite (source P a) (hs a)).mpr (h a))

/-- The selected indices are frozen before fitting. Unused indices have
the same padding interpretation as in Registry.full. -/
theorem stageOne_iff_cofinalFit (P : Providers F) (hs : ∀ a, Size (source P a)) :
    StageOne.Goal P ↔ CofinalFit (full P) := by
  refine ⟨?_, stageOne_of_cofinalFit P⟩
  intro h r M
  have hh := (stage_one_iff P hs).mp h
  cases r with
  | zero =>
    obtain ⟨m,hm,_,hp⟩ := hh none M
    exact ⟨m,hm,hp⟩
  | succ r =>
    obtain ⟨m,hm,_,hp⟩ := hh (representative (source P) none r) M
    exact ⟨m,hm,hp⟩

theorem stageOne_iff_of_sizes (P : Providers F) (hs : StageOne.Sizes P) :
    StageOne.Goal P ↔ CofinalFit (full P) :=
  stageOne_iff_cofinalFit P fun a => (source_admissible P hs a).1

/-- A single strict dual obstruction must cover the whole specified mesh. -/
theorem refute_of_separator (P : Providers F) (hs : ∀ a, Size (source P a))
    (a : Option (Registry.family F).Object) {n : ℕ}
    (hn : (source P a).cutoff ≤ n) (y : Fin n → ℚ)
    (hy : Separates (source P a).code n 2 (dictionary (source P a).code n) y) :
    ¬ StageOne.Goal P := by
  intro h
  exact not_cofinal_of_separator (source P a) (hs a) hn y hy
    (cofinal_of_unbounded ((stage_one_iff P hs).mp h a))

end FRONTIER10B
