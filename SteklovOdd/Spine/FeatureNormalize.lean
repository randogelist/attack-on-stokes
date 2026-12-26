import Spine.FoldComparison
import Spine.FeatureMap
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp

namespace SteklovOdd

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

theorem feature_normalize (X : C(ℝ, E)) {k : ℝ → ℝ} (ha : RepresentsFold (featureA X) k)
    {c : E} {p : ℝ} (hp : 0 < p) (he : featureH X c = p • c)
    (hu : Falling (featureV X c)) (hn : moment (featureV X c) (featureV X c) = p)
    (hu1 : 0 < featureV X c 1) :
    ∃ U : FoldEigen k, U.p = p ∧ U.rate = (featureV X c 1) ^ 2 / 2 := by
  let r := (Real.sqrt p)⁻¹
  let u := r • featureV X c
  have hr : 0 < r := inv_pos.mpr (Real.sqrt_pos.mpr hp)
  have hrp : r ^ 2 * p = 1 := by
    unfold r
    rw [inv_pow, Real.sq_sqrt hp.le, inv_mul_cancel₀ hp.ne']
  have hu' : Falling u := by
    constructor
    · exact fun x hx => mul_nonneg hr.le (hu.1 x hx)
    · exact fun _ hx _ hy hxy => mul_le_mul_of_nonneg_left (hu.2 hx hy hxy) hr.le
  have hnorm : moment u u = 1 := by
    unfold u
    rw [moment_smul_left, map_smul, smul_eq_mul, hn, ← mul_assoc, ← sq, hrp]
  have heig : featureA X u = p • u := by
    unfold u
    rw [map_smul]
    change r • featureV X (featureH X c) = _
    rw [he, map_smul, smul_comm]
  have hsym (w : C(ℝ, ℝ)) : moment u (featureA X w) = p * moment u w := by
    rw [← featureA_symm, heig, moment_smul_left]
  refine ⟨⟨featureA X, u, p, hp, hu', mul_pos hr hu1, hnorm, heig, ha, hsym⟩, rfl, ?_⟩
  change p * (r * featureV X c 1) ^ 2 / 2 = _
  rw [mul_pow, ← mul_assoc, mul_comm p, hrp, one_mul]

end SteklovOdd
