import FRONTIER_WITNESS.Spine.PrimesCore

/-! Arithmetic certificates for nodes 8 through 11.
The Lucas factors are listed with multiplicity as prime/exponent pairs.
Each binary sweep is split into eight independent 64-multiplier checks. -/

namespace FrontierWitness.PrimeCertificate

set_option maxRecDepth 8192

private theorem sweep08 : scan 1592266285209601 9 0 = true := by
  apply scan512 <;> decide +kernel

theorem node08 : Verified 1592266285209601 := by
  refine verify 1592266285209601 31 11 777473772075
    [(2,11), (3,2), (5,2), (7,2), (11,2), (13,1), (127,1), (353,1)]
    (by decide) (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) ?_ (by decide) (by decide) (by decide +kernel) sweep08
  simp only [tests]
  exact ⟨by norm_num, by decide +kernel,
         by norm_num, by decide +kernel,
         by norm_num, by decide +kernel,
         by norm_num, by decide +kernel,
         by norm_num, by decide +kernel,
         by norm_num, by decide +kernel,
         by norm_num, by decide +kernel,
         by norm_num, by decide +kernel,
         trivial⟩

private theorem sweep09 : scan 1662762569529601 9 0 = true := by
  apply scan512 <;> decide +kernel

theorem node09 : Verified 1662762569529601 := by
  refine verify 1662762569529601 31 8 6495166287225
    [(2,8), (3,2), (5,2), (7,2), (11,2), (79,1), (61631,1)]
    (by decide) (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) ?_ (by decide) (by decide) (by decide +kernel) sweep09
  simp only [tests]
  exact ⟨by norm_num, by decide +kernel,
         by norm_num, by decide +kernel,
         by norm_num, by decide +kernel,
         by norm_num, by decide +kernel,
         by norm_num, by decide +kernel,
         by norm_num, by decide +kernel,
         by norm_num, by decide +kernel,
         trivial⟩

private theorem sweep10 : scan 1736377185312001 9 0 = true := by
  apply scan512 <;> decide +kernel

theorem node10 : Verified 1736377185312001 := by
  refine verify 1736377185312001 13 8 6782723380125
    [(2,8), (3,2), (5,3), (7,2), (11,2), (1016881,1)]
    (by decide) (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) ?_ (by decide) (by decide) (by decide +kernel) sweep10
  simp only [tests]
  exact ⟨by norm_num, by decide +kernel,
         by norm_num, by decide +kernel,
         by norm_num, by decide +kernel,
         by norm_num, by decide +kernel,
         by norm_num, by decide +kernel,
         by norm_num, by decide +kernel,
         trivial⟩

private theorem sweep11 : scan 1813255615987201 9 0 = true := by
  apply scan512 <;> decide +kernel

theorem node11 : Verified 1813255615987201 := by
  refine verify 1813255615987201 17 9 3541514874975
    [(2,9), (3,2), (5,2), (7,2), (11,2), (2654759,1)]
    (by decide) (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) ?_ (by decide) (by decide) (by decide +kernel) sweep11
  simp only [tests]
  exact ⟨by norm_num, by decide +kernel,
         by norm_num, by decide +kernel,
         by norm_num, by decide +kernel,
         by norm_num, by decide +kernel,
         by norm_num, by decide +kernel,
         by norm_num, by decide +kernel,
         trivial⟩

end FrontierWitness.PrimeCertificate
