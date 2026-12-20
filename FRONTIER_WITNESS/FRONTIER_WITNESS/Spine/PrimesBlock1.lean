import FRONTIER_WITNESS.Spine.PrimesCore

/-! Arithmetic certificates for nodes 4 through 7.
The Lucas factors are listed with multiplicity as prime/exponent pairs.
Each binary sweep is split into eight independent 64-multiplier checks. -/

namespace FrontierWitness.PrimeCertificate

set_option maxRecDepth 8192

private theorem sweep04 : scan 1338930796896001 9 0 = true := by
  apply scan512 <;> decide +kernel

theorem node04 : Verified 1338930796896001 := by
  refine verify 1338930796896001 53 8 5230198425375
    [(2,8), (3,2), (5,3), (7,2), (11,2), (479,1), (1637,1)]
    (by decide) (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) ?_ (by decide) (by decide) (by decide +kernel) sweep04
  simp only [tests]
  exact ⟨by norm_num, by decide +kernel,
         by norm_num, by decide +kernel,
         by norm_num, by decide +kernel,
         by norm_num, by decide +kernel,
         by norm_num, by decide +kernel,
         by norm_num, by decide +kernel,
         by norm_num, by decide +kernel,
         trivial⟩

private theorem sweep05 : scan 1398209489107201 9 0 = true := by
  apply scan512 <;> decide +kernel

theorem node05 : Verified 1398209489107201 := by
  refine verify 1398209489107201 82 8 5461755816825
    [(2,8), (3,3), (5,2), (7,2), (11,2), (1364731,1)]
    (by decide) (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) ?_ (by decide) (by decide) (by decide +kernel) sweep05
  simp only [tests]
  exact ⟨by norm_num, by decide +kernel,
         by norm_num, by decide +kernel,
         by norm_num, by decide +kernel,
         by norm_num, by decide +kernel,
         by norm_num, by decide +kernel,
         by norm_num, by decide +kernel,
         trivial⟩

private theorem sweep06 : scan 1460113030252801 9 0 = true := by
  apply scan512 <;> decide +kernel

theorem node06 : Verified 1460113030252801 := by
  refine verify 1460113030252801 19 8 5703566524425
    [(2,8), (3,2), (5,2), (7,2), (11,2), (53,1), (80669,1)]
    (by decide) (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) ?_ (by decide) (by decide) (by decide +kernel) sweep06
  simp only [tests]
  exact ⟨by norm_num, by decide +kernel,
         by norm_num, by decide +kernel,
         by norm_num, by decide +kernel,
         by norm_num, by decide +kernel,
         by norm_num, by decide +kernel,
         by norm_num, by decide +kernel,
         by norm_num, by decide +kernel,
         trivial⟩

private theorem sweep07 : scan 1524763339545601 9 0 = true := by
  apply scan512 <;> decide +kernel

theorem node07 : Verified 1524763339545601 := by
  refine verify 1524763339545601 19 10 1489026698775
    [(2,10), (3,2), (5,2), (7,2), (11,2), (71,1), (79,1), (199,1)]
    (by decide) (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) ?_ (by decide) (by decide) (by decide +kernel) sweep07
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

end FrontierWitness.PrimeCertificate
