import FRONTIER_WITNESS.Spine.PrimesCore

/-! Arithmetic certificates for nodes 12 through 15.
The Lucas factors are listed with multiplicity as prime/exponent pairs.
Each binary sweep is split into eight independent 64-multiplier checks. -/

namespace FrontierWitness.PrimeCertificate

set_option maxRecDepth 8192

private theorem sweep12 : scan 1893535490246401 9 0 = true := by
  apply scan512 <;> decide +kernel

theorem node12 : Verified 1893535490246401 := by
  refine verify 1893535490246401 38 8 7396623008775
    [(2,8), (3,3), (5,2), (7,2), (11,2), (13,1), (142169,1)]
    (by decide) (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) ?_ (by decide) (by decide) (by decide +kernel) sweep12
  simp only [tests]
  exact ⟨by norm_num, by decide +kernel,
         by norm_num, by decide +kernel,
         by norm_num, by decide +kernel,
         by norm_num, by decide +kernel,
         by norm_num, by decide +kernel,
         by norm_num, by decide +kernel,
         by norm_num, by decide +kernel,
         trivial⟩

private theorem sweep13 : scan 1977368438707201 9 0 = true := by
  apply scan512 <;> decide +kernel

theorem node13 : Verified 1977368438707201 := by
  refine verify 1977368438707201 13 10 1931023865925
    [(2,10), (3,2), (5,2), (7,2), (11,2), (73,1), (79,1), (251,1)]
    (by decide) (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) ?_ (by decide) (by decide) (by decide +kernel) sweep13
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

private theorem sweep14 : scan 2064915995788801 9 0 = true := by
  apply scan512 <;> decide +kernel

theorem node14 : Verified 2064915995788801 := by
  refine verify 2064915995788801 31 9 4033039054275
    [(2,9), (3,3), (5,2), (7,2), (11,2), (223,1), (4519,1)]
    (by decide) (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) ?_ (by decide) (by decide) (by decide +kernel) sweep14
  simp only [tests]
  exact ⟨by norm_num, by decide +kernel,
         by norm_num, by decide +kernel,
         by norm_num, by decide +kernel,
         by norm_num, by decide +kernel,
         by norm_num, by decide +kernel,
         by norm_num, by decide +kernel,
         by norm_num, by decide +kernel,
         trivial⟩

private theorem sweep15 : scan 2156333207212801 9 0 = true := by
  apply scan512 <;> decide +kernel

theorem node15 : Verified 2156333207212801 := by
  refine verify 2156333207212801 19 8 8423176590675
    [(2,8), (3,2), (5,2), (7,2), (11,2), (6314107,1)]
    (by decide) (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) ?_ (by decide) (by decide) (by decide +kernel) sweep15
  simp only [tests]
  exact ⟨by norm_num, by decide +kernel,
         by norm_num, by decide +kernel,
         by norm_num, by decide +kernel,
         by norm_num, by decide +kernel,
         by norm_num, by decide +kernel,
         by norm_num, by decide +kernel,
         trivial⟩

end FrontierWitness.PrimeCertificate
