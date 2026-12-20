import FRONTIER_WITNESS.Spine.PrimesCore

/-! Arithmetic certificates for nodes 0 through 3.
The Lucas factors are listed with multiplicity as prime/exponent pairs.
Each binary sweep is split into eight independent 64-multiplier checks. -/

namespace FrontierWitness.PrimeCertificate

set_option maxRecDepth 8192

private theorem sweep00 : scan 1125903098073601 9 0 = true := by
  apply scan512 <;> decide +kernel

theorem node00 : Verified 1125903098073601 := by
  refine verify 1125903098073601 19 9 2199029488425
    [(2,9), (3,2), (5,2), (7,2), (11,2), (1648417,1)]
    (by decide) (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) ?_ (by decide) (by decide) (by decide +kernel) sweep00
  simp only [tests]
  exact ⟨by norm_num, by decide +kernel,
         by norm_num, by decide +kernel,
         by norm_num, by decide +kernel,
         by norm_num, by decide +kernel,
         by norm_num, by decide +kernel,
         by norm_num, by decide +kernel,
         trivial⟩

private theorem sweep01 : scan 1175750297568001 9 0 = true := by
  apply scan512 <;> decide +kernel

theorem node01 : Verified 1175750297568001 := by
  refine verify 1175750297568001 19 8 4592774599875
    [(2,8), (3,2), (5,3), (7,2), (11,2), (43,1), (67,1), (239,1)]
    (by decide) (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) ?_ (by decide) (by decide) (by decide +kernel) sweep01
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

private theorem sweep02 : scan 1227803995756801 9 0 = true := by
  apply scan512 <;> decide +kernel

theorem node02 : Verified 1227803995756801 := by
  refine verify 1227803995756801 23 8 4796109358425
    [(2,8), (3,2), (5,2), (7,2), (11,2), (29,1), (123973,1)]
    (by decide) (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) ?_ (by decide) (by decide) (by decide +kernel) sweep02
  simp only [tests]
  exact ⟨by norm_num, by decide +kernel,
         by norm_num, by decide +kernel,
         by norm_num, by decide +kernel,
         by norm_num, by decide +kernel,
         by norm_num, by decide +kernel,
         by norm_num, by decide +kernel,
         by norm_num, by decide +kernel,
         trivial⟩

private theorem sweep03 : scan 1282162206124801 9 0 = true := by
  apply scan512 <;> decide +kernel

theorem node03 : Verified 1282162206124801 := by
  refine verify 1282162206124801 19 8 5008446117675
    [(2,8), (3,2), (5,2), (7,3), (11,2), (13,1), (41257,1)]
    (by decide) (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) ?_ (by decide) (by decide) (by decide +kernel) sweep03
  simp only [tests]
  exact ⟨by norm_num, by decide +kernel,
         by norm_num, by decide +kernel,
         by norm_num, by decide +kernel,
         by norm_num, by decide +kernel,
         by norm_num, by decide +kernel,
         by norm_num, by decide +kernel,
         by norm_num, by decide +kernel,
         trivial⟩

end FrontierWitness.PrimeCertificate
