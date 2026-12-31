import CollatzMonks.R4.Spine.Barrier

namespace CollatzMonks.R4

theorem power_of_sparse (hs : Sparse) : CX_ARITH_POWER :=
  power_of_collatz (of_sparse hs)

theorem main (hne : R3.Nonvanishing) (hr : Relaxed) : Collatz :=
  of_sparse (sparse_of_relaxed hne hr)

theorem power_iff (hne : R3.Nonvanishing) : CX_ARITH_POWER ↔ Collatz :=
  ⟨fun hp => main hne (relax hp), power_of_collatz⟩

theorem of_growth (hg : ¬ SmallBasin) (hp : CX_ARITH_POWER) : Collatz := by
  by_contra h
  exact hg (small_of_failure hp h)

#print axioms CollatzMonks.R4.of_growth
#print axioms CollatzMonks.R4.failure_growth
#print axioms CollatzMonks.R4.sparse_iff
#print axioms CollatzMonks.R4.power_of_sparse
#print axioms CollatzMonks.R4.main
#print axioms CollatzMonks.R4.power_iff

end CollatzMonks.R4
