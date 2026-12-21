import Lib.General.NumberTheory.ClassNumberBound

-- Module overview moved to GRH/Guide/Lib.General.md under Lib.General.Algebra.SumOverUnits.

lemma sum_eq_add_sum_units {N} [Fact N.Prime] {V} [AddCommMonoid V] (f : ZMod N → V) : ∑ c, f c =
  f 0 +
  ∑ c : _ˣ, f c.1 := by simp [Fintype.sum_eq_add_sum_subtype_ne f 0, ← unitsEquivNeZero.sum_comp]
