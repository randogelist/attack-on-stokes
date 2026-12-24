import Spine.BondFiniteRoots

namespace IsingMatching

theorem BOND_F_FACTORIZATION (R : ℕ) (v : ℝ) (hv : 0 ≤ v) :
    bondF R v = bondZ R v *
      (((R : ℝ)+1) * bondW R (IsingCriticality.probabilityOfActivity v)-1) := by
  rw [BOND_ACTIVITY_COORDINATE R v hv]
  have hz := ne_of_gt (BOND_PARTITION_POS R v hv)
  unfold bondF
  field_simp
  <;> ring

theorem BOND_F_ZERO_IFF (R : ℕ) (v : ℝ) (hv : 0 ≤ v) :
    bondF R v = 0 ↔
      bondW R (IsingCriticality.probabilityOfActivity v) = 1 / ((R : ℝ)+1) := by
  rw [BOND_F_FACTORIZATION R v hv]
  have hz := ne_of_gt (BOND_PARTITION_POS R v hv)
  have hd : (R : ℝ)+1 ≠ 0 := by positivity
  rw [mul_eq_zero]
  simp only [hz, false_or]
  constructor
  · intro h
    apply (eq_div_iff hd).mpr
    linarith
  · intro h
    have hh := (eq_div_iff hd).mp h
    linarith

end IsingMatching
