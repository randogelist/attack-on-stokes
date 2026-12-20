import FRONTIER_PRIME.SplittingCriterion.RationalStructure
import FRONTIER_PRIME.DegreeFactorization.RootFields
import FRONTIER_PRIME.DegreeFactorization.RootDegree
import FRONTIER_PRIME.DegreeFactorization.Ambient

/-! An upper bound for the degree of the joint splitting field.
For overlapping moduli the relative minimal polynomial can be a proper
factor of the cyclotomic polynomial. Divisibility suffices for the bound. -/

namespace FrontierPrime.DB
set_option autoImplicit false

private theorem relative_le {L : Type} [Field L] [NumberField L]
    (B : IntermediateField ℚ L) {n : ℕ} (hn : 0 < n) (z : L)
    (hz : IsPrimitiveRoot z n) :
    Module.finrank B (IntermediateField.adjoin B ({z} : Set L)) ≤ n.totient := by
  have hcycl : Polynomial.aeval z (Polynomial.cyclotomic n B) = 0 := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, Polynomial.map_cyclotomic,
      ← Polynomial.IsRoot.def]
    exact (Polynomial.isRoot_cyclotomic_iff_charZero hn).mpr hz
  have hint : IsIntegral B z :=
    ⟨Polynomial.cyclotomic n B, Polynomial.cyclotomic.monic n B, hcycl⟩
  rw [IntermediateField.adjoin.finrank hint]
  calc
    _ ≤ (Polynomial.cyclotomic n B).natDegree :=
      Polynomial.natDegree_le_of_dvd (minpoly.dvd B z hcycl)
        (Polynomial.cyclotomic.monic n B).ne_zero
    _ = n.totient := Polynomial.natDegree_cyclotomic n B

private theorem restrict_rank {F L : Type} [Field F] [Field L] [Algebra F L]
    (B : IntermediateField F L) (T : IntermediateField B L) :
    Module.finrank F (T.restrictScalars F) =
      Module.finrank F B * Module.finrank B T :=
  (Module.finrank_mul_finrank F B T).symm

private theorem rank_in_ambient (L : Type) [Field L] [NumberField L]
    {m n : ℕ} {A : Algebra ℚ L}
    (sf : @Polynomial.IsSplittingField ℚ L _ _ A (kummerPolynomial m n))
    (hm : 0 < m) (hn : 0 < n) :
    ES.degreeK m n ≤ ES.degreeK m 1 * n.totient := by
  rw [Subsingleton.elim A (fieldRatAlgebra L)] at sf
  clear A
  letI : Polynomial.IsSplittingField ℚ L (kummerPolynomial m n) := sf
  obtain ⟨ha, hu⟩ := SC.factors_split (K := L) hm hn
  obtain ⟨z, hz⟩ := DF.unit_binomial_primitive hn hu
  have hb := DF.kummer_splits_of_factors ha (DF.unit_binomial_of_dvd hn (one_dvd n) hu)
  have hj := DF.kummer_splits_of_factors ha hu
  let B := IntermediateField.adjoin ℚ ((kummerPolynomial m 1).rootSet L : Set L)
  let T := IntermediateField.adjoin B ({z} : Set L)
  have hbase : Module.finrank ℚ B = ES.degreeK m 1 := DF.root_degree m 1 hb
  have ht : Module.finrank B T ≤ n.totient := relative_le B hn z hz
  calc
    ES.degreeK m n = Module.finrank ℚ
        (IntermediateField.adjoin ℚ ((kummerPolynomial m n).rootSet L : Set L)) :=
      (DF.root_degree m n hj).symm
    _ = Module.finrank ℚ (T.restrictScalars ℚ) :=
      congrArg (fun U : IntermediateField ℚ L => Module.finrank ℚ U)
        (DF.adjoin_joint hm hn z hz)
    _ = Module.finrank ℚ B * Module.finrank B T := restrict_rank B T
    _ ≤ ES.degreeK m 1 * n.totient := Nat.mul_le_mul hbase.le ht

theorem degree_le {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    ES.degreeK m n ≤ m * (m * n) := by
  have hb : ES.degreeK m 1 ≤ m * m :=
    (SC.base_degree hm).2.trans (Nat.mul_le_mul_left m (Nat.totient_le m))
  calc
    _ ≤ ES.degreeK m 1 * n.totient :=
      rank_in_ambient (ES.KField m n)
        (Polynomial.IsSplittingField.splittingField (kummerPolynomial m n)) hm hn
    _ ≤ (m * m) * n := Nat.mul_le_mul hb (Nat.totient_le n)
    _ = m * (m * n) := Nat.mul_assoc m m n

end FrontierPrime.DB
