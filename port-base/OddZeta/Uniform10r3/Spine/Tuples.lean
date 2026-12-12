import OddZeta.Uniform10r3.Spine.Reflections

/-! Endpoint multisets for Pearson transport. Repeated and zero endpoints are allowed. -/
noncomputable section
namespace UniformOddZeta

def tupleDen (v : Multiset ℕ) : Poly := (v.map DPoly).prod

def tupleA (r m : ℕ) (v : Multiset ℕ) : Poly :=
  (Polynomial.X + Polynomial.C ((m : ℝ) + 1)) ^ r *
    (v.map (fun b : ℕ => Polynomial.X - Polynomial.C (b : ℝ))).prod

theorem tupleDen_cons (b : ℕ) (v : Multiset ℕ) :
    tupleDen (b ::ₘ v) = DPoly b * tupleDen v := by
  simp only [tupleDen, Multiset.map_cons, Multiset.prod_cons]

theorem tupleDen_ne_zero (v : Multiset ℕ) : tupleDen v ≠ 0 := by
  refine Multiset.induction_on v ?_ ?_
  · simp [tupleDen]
  · intro b w ih
    rw [tupleDen_cons]
    exact mul_ne_zero (DPoly_ne_zero b) ih

theorem tupleDen_degree (v : Multiset ℕ) :
    (tupleDen v).natDegree = 2 * v.sum + v.card := by
  refine Multiset.induction_on v ?_ ?_
  · simp [tupleDen]
  · intro b w ih
    rw [tupleDen_cons, Polynomial.natDegree_mul (DPoly_ne_zero b) (tupleDen_ne_zero w),
      DPoly_degree, ih, Multiset.sum_cons, Multiset.card_cons]
    omega

theorem tupleA_zero (r m : ℕ) :
    tupleA r m 0 = (Polynomial.X + Polynomial.C ((m : ℝ) + 1)) ^ r := by
  simp only [tupleA, Multiset.map_zero, Multiset.prod_zero, mul_one]

theorem tupleA_cons (r m b : ℕ) (v : Multiset ℕ) :
    tupleA r m (b ::ₘ v) = (Polynomial.X - Polynomial.C (b : ℝ)) * tupleA r m v := by
  simp only [tupleA, Multiset.map_cons, Multiset.prod_cons]
  exact mul_left_comm _ _ _

theorem tupleA_monic (r m : ℕ) (v : Multiset ℕ) : (tupleA r m v).Monic := by
  refine Multiset.induction_on v ?_ ?_
  · rw [tupleA_zero]
    exact (Polynomial.monic_X_add_C _).pow _
  · intro b w ih
    rw [tupleA_cons]
    exact (Polynomial.monic_X_sub_C _).mul ih

theorem tupleA_degree (r m : ℕ) (v : Multiset ℕ) :
    (tupleA r m v).natDegree = r * 1 + v.card := by
  refine Multiset.induction_on v ?_ ?_
  · simp only [tupleA_zero, Polynomial.natDegree_pow, Polynomial.natDegree_X_add_C,
      Multiset.card_zero, add_zero]
  · intro b w ih
    rw [tupleA_cons, (Polynomial.monic_X_sub_C (b : ℝ)).natDegree_mul (tupleA_monic r m w),
      Polynomial.natDegree_X_sub_C, ih, Multiset.card_cons]
    omega

theorem tupleA_next (r m : ℕ) (v : Multiset ℕ) :
    (tupleA r m v).nextCoeff = (r : ℝ) * ((m : ℝ) + 1) - (v.sum : ℝ) := by
  refine Multiset.induction_on v ?_ ?_
  · rw [tupleA_zero, (Polynomial.monic_X_add_C ((m : ℝ) + 1)).nextCoeff_pow,
      Polynomial.nextCoeff_X_add_C, nsmul_eq_mul, Multiset.sum_zero, Nat.cast_zero, sub_zero]
  · intro b w ih
    rw [tupleA_cons, (Polynomial.monic_X_sub_C (b : ℝ)).nextCoeff_mul (tupleA_monic r m w),
      Polynomial.nextCoeff_X_sub_C, ih, Multiset.sum_cons, Nat.cast_add]
    ring

theorem tupleA_neg_ne_zero (r m b : ℕ) (v : Multiset ℕ) (hb : 0 < b) (hbm : b ≤ m) :
    (tupleA r m v).eval (-(b : ℝ)) ≠ 0 := by
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  have hbm' : (b : ℝ) ≤ m := by exact_mod_cast hbm
  refine Multiset.induction_on v ?_ ?_
  · rw [tupleA_zero, Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_X,
      Polynomial.eval_C]
    exact pow_ne_zero _ (ne_of_gt (by linarith only [hbm']))
  · intro c w ih
    rw [tupleA_cons, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_C]
    have hc : (0 : ℝ) ≤ c := by positivity
    exact mul_ne_zero (ne_of_lt (by linarith only [hb', hc])) ih

end UniformOddZeta
