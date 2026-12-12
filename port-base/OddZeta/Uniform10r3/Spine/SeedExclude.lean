import OddZeta.Uniform10r3.Spine.Transport
import OddZeta.Uniform10r3.Spine.SeedMultiplicity
import OddZeta.Uniform10r3.Spine.SeedZero
import OddZeta.Uniform10r3.Spine.SeedBoundary

/-! The terminal tuple has a separating polynomial. Its finite value
vanishes, but the analytic limit is a nonzero endpoint derivative. -/
noncomputable section
namespace UniformOddZeta
open Filter Topology

def seedTuple (r t : ℕ) :=
  Multiset.replicate (r+1) (M t) + Multiset.replicate (2*width r+1) (0 : ℕ)

theorem seed_A_eq (r t : ℕ) :
    tupleA r (M t) (seedTuple r t) = Polynomial.X ^ (2*width r) * seedA r (M t) := by
  simp only [tupleA, seedTuple, Multiset.map_add, Multiset.map_replicate,
    Multiset.prod_add, Multiset.prod_replicate, Nat.cast_zero, map_zero, sub_zero, seedA]
  rw [pow_succ Polynomial.X (2*width r)]
  ring

theorem seed_G_eq (r t : ℕ) (x : ℝ) (hx : (M t:ℝ) < x) :
    tupleG r t (seedTuple r t) x * x^(2*width r) = 1 / (x * D (M t) x) := by
  have hp := (D_pos _ _ hx).ne'
  have hn := (lt_of_le_of_lt (Nat.cast_nonneg _) hx).ne'
  simp only [tupleG, seedTuple, tupleDen, Multiset.map_add, Multiset.map_replicate,
    Multiset.prod_add, Multiset.prod_replicate, Polynomial.eval_mul, Polynomial.eval_pow,
    DPoly_eval]
  rw [show D 0 x = x by simp [D], pow_succ, pow_succ x (2*width r)]
  field_simp

theorem seedB_degree (r m : ℕ) (hr : 1 ≤ r) : (seedB r m).natDegree ≤ 2*r := by
  unfold seedB
  refine Polynomial.natDegree_mul_le.trans ?_
  refine (Nat.add_le_add Polynomial.natDegree_mul_le le_rfl).trans ?_
  rw [Polynomial.natDegree_X, Polynomial.natDegree_pow, Polynomial.natDegree_pow,
    Polynomial.natDegree_X_sub_C, Polynomial.natDegree_X_add_C]
  omega

theorem seed_excluded (r t : ℕ) (hr : Odd r) (h3 : 3 ≤ r) (hm : r < M t) :
    ¬ Fits r t (seedTuple r t) := by
  rintro ⟨L, ho, hf, ha, he⟩
  let R : Poly := Polynomial.X ^ (2 * width r)
  let V := premul L R
  have hv : IsOddP V := by
    apply premul_odd L R ho
    unfold R
    rw [Polynomial.pow_comp, Polynomial.X_comp, pow_mul (-Polynomial.X), neg_sq, ← pow_mul]
  have htest : Tests V (seedA r (M t)) := by
    intro H
    have hh := ha H
    rw [seed_A_eq, mul_assoc] at hh
    exact hh
  have hm0 : 0 < M t := by omega
  obtain ⟨P, hp, hk, hi, hn⟩ := seed_orders V r (M t) hr hm0 hv (premul_finite L R hf) htest
  have hz : L (R * seedB r (M t)) = 0 := seed_zero V r (M t) hr hm0 htest P hp hk hi hn
  have hd : (R * seedB r (M t)).natDegree ≤ 2*(r + width r) := by
    have hR : R.natDegree = 2*width r := by simp [R]
    refine Polynomial.natDegree_mul_le.trans ?_
    have hb := seedB_degree r (M t) (by omega)
    omega
  have ht := he _ hd
  unfold Matches at ht
  rw [hz, mul_zero] at ht
  have hdiff : ∀ x : ℝ, (M t:ℝ) < x →
      tested (tupleG r t (seedTuple r t)) (R * seedB r (M t)) x =
        seedT r (M t) (x+1) - seedT r (M t) x := by
    intro x hx
    have hv' : R.eval (-x) = x ^ (2*width r) := by
      unfold R
      rw [Polynomial.eval_pow, Polynomial.eval_X, pow_mul, neg_sq, ← pow_mul]
    have hr' : R.eval x = x ^ (2*width r) := by simp [R]
    rw [tested, Polynomial.eval_mul, Polynomial.eval_mul, hv', hr', ← mul_sub, ← mul_assoc,
      seed_G_eq r t x hx]
    have hu := seedT_difference r (M t) hr h3 x hx
    simp only [div_eq_mul_inv] at hu ⊢
    linear_combination -hu
  have hc := partialTest_shift r t _ _ (seedT_smooth r (M t) (r-1)) hdiff (seedT_decay r t hm)
  exact seedT_ne r (M t) h3 (neg_eq_zero.mp (tendsto_nhds_unique hc ht))

end UniformOddZeta
