import OddZeta.Uniform10r3.Spine.SeedExclude

/-! The equal-endpoint Hankel matrix has the required rank at every scale
with M > r. No hypothesis about the zeta values enters this argument. -/
noncomputable section
namespace UniformOddZeta
open Filter Topology

def originalTuple (r t : ℕ) := Multiset.replicate (cutoff r) (poleEnd t)

theorem original_G (r t : ℕ) : tupleG r t (originalTuple r t) = pearsonG r t := by
  funext x
  simp only [tupleG, originalTuple, tupleDen, Multiset.map_replicate,
    Multiset.prod_replicate, Polynomial.eval_pow, DPoly_eval, pearsonG]

theorem original_monomial (r t : ℕ) (hr : Odd r) (h3 : 3 ≤ r) (L : DualP)
    (i : ℕ) (hi : i ≤ 2 * halfDegree r t)
    (hl : L (Polynomial.X ^ (2*i+1)) = moment r t i) :
    Matches r t (pearsonG r t) L (Polynomial.X ^ (2*i+1)) := by
  have he : tested (pearsonG r t) (Polynomial.X ^ (2*i+1)) =
      fun x => 2 * (weight r t x * (x^2)^i) := by
    funext x
    simp only [tested, Polynomial.eval_pow, Polynomial.eval_X, weight_eq_pearson]
    rw [pow_succ x (2*i), pow_succ (-x) (2*i), pow_mul x, pow_mul (-x), neg_sq]
    ring
  have hf : (Nat.factorial (r-1) : ℝ) ≠ 0 := by positivity
  have hsum (N : ℕ) : partialTest r t (tested (pearsonG r t) (Polynomial.X ^ (2*i+1))) N =
      2 * (Nat.factorial (r-1) : ℝ) * (∑ j ∈ Finset.range N, summand r t i j) := by
    rw [he, partialTest, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    unfold summand endpoint
    rw [iteratedDeriv_const_mul_field]
    field_simp
  unfold Matches
  rw [hl]
  exact ((hasSum_moment r t i hr h3 hi).tendsto_sum_nat.const_mul
    (2 * (Nat.factorial (r-1) : ℝ))).congr' (Eventually.of_forall fun j => (hsum j).symm)

theorem original_fits (r t : ℕ) (hr : Odd r) (h3 : 3 ≤ r) (ht : 1 ≤ t)
    (h : FiniteSolution r t) : Fits r t (originalTuple r t) := by
  obtain ⟨L,he,hf,ha,hl⟩ := h
  have ho := odd_of_even_zero L he
  refine ⟨L,ho,hf,?_,?_⟩
  · intro H
    simp only [originalTuple, tupleA, Multiset.map_replicate, Multiset.prod_replicate]
    exact ha H
  · rw [original_G]
    have hg : SmoothTail r t (pearsonG r t) := smooth_G r t (r-1)
    refine low_span (agreement r t (pearsonG r t) L hg) (r+width r) (match_even r t (pearsonG r t) L ho) ?_
    intro i hi
    have hc : r+width r ≤ 7*cutoff r - 10*r := by unfold cutoff width; omega
    have hd : r+width r ≤ halfDegree r t := hc.trans (Nat.le_mul_of_pos_right _ ht)
    exact original_monomial r t hr h3 L i (by omega) (hl i hi)

theorem exclude_finite_solution (r t : ℕ) (hr : Odd r) (h3 : 3 ≤ r) (hm : r < M t) :
    ¬ FiniteSolution r t := by
  intro h
  have ht : 1 ≤ t := by unfold M at hm; omega
  have hu := raise_all (M t) (cutoff r) (r*M t+r) (Fits r t) (fits_step r t h3)
  have ho : ∀ j ∈ originalTuple r t, j ≤ M t := by
    intro j hj
    have hj' : j = poleEnd t := (Multiset.mem_replicate.mp hj).2
    rw [hj']
    unfold poleEnd M
    omega
  have hc : (originalTuple r t).card = cutoff r := Multiset.card_replicate _ _
  have hb : r*M t+r < (originalTuple r t).sum := by
    simp only [originalTuple, Multiset.sum_replicate, smul_eq_mul, ← degree_identity r t hr h3]
    have hn : r ≤ 7*cutoff r - 10*r := by unfold cutoff width; omega
    have hd : r ≤ halfDegree r t := hn.trans (Nat.le_mul_of_pos_right _ ht)
    omega
  have hs : ∀ j ∈ seedTuple r t, j ≤ M t := by
    intro j hj
    rcases Multiset.mem_add.mp hj with hj|hj
    · exact le_of_eq (Multiset.mem_replicate.mp hj).2
    · rw [(Multiset.mem_replicate.mp hj).2]
      exact Nat.zero_le _
  have hn : (seedTuple r t).card = cutoff r := by
    simp only [seedTuple, Multiset.card_add, Multiset.card_replicate, cutoff]
    omega
  have hw : r*M t+r < (seedTuple r t).sum := by
    simp only [seedTuple, Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, mul_zero,
      add_zero, add_mul, one_mul]
    omega
  exact seed_excluded r t hr h3 hm ((hu _ hs hn hw).mpr
    ((hu _ ho hc hb).mp (original_fits r t hr h3 ht h)))

theorem pearson_rank (r t : ℕ) (hr : Odd r) (h3 : 3 ≤ r) (hm : r < M t) :
    size r t ≤ (hankel r t).rank :=
  rank_of_no_finite_solution r t hr h3 (by unfold M at hm; omega)
    (exclude_finite_solution r t hr h3 hm)

theorem eventual_rank (r : ℕ) (hr : Odd r) (h3 : 3 ≤ r) :
    ∀ᶠ t : ℕ in atTop, size r t ≤ (hankel r t).rank := by
  filter_upwards [eventually_gt_atTop r] with t ht
  exact pearson_rank r t hr h3 (by unfold M; omega)

#print axioms UniformOddZeta.pearson_rank
#print axioms UniformOddZeta.eventual_rank

end UniformOddZeta
