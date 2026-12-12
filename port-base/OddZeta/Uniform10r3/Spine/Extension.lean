import OddZeta.Uniform10r3.Spine.ShortRelation
import OddZeta.Uniform10r3.Spine.LastCoefficient

/-! Extend a short relation to a linearly recurrent sequence. The recurrence
may have order zero. The end of the matched interval depends on its actual
order, not on the number of columns used to extract the relation. -/
noncomputable section
namespace UniformOddZeta

def extendSeq (m d : ℕ → ℝ) (N s k : ℕ) : ℝ :=
  if k ≤ N + s then m k
  else -(∑ j : Fin s, extendSeq m d N s (k - s + j.val) * d j.val) / d s
termination_by k
decreasing_by omega

theorem extendSeq_eq (m d : ℕ → ℝ) (N s k : ℕ) (hk : k ≤ N + s) :
    extendSeq m d N s k = m k := by
  rw [extendSeq, if_pos hk]

def Recurs (u d : ℕ → ℝ) (s i : ℕ) : Prop :=
  (∑ j ∈ Finset.range s, u (i+j) * d j) + u (i+s) * d s = 0

theorem extendSeq_recurs (m d : ℕ → ℝ) (N s : ℕ) (hd : d s ≠ 0)
    (h : ∀ i ≤ N, Recurs m d s i) (i : ℕ) : Recurs (extendSeq m d N s) d s i := by
  unfold Recurs
  by_cases hi : i ≤ N
  · have he : (∑ j ∈ Finset.range s, extendSeq m d N s (i+j) * d j) =
        ∑ j ∈ Finset.range s, m (i+j) * d j := by
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [extendSeq_eq m d N s (i+j) (by have := Finset.mem_range.mp hj; omega)]
    rw [he, extendSeq_eq m d N s (i+s) (by omega)]
    exact h i hi
  · have ht : extendSeq m d N s (i+s) =
        -(∑ j ∈ Finset.range s, extendSeq m d N s (i+j) * d j) / d s := by
      conv_lhs => rw [extendSeq, if_neg (by omega), Nat.add_sub_cancel]
      rw [← Fin.sum_univ_eq_sum_range]
    rw [ht, div_mul_cancel₀ _ hd, add_neg_cancel]

theorem finite_extension (r t : ℕ) (hr : Odd r) (h3 : 3 ≤ r) (ht : 1 ≤ t)
    (h : (hankel r t).rank < size r t) :
    ∃ (s : ℕ) (d u : ℕ → ℝ), s ≤ halfDegree r t - defect r ∧ d s ≠ 0 ∧
      (∀ i, Recurs u d s i) ∧
      ∀ j ≤ halfDegree r t + defect r + s, u j = moment r t j := by
  obtain ⟨c, hc, hrec⟩ := defect_relation r t hr h3 ht h
  obtain ⟨s, d, hs, hd, he⟩ := last_coefficient _ c hc
  let N := halfDegree r t + defect r
  have hm : ∀ i ≤ N, Recurs (moment r t) d s i := by
    intro i hi
    have hh := he (fun j => moment r t (i+j))
    exact hh.symm.trans (hrec i hi)
  exact ⟨s, d, extendSeq (moment r t) d N s, hs, hd,
    extendSeq_recurs (moment r t) d N s hd hm, extendSeq_eq (moment r t) d N s⟩

end UniformOddZeta
