import OddZeta.Uniform10r3.Spine.HankelStep

/-! A rank defect in the square Hankel matrix supplies a short recurrence
tested beyond the middle index. The vector may have trailing zeros. -/
noncomputable section
namespace UniformOddZeta

theorem rect_transpose (m : ℕ → ℝ) (a b : ℕ) :
    (rectH m a b).rank = (rectH m b a).rank := by
  have he : (rectH m a b).transpose = rectH m b a := by
    ext i j
    exact congrArg m (Nat.add_comm _ _)
  rw [← he, Matrix.rank_transpose]

theorem rank_monotone_from_middle (m : ℕ → ℝ) (n k : ℕ) (hk : k ≤ n)
    (h : (rectH m n n).rank ≤ n) :
    (rectH m (n - k) (n + k)).rank ≤ (rectH m n n).rank := by
  induction k with
  | zero => simp
  | succ k ih =>
    have prev := ih (by omega)
    have hstep := hankel_step m (n-(k + 1)) (n + k) (by
      rw [show n - (k + 1) + 1 = n - k by omega]
      exact prev.trans (h.trans (Nat.le_add_right n k)))
    apply hstep.trans
    rw [show n - (k + 1) + 1 = n - k by omega]
    exact prev

theorem exists_short_relation (m : ℕ → ℝ) (n k : ℕ) (hk : k ≤ n)
    (h : (rectH m n n).rank ≤ n - k) :
    ∃ c : Fin (n - k + 1) → ℝ, c ≠ 0 ∧
      ∀ i ≤ n + k, ∑ j : Fin (n - k + 1), m (i + j.val) * c j = 0 := by
  have hr := rank_monotone_from_middle m n k hk (h.trans (Nat.sub_le _ _))
  rw [rect_transpose m (n - k) (n + k)] at hr
  let K := LinearMap.ker (rectH m (n + k) (n - k)).mulVecLin
  have hK : 0 < Module.finrank ℝ K := by
    have hu := rect_nullity m (n + k) (n - k)
    unfold K
    omega
  have hn : K ≠ ⊥ := by
    intro hz
    rw [hz] at hK
    simp at hK
  have hex : ∃ c ∈ K, c ≠ (0 : Fin (n - k + 1) → ℝ) := by
    by_contra! habs
    apply hn
    apply eq_bot_iff.mpr
    intro x hx
    rw [Submodule.mem_bot]
    exact habs x hx
  obtain ⟨c, hc, hc0⟩ := hex
  refine ⟨c, hc0, fun i hi => ?_⟩
  exact (rect_kernel_iff m (n + k) (n - k) c).mp hc ⟨i, by omega⟩

theorem defect_relation (r t : ℕ) (hr : Odd r) (h3 : 3 ≤ r) (ht : 1 ≤ t)
    (h : (hankel r t).rank < size r t) :
    ∃ c : Fin (halfDegree r t - defect r + 1) → ℝ, c ≠ 0 ∧
      ∀ i ≤ halfDegree r t + defect r,
        ∑ j : Fin (halfDegree r t - defect r + 1), moment r t (i + j.val) * c j = 0 := by
  obtain ⟨he,hp⟩ := size_exact r t hr h3 ht
  apply exists_short_relation (moment r t) (halfDegree r t) (defect r) (by omega)
  change (hankel r t).rank ≤ _
  omega

end UniformOddZeta
