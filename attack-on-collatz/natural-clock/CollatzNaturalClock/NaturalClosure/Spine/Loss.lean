import CollatzNaturalClock.NaturalClosure.Spine.Anchor

namespace CollatzNaturalClock.BX106f

open CollatzNaturalClock.BX106

set_option autoImplicit false
set_option maxHeartbeats 1000000

private theorem reserve_sum (u : ℕ → ℕ) (K V n : ℕ)
    (h : ∀ i : ℕ, i < n →
      (K+i+1)*(K+i+2)*u (K+i) ≤ (K+i+1)*(K+i+2)*u (K+i+1) + V) :
    (K+1)*(K+n+1)*(∑ i ∈ Finset.range n, (u (K+i) - u (K+i+1))) ≤ n*V := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h₀ := ih (fun i hi => h i (by omega))
    have h₁ : (K+n+1)*(K+n+2)*(u (K+n) - u (K+n+1)) ≤ V := by
      rw [Nat.mul_sub_left_distrib]
      have := h n (by omega)
      omega
    rw [Finset.sum_range_succ,← Nat.add_assoc K n 1]
    refine Nat.le_of_mul_le_mul_left ?_ (show 0 < K+n+1 by omega)
    have hm := Nat.mul_le_mul_left (K+n+2) h₀
    have hu := Nat.mul_le_mul_left (K+1) h₁
    linarith only [hm,hu]

theorem loss_bound {J K : ℕ} (h : Variation 264 1 J) (hK : J ≤ K)
    (e m d : ℕ) (hm : K ≤ m) (hc : Central m d) :
    (K+1)*(m+1)*loss K e m d ≤ (m-K)*4^m := by
  have hh := reserve_sum (fun k => m * mass e 264 m d k) K (4^m) (m-K)
    (fun i hi => drop_one (h e m d (K+i) (by omega) hc (by omega) (by omega)))
  rw [Nat.add_sub_of_le hm] at hh
  exact hh

theorem budget_of_variation {J K : ℕ} (h : Variation 264 1 J) (hK : J ≤ K)
    (e : ℕ) : LossBudget K e := by
  refine ⟨K,?_⟩
  intro m d hm hc
  refine Nat.le_of_mul_le_mul_left ?_ (show 0 < (K+1)*(m+1) by positivity)
  refine (loss_bound h hK e m d hm hc).trans ?_
  rw [← mul_assoc]
  apply Nat.mul_le_mul_right
  calc
    m-K ≤ m+1 := by omega
    _ ≤ (K+1)*(m+1) := by
      simpa only [one_mul] using Nat.mul_le_mul_right (m+1) (show 1 ≤ K+1 by omega)
    _ ≤ _ := by
      simpa only [mul_one] using Nat.mul_le_mul_left ((K+1)*(m+1))
        (show 1 ≤ gain-1 by unfold gain; decide)

/-- Unconditional obstruction to failure. At each fixed K, one common
    anchor would have to suffer arbitrarily late large downward losses. -/
theorem obstruction (h : ¬ RealTarget) (K : ℕ) (hK : 256 ≤ K) :
    ∃ e : ℕ, Seed K e ∧ ∀ M : ℕ, ∃ m d : ℕ,
      M ≤ m ∧ Central m d ∧ (gain-1)*4^m < loss K e m d := by
  obtain ⟨e,he⟩ := seed_exists hK
  refine ⟨e,he,?_⟩
  intro M
  by_contra hn
  apply h
  apply frozen_of_budget he
  refine ⟨M,?_⟩
  intro m d hm hc
  exact le_of_not_gt (fun hl => hn ⟨m,d,hm,hc,hl⟩)

end CollatzNaturalClock.BX106f
