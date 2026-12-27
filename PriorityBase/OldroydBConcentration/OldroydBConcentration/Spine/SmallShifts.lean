import OldroydBConcentration.Spine.Specialization

/-!
A run counted in X contains a nonzero entry strictly beyond H times its
shift. This bounds X by a partial sum of x times the entire energy.
-/

namespace OldroydBConcentration
open Finset
open scoped Classical

private theorem good_shift_lt {N n D H : ℕ} {x : ℕ → ℝ} {t : ℝ} {J : Finset ℕ}
    (hn : 0 < n) (cut : ∀ i, N < i → x i = 0)
    (hj : J ∈ runs N n x) (hg : Good x n D H t J) : H*n < N := by
  obtain ⟨i, hi, hfar⟩ := hg.2.1
  obtain ⟨a, l, _, _, hJ, hne, _⟩ := run_spec N n x hn cut hj
  rw [hJ] at hi
  obtain ⟨k, hk, hki⟩ := mem_image.mp hi
  have hxi : x i ≠ 0 := by
    rw [← hki]
    exact hne k (mem_range.mp hk)
  exact lt_of_lt_of_le hfar (le_of_not_gt fun h => hxi (cut i h))

private theorem total_energy_nonneg (N : ℕ) (x : ℕ → ℝ) : 0 ≤ E3 N x := by
  rw [← energy_eq N x]
  unfold energy
  exact sum_nonneg fun _ _ => sq_nonneg _

theorem X_le_smallShifts (N : ℕ) (x : ℕ → ℝ) (hx : ∀ i, 0 ≤ x i)
    (cut : ∀ i, N < i → x i = 0) (D H : ℕ) (t : ℝ) :
    X N x D H t ≤ (∑ n ∈ Icc 1 N, if H*n < N then x n else 0) * E3 N x := by
  unfold X
  rw [sum_mul]
  refine sum_le_sum fun n hn => ?_
  have hpos : 0 < n := (mem_Icc.mp hn).1
  by_cases hsmall : H*n < N
  · rw [if_pos hsmall]
    refine mul_le_mul_of_nonneg_left ?_ (hx n)
    by_cases hr : t * E3 N x < corr x n (Icc 1 N)
    · have hsum : (∑ J ∈ runs N n x, energy x J) = E3 N x := by
        rw [← energy_eq N x]
        exact sum_runs N n x (fun i => (u x i)^2) hpos (fun i hi => by simp [u, hi])
      rw [if_pos hr, ← hsum]
      refine sum_le_sum fun J _ => ?_
      split
      · exact le_rfl
      · unfold energy
        exact sum_nonneg fun _ _ => sq_nonneg _
    · rw [if_neg hr]
      exact total_energy_nonneg N x
  · have hz : (∑ J ∈ runs N n x, if Good x n D H t J then energy x J else 0) = 0 := by
      refine sum_eq_zero fun J hj => ?_
      exact if_neg fun hg => hsmall (good_shift_lt hpos cut hj hg)
    simp [hsmall, hz]

/-- With at most half the mass on small shifts, row T gives a strict
improvement in the coefficient even if every such shift qualifies. -/
theorem T_of_half_mass (N : ℕ) (x : ℕ → ℝ) (hx : ∀ i, 0 ≤ x i)
    (cut : ∀ i, N < i → x i = 0)
    (ht : C N x ≤ (1986/1000) * A N x * E3 N x + (27/1000) * X N x 18 20 (19/20))
    (hm : (∑ n ∈ Icc 1 N, if 20*n < N then x n else 0) ≤ A N x / 2) :
    C N x ≤ (19995/10000) * A N x * E3 N x := by
  have hu := (X_le_smallShifts N x hx cut 18 20 (19/20)).trans
    (mul_le_mul_of_nonneg_right hm (total_energy_nonneg N x))
  linarith only [ht, hu]

/-- Every strict violation forces more than 14/27 of the mass onto small shifts. -/
theorem small_mass_necessary_T (N : ℕ) (x : ℕ → ℝ) (hx : ∀ i, 0 ≤ x i)
    (cut : ∀ i, N < i → x i = 0)
    (ht : C N x ≤ (1986/1000) * A N x * E3 N x + (27/1000) * X N x 18 20 (19/20))
    (bad : 2 * A N x * E3 N x < C N x) :
    (14/27) * A N x < ∑ n ∈ Icc 1 N, if 20*n < N then x n else 0 := by
  by_contra! hm
  have hu := (X_le_smallShifts N x hx cut 18 20 (19/20)).trans
    (mul_le_mul_of_nonneg_right hm (total_energy_nonneg N x))
  exact (not_le_of_gt (necessary_T N x ht bad)) hu

end OldroydBConcentration
