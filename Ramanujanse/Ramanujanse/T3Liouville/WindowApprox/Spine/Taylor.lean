import Mathlib

/-! Scalar Taylor estimate on a forward interval. Continuity suffices at
the initial time. All derivative comparisons take place in the interior. -/

noncomputable section
set_option autoImplicit false
open Set

namespace T3Liouville.WA

def coef (t : ℝ) (k : ℕ) : ℝ := t ^ k / (k.factorial : ℝ)

theorem coef_nonneg {t : ℝ} (ht : 0 ≤ t) (k : ℕ) : 0 ≤ coef t k :=
  div_nonneg (pow_nonneg ht k) (Nat.cast_nonneg _)

private theorem coef_succ_deriv (x : ℝ) (k : ℕ) :
    HasDerivAt (fun s => coef s (k + 1)) (coef x k) x := by
  have he : (((k + 1 : ℕ) : ℝ) * x ^ (k + 1 - 1)) / ((k + 1).factorial : ℝ) =
      coef x k := by
    rw [Nat.add_sub_cancel, Nat.factorial_succ, Nat.cast_mul]
    exact mul_div_mul_left _ _ (by positivity : ((k + 1 : ℕ) : ℝ) ≠ 0)
  have h := (hasDerivAt_pow (k + 1) x).div_const ((k + 1).factorial : ℝ)
  rw [he] at h
  exact h

private def taylorSum (f : ℕ → ℝ → ℝ) (m : ℕ) (s : ℝ) : ℝ :=
  ∑ k ∈ Finset.range m, coef s k * f k 0

private theorem taylorSum_succ (f : ℕ → ℝ → ℝ) (m : ℕ) (s : ℝ) :
    taylorSum f (m + 1) s =
      (∑ k ∈ Finset.range m, coef s (k + 1) * f (k + 1) 0) + f 0 0 := by
  unfold taylorSum
  rw [Finset.sum_range_succ']
  simp [coef]

private theorem taylorSum_deriv (f : ℕ → ℝ → ℝ) (m : ℕ) (x : ℝ) :
    HasDerivAt (taylorSum f (m + 1)) (taylorSum (fun k => f (k + 1)) m x) x := by
  have h : HasDerivAt
      (fun s : ℝ => ∑ k ∈ Finset.range m, coef s (k + 1) * f (k + 1) 0)
      (taylorSum (fun k => f (k + 1)) m x) x :=
    HasDerivAt.fun_sum (u := Finset.range m)
      (A := fun k s => coef s (k + 1) * f (k + 1) 0)
      (A' := fun k => coef x k * f (k + 1) 0)
      (fun k _ => (coef_succ_deriv x k).mul_const (f (k + 1) 0))
  rw [funext (taylorSum_succ f m)]
  exact h.add_const (f 0 0)

private theorem compare_endpoints {t : ℝ} {u v : ℝ → ℝ} (ht : 0 ≤ t)
    (hu : ContinuousOn u (Icc 0 t)) (hv : ContinuousOn v (Icc 0 t))
    (h₀ : u 0 ≤ v 0)
    (hd : ∀ s ∈ Ioo (0 : ℝ) t, ∃ a b : ℝ,
      HasDerivAt u a s ∧ HasDerivAt v b s ∧ a ≤ b) :
    u t ≤ v t := by
  have hm : AntitoneOn (fun s => u s - v s) (Icc 0 t) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 t) (hu.sub hv) ?_ ?_
    · rw [interior_Icc]
      intro s hs
      obtain ⟨_, _, ha, hb, _⟩ := hd s hs
      exact (ha.sub hb).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro s hs
      obtain ⟨_, _, ha, hb, hab⟩ := hd s hs
      exact (ha.sub hb).deriv.trans_le (sub_nonpos.mpr hab)
  have h : u t - v t ≤ u 0 - v 0 := hm ⟨le_rfl, ht⟩ ⟨ht, le_rfl⟩ ht
  exact sub_nonpos.mp (h.trans (sub_nonpos.mpr h₀))

/-- A bound on the m-th derivative controls the remainder after the first
m Taylor terms. The case m = 0 uses the bound on the function itself. -/
theorem taylor_bound (f : ℕ → ℝ → ℝ)
    (hc : ∀ k, ContinuousOn (f k) (Set.Ici 0))
    (hd : ∀ k t, 0 < t → HasDerivAt (f k) (f (k + 1) t) t)
    (m : ℕ) {t M : ℝ} (ht : 0 ≤ t)
    (hM : ∀ s ∈ Set.Icc (0 : ℝ) t, |f m s| ≤ M) :
    |f 0 t - ∑ k ∈ Finset.range m, coef t k * f k 0| ≤ coef t m * M := by
  induction m generalizing f t with
  | zero =>
    simpa [coef] using hM t ⟨ht, le_rfl⟩
  | succ m ih =>
    let F : ℕ → ℝ → ℝ := fun k => f (k + 1)
    let r : ℝ → ℝ := fun s => f 0 s - taylorSum f (m + 1) s
    let b : ℝ → ℝ := fun s => coef s (m + 1) * M
    have hr₀ : r 0 = 0 := by simp [r, taylorSum_succ, coef]
    have hb₀ : b 0 = 0 := by simp [b, coef]
    have hp : ContinuousOn (taylorSum f (m + 1)) (Icc 0 t) :=
      fun s _ => (taylorSum_deriv f m s).continuousAt.continuousWithinAt
    have hr : ContinuousOn r (Icc 0 t) :=
      ((hc 0).mono (show Icc (0 : ℝ) t ⊆ Ici 0 from fun _ hs => hs.1)).sub hp
    have db : ∀ s, HasDerivAt b (coef s m * M) s :=
      fun s => (coef_succ_deriv s m).mul_const M
    have hb : ContinuousOn b (Icc 0 t) :=
      fun s _ => (db s).continuousAt.continuousWithinAt
    have dr : ∀ s ∈ Ioo (0 : ℝ) t,
        ∃ a : ℝ, HasDerivAt r a s ∧ |a| ≤ coef s m * M := by
      intro s hs
      refine ⟨F 0 s - taylorSum F m s, (hd 0 s hs.1).sub (taylorSum_deriv f m s), ?_⟩
      exact ih (f := F) (t := s) (fun k => hc (k + 1))
        (fun k u hu => hd (k + 1) u hu) hs.1.le
        (fun u hu => hM u ⟨hu.1, hu.2.trans hs.2.le⟩)
    change |r t| ≤ b t
    apply abs_le.mpr
    constructor
    · refine compare_endpoints (u := fun s => -b s) (v := r) ht hb.neg hr ?_ ?_
      · simp [hb₀, hr₀]
      · intro s hs
        obtain ⟨a, ha, hab⟩ := dr s hs
        exact ⟨_, a, (db s).neg, ha, (abs_le.mp hab).1⟩
    · refine compare_endpoints ht hr hb ?_ ?_
      · simp [hr₀, hb₀]
      · intro s hs
        obtain ⟨a, ha, hab⟩ := dr s hs
        exact ⟨a, _, ha, db s, (abs_le.mp hab).2⟩

end T3Liouville.WA
end
