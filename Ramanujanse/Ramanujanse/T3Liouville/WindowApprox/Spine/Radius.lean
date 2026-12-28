import Ramanujanse.T3Liouville.WindowApprox.Spine.Algebra
import Ramanujanse.T3Liouville.WindowApprox.Spine.Taylor

/-!
For a quadratic field the degree grows by at most one per Lie derivative.
Beyond the initial degree the ratio of successive Taylor majorants is ≤ 1/2
when hK ≤ 1/4. The step size therefore does not depend on the input test.
-/
noncomputable section
set_option autoImplicit false
open Filter
open scoped Topology
namespace T3Liouville.WA

variable {I : Type}

theorem order_iter {F : I → Poly I} (hF : ∀ i, 1 ≤ (F i).order)
    (p : Poly I) (k : ℕ) : p.order ≤ (iter F p k).order := by
  induction k with
  | zero => exact le_rfl
  | succ k ih => exact ih.trans (order_lie hF (iter F p k))

theorem deg_iter {F : I → Poly I} (hF : ∀ i, deg (F i) ≤ 2)
    (p : Poly I) (k : ℕ) : deg (iter F p k) ≤ deg p + k := by
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    exact (deg_lie hF (iter F p k)).trans (Nat.add_le_add_right ih 1)

theorem coef_step (h : ℝ) (k : ℕ) :
    coef h (k+1) * ((k : ℝ) + 1) = coef h k * h := by
  unfold coef
  rw [pow_succ, Nat.factorial_succ]
  push_cast
  have hp : (0 : ℝ) < k.factorial := by exact_mod_cast Nat.factorial_pos k
  field_simp <;> ring

theorem coef_step_le {h : ℝ} (h0 : 0 ≤ h) (h1 : h ≤ 1) (k : ℕ) :
    coef h (k+1) ≤ coef h k := by
  calc
    _ ≤ coef h (k+1) * ((k : ℝ) + 1) :=
      le_mul_of_one_le_right (coef_nonneg h0 _) (le_add_of_nonneg_left (by positivity))
    _ = coef h k * h := coef_step h k
    _ ≤ coef h k := mul_le_of_le_one_right (coef_nonneg h0 _) h1

/-- The factor 1/2 is needed only after a finite, test-dependent prefix. -/
theorem small_tail {F : I → Poly I} {R K h : ℝ}
    (hR : 1 ≤ R) (hK : 0 < K) (hdeg : ∀ i, deg (F i) ≤ 2)
    (hmass : ∀ i, mass R (F i) ≤ K) (h0 : 0 ≤ h) (hs : h * K ≤ 1 / 4)
    (p : Poly I) {ε : ℝ} (hε : 0 < ε) :
    ∃ m : ℕ, coef h m * mass R (iter F p m) ≤ ε ∧
      coef h (m+1) * mass R (iter F p (m+1)) ≤ ε := by
  let B : ℕ → ℝ := fun k => coef h k * mass R (iter F p k)
  have hR0 : 0 ≤ R := zero_le_one.trans hR
  have step : ∀ k : ℕ, deg p ≤ k → B (k+1) ≤ (1 / 2) * B k := by
    intro k hk
    let r := iter F p k
    have hr := mass_nonneg hR0 r
    have hd : (deg r : ℝ) ≤ (k : ℝ) + (k : ℝ) := by
      exact_mod_cast (deg_iter hdeg p k).trans (Nat.add_le_add_right hk k)
    have hfac : h * K * (deg r : ℝ) ≤ (1 / 2) * ((k : ℝ) + 1) := by
      calc
        _ ≤ (1 / 4 : ℝ) * ((k : ℝ) + k) :=
          mul_le_mul hs hd (by positivity) (by norm_num)
        _ ≤ _ := by linarith
    calc
      B (k+1) ≤ coef h (k+1) * (K * (deg r : ℝ) * mass R r) :=
        mul_le_mul_of_nonneg_left (mass_lie hR hK.le hmass r) (coef_nonneg h0 _)
      _ = coef h (k+1) * (K * (deg r : ℝ)) * mass R r := by ring
      _ ≤ (1 / 2) * B k := by
        have hratio : coef h (k+1) * (K * (deg r : ℝ)) ≤ (1 / 2) * coef h k := by
          apply (mul_le_mul_iff_left₀ (show (0 : ℝ) < (k : ℝ) + 1 by positivity)).mp
          calc
            _ = (coef h (k+1) * ((k : ℝ) + 1)) * (K * (deg r : ℝ)) := by ring
            _ = coef h k * (h * K * (deg r : ℝ)) := by rw [coef_step]; ring
            _ ≤ coef h k * ((1 / 2) * ((k : ℝ) + 1)) :=
              mul_le_mul_of_nonneg_left hfac (coef_nonneg h0 _)
            _ = _ := by ring
        change _ ≤ (1 / 2) * (coef h k * mass R r)
        rw [← mul_assoc (1 / 2 : ℝ) (coef h k)]
        exact mul_le_mul_of_nonneg_right hratio hr
  have geom : ∀ j : ℕ, B (deg p + j) ≤ (1 / 2 : ℝ) ^ j * B (deg p) := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      calc
        _ ≤ (1 / 2) * B (deg p + j) := step _ (Nat.le_add_right _ _)
        _ ≤ (1 / 2) * ((1 / 2 : ℝ) ^ j * B (deg p)) :=
          mul_le_mul_of_nonneg_left ih (by norm_num)
        _ = _ := by rw [pow_succ]; ring
  have he : Tendsto (fun j : ℕ => (1 / 2 : ℝ) ^ j * B (deg p)) atTop (𝓝 0) := by
    simpa only [zero_mul] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (1 / 2 : ℝ) < 1)).mul_const (B (deg p))
  obtain ⟨j, hj⟩ := (he.eventually (gt_mem_nhds hε)).exists
  have hj' : B (deg p + j) ≤ ε := (geom j).trans (le_of_lt hj)
  refine ⟨deg p + j, hj', ?_⟩
  exact (step _ (Nat.le_add_right _ _)).trans
    ((mul_le_mul_of_nonneg_left hj' (by norm_num : (0 : ℝ) ≤ 1 / 2)).trans
      (by linarith only [hε]))

end T3Liouville.WA
end
