import URHConditional.Spine.S01.SignStarts.Spine.Rational
import URHConditional.Spine.S01.SignStarts.Spine.Sparse
import URHConditional.Spine.S01.SignStarts.Spine.Linear

/-! The support test uses finite Cauchy identities directly. -/
set_option autoImplicit false
namespace URHConditional.S01Core.SignStarts
variable {m : ℕ}

def active (w : Fin m → ℤ) : Finset ℕ :=
  (Finset.univ.filter fun i : Fin m => w i ≠ 0).image Fin.val


theorem support_moment (w : Fin m → ℤ) (k : ℕ) (hk : k ≤ 10) :
    moment w k ≤ (cost k (active w))^2 * mass w := by
  have he : realSupport (fun i => (w i : ℝ)) = active w := by
    classical
    ext a
    simp [realSupport, active]
  have h := sparseBound m (fun i => (w i : ℝ)) k hk
  rw [he] at h
  rw [← moment_zero]
  exact h

theorem certified_of_support {N h : ℕ} {e : EulerData} {w : Fin m → ℤ}
    (hs : (active w).card ≤ h) (hu : Uniform e N h) :
    Certified e N w := by
  obtain ⟨p,hp⟩ := hu
  have aux (k : ℕ) (hk : k ≤ 10) :
      0 ≤ initial h k ∧ moment w k ≤ (initial h k)^2 * mass w := by
    have le := cost_le_initial (active w) k h hk hs
    have ht := pow_le_pow_left₀ (cost_nonneg _ _ hk) le 2
    exact ⟨cost_nonneg k _ hk, (support_moment w k hk).trans
      (mul_le_mul_of_nonneg_right ht (mass_nonneg w))⟩
  exact ⟨initial h, p, ⟨aux _ p.poleHi, fun r _ => aux _ (p.order_le r)⟩, hp⟩

theorem block_of_six {N : ℕ} {e : EulerData} {w : Fin m → ℤ}
    (hN : 2 ≤ N) (hm : m ≤ N) (hb : e.Bounded) (hs : Sized e)
    (hw : (active w).card ≤ 6) :
    0 ≤ block e.toCode N (fun i => (w i : ℚ)) := by
  refine block_of_certified hN hm ?_
  rcases hs with ⟨h,p⟩ | h
  · exact certified_of_support hw (uniform_six e hb h p)
  · exact certified_of_support (hw.trans (by decide : 6 ≤ 7)) (uniform_seven e hb h)

theorem block_of_seven {N : ℕ} {e : EulerData} {w : Fin m → ℤ}
    (hN : 2 ≤ N) (hm : m ≤ N) (hb : e.Bounded) (h : 32 * (e.bound + e.pole) ≤ e.bias)
    (hw : (active w).card ≤ 7) :
    0 ≤ block e.toCode N (fun i => (w i : ℚ)) :=
  block_of_certified hN hm (certified_of_support hw (uniform_seven e hb h))

theorem block_of_spaced_support {N : ℕ} {e : EulerData} {w : Fin m → ℤ}
    (hN : 2 ≤ N) (hm : m ≤ N) (hb : e.Bounded) (hs : Sized e)
    (hw : Spaced (active w)) :
    0 ≤ block e.toCode N (fun i => (w i : ℚ)) := by
  have hc : cost 5 (active w) ≤ 49 :=
    (spaced_cost_strong hw).trans (by norm_num)
  have hc2 : (cost 5 (active w))^2 ≤ 2401 := by
    exact (pow_le_pow_left₀ (cost_nonneg _ _ (by decide : 5 ≤ 10)) hc 2).trans
      (by norm_num)
  exact block_of_certified hN hm (certified_fifth
    ((support_moment w 5 (by decide)).trans
      (mul_le_mul_of_nonneg_right hc2 (mass_nonneg w))) hb hs)

theorem law_of_run_extremizer (hr : RunExtremizer) : MomentLaw :=
  momentLaw_of_extremizer sparseBound hr

end URHConditional.S01Core.SignStarts
