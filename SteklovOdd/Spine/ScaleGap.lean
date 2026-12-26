import Spine.ScaleSlope

/-! Order and uniform positivity of the finite kernels after scaling. -/

namespace SteklovOdd

open Filter Set

noncomputable def scaleFold (N : ℕ) (t s : ℝ) : ℝ :=
  scaleKernel N (Real.pi * t / 2 * s)

theorem continuous_scaleFold (N : ℕ) (t : ℝ) : Continuous (scaleFold N t) := by
  have hc : Continuous (fun s : ℝ => Real.cos (Real.pi * t / 2 * s)) :=
    Real.continuous_cos.comp (continuous_const.mul continuous_id)
  unfold scaleFold scaleKernel
  exact continuous_finsetSum _ fun j _ => (hc.pow (2 * j + 1)).div_const _

private theorem scaleArg_lt {t b s : ℝ} (ht : t ∈ Ioo 0 b) (hs : s ≤ 2) :
    Real.pi * t / 2 * s < Real.pi * b := by
  have ha := half_pos (mul_pos Real.pi_pos ht.1)
  have h := mul_le_mul_of_nonneg_left hs ha.le
  linarith only [h, mul_lt_mul_of_pos_left ht.2 Real.pi_pos]

private theorem scaleArg_mem {t s : ℝ} (ht : t ∈ Ioo 0 1) (hs : s ∈ Icc 0 2) :
    Real.pi * t / 2 * s ∈ Icc 0 Real.pi := by
  have hu := scaleArg_lt ht hs.2
  rw [mul_one] at hu
  exact ⟨mul_nonneg (half_pos (mul_pos Real.pi_pos ht.1)).le hs.1, hu.le⟩

private theorem scaleArg_le {t u s : ℝ} (htu : t ≤ u) (hs : 0 ≤ s) :
    Real.pi * t / 2 * s ≤ Real.pi * u / 2 * s :=
  mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left htu Real.pi_pos.le) zero_lt_two.le) hs

theorem antitoneOn_scaleFold (N : ℕ) {t : ℝ} (ht : t ∈ Ioo 0 1) :
    AntitoneOn (scaleFold N t) (Icc 0 2) := by
  intro x hx y hy hxy
  exact scaleKernel_antitoneOn N (scaleArg_mem ht hx) (scaleArg_mem ht hy)
    (mul_le_mul_of_nonneg_left hxy (half_pos (mul_pos Real.pi_pos ht.1)).le)

theorem scaleFold_le (N : ℕ) {t u s : ℝ} (ht : t ∈ Ioo 0 1) (hu : u ∈ Ioo 0 1)
    (htu : t ≤ u) (hs : s ∈ Icc 0 2) : scaleFold N u s ≤ scaleFold N t s :=
  scaleKernel_antitoneOn N (scaleArg_mem ht hs) (scaleArg_mem hu hs) (scaleArg_le htu hs.1)

private theorem hasDerivAt_scaleFold (N : ℕ) {t s : ℝ} (hs : 0 < s)
    (ha : Real.pi * t / 2 * s ∈ Ioo 0 Real.pi) :
    HasDerivAt (scaleFold N t) (-scaleSlope N (Real.pi * t / 2 * s) / s) s := by
  let a := Real.pi * t / 2
  have hlin : HasDerivAt (fun x : ℝ => a * x) a s := by
    simpa only [mul_one] using (hasDerivAt_id' s).const_mul a
  have he : -scaleSlope N (a * s) / s =
      (-(1 - Real.cos (a * s) ^ (2 * N)) / Real.sin (a * s)) * a := by
    rw [div_eq_iff hs.ne', scaleSlope]
    ring
  change HasDerivAt (scaleFold N t) (-scaleSlope N (a * s) / s) s
  rw [he]
  exact (hasDerivAt_scaleKernel N ha).comp s hlin

theorem eventually_scaleFold_gap {b : ℝ} (hb : b ∈ Ioo 0 1) :
    ∀ᶠ N : ℕ in atTop, ∀ t ∈ Ioo (0 : ℝ) b, ∀ u ∈ Ioo (0 : ℝ) b, t ≤ u →
      AntitoneOn (fun s => scaleFold N u s - scaleFold N t s) (Icc (0 : ℝ) 2) := by
  have hb' : Real.pi * b ∈ Ioo 0 Real.pi :=
    ⟨mul_pos Real.pi_pos hb.1, by simpa only [mul_one] using mul_lt_mul_of_pos_left hb.2 Real.pi_pos⟩
  filter_upwards [eventually_monotoneOn_scaleSlope hb'] with N hN
  intro t ht u hu htu
  have hm {v s : ℝ} (hv : v ∈ Ioo 0 b) (hs : s ∈ Ioo 0 2) :
      Real.pi * v / 2 * s ∈ Ioo 0 (Real.pi * b) :=
    ⟨mul_pos (half_pos (mul_pos Real.pi_pos hv.1)) hs.1, scaleArg_lt hv hs.2.le⟩
  have hd {v s : ℝ} (hv : v ∈ Ioo 0 b) (hs : s ∈ Ioo 0 2) :
      HasDerivAt (scaleFold N v) (-scaleSlope N (Real.pi * v / 2 * s) / s) s :=
    hasDerivAt_scaleFold N hs.1 ⟨(hm hv hs).1, (hm hv hs).2.trans hb'.2⟩
  refine antitoneOn_of_hasDerivWithinAt_nonpos
    (f' := fun s => -scaleSlope N (Real.pi * u / 2 * s) / s -
      -scaleSlope N (Real.pi * t / 2 * s) / s) (convex_Icc _ _)
    ((continuous_scaleFold N u).sub (continuous_scaleFold N t)).continuousOn ?_ ?_
  · intro s hs
    rw [interior_Icc] at hs
    exact ((hd hu hs).sub (hd ht hs)).hasDerivWithinAt
  · intro s hs
    rw [interior_Icc] at hs
    have h := hN (hm ht hs) (hm hu hs) (scaleArg_le htu hs.1.le)
    exact sub_nonpos.mpr (div_le_div_of_nonneg_right (neg_le_neg h) hs.1.le)

private theorem scaleKernel_pair (N : ℕ) (hN : 0 < N) {p q : ℝ}
    (hpq : 0 ≤ Real.cos p + Real.cos q) :
    Real.cos p + Real.cos q ≤ scaleKernel N p + scaleKernel N q := by
  induction N with
  | zero => exact (Nat.not_lt_zero _ hN).elim
  | succ N ih =>
    by_cases hz : N = 0
    · subst N
      simp [scaleKernel]
    have ho : Odd (2 * N + 1) := ⟨N, rfl⟩
    have h := ho.pow_le_pow.mpr (show -Real.cos p ≤ Real.cos q by linarith only [hpq])
    rw [ho.neg_pow] at h
    have hsum : 0 ≤ Real.cos p ^ (2 * N + 1) + Real.cos q ^ (2 * N + 1) := by
      linarith only [h]
    rw [scaleKernel_succ, add_add_add_comm, ← add_div]
    exact (ih (Nat.pos_of_ne_zero hz)).trans
      (le_add_of_nonneg_right (div_nonneg hsum (Nat.cast_nonneg _)))

theorem scaleFold_pos (N : ℕ) (hN : 0 < N) {t : ℝ} (ht : t ∈ Ioo 0 1) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1,
      ε ≤ scaleFold N t |x - y| + scaleFold N t |x + y| := by
  let a := Real.pi * t / 2
  have ha : 0 < a := half_pos (mul_pos Real.pi_pos ht.1)
  have hu : a < Real.pi / 2 := by
    unfold a
    linarith only [mul_lt_mul_of_pos_left ht.2 Real.pi_pos]
  have hc : 0 < Real.cos a := Real.cos_pos_of_mem_Ioo
    ⟨(neg_lt_zero.mpr Real.pi_div_two_pos).trans ha, hu⟩
  have hl (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) : Real.cos a ≤ Real.cos (a * x) :=
    Real.cos_le_cos_of_nonneg_of_le_pi (mul_nonneg ha.le hx.1)
      (by linarith only [hu, Real.pi_pos]) (by simpa only [mul_one] using
        mul_le_mul_of_nonneg_left hx.2 ha.le)
  have he (z : ℝ) : Real.cos (a * |z|) = Real.cos (a * z) := by
    rw [show a * |z| = |a * z| by rw [abs_mul, abs_of_nonneg ha.le], Real.cos_abs]
  have hε := mul_pos zero_lt_two (pow_pos hc 2)
  refine ⟨2 * Real.cos a ^ 2, hε, ?_⟩
  intro x hx y hy
  have h : 2 * Real.cos a ^ 2 ≤ Real.cos (a * |x - y|) + Real.cos (a * |x + y|) := by
    calc
      _ = 2 * (Real.cos a * Real.cos a) := by rw [pow_two]
      _ ≤ 2 * (Real.cos (a * x) * Real.cos (a * y)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul (hl x hx) (hl y hy) hc.le
          (hc.le.trans (hl x hx))) zero_lt_two.le
      _ = _ := by rw [he, he, mul_sub, mul_add, Real.cos_sub, Real.cos_add]; ring
  exact h.trans (scaleKernel_pair N hN (hε.le.trans h))

end SteklovOdd
