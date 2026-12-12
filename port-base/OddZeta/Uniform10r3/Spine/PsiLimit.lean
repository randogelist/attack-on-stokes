import OddZeta.PNT.Main
import OddZeta.Uniform10r3.Spine.Scale
import OddZeta.Uniform10r3.Spine.PsiRamp
import OddZeta.Uniform10r3.Spine.PsiTail
import OddZeta.Uniform10r3.Spine.RampSum

/-! The prime number theorem applies uniformly above the pole endpoint.
The floor error in each summand costs at most one. -/
noncomputable section
namespace UniformOddZeta.Distance
open Filter Topology

private theorem M_atTop : Tendsto (fun t => (M t : ℝ)) atTop atTop := by
  refine tendsto_atTop_mono (f := fun t : ℕ => (t : ℝ)) ?_ tendsto_natCast_atTop_atTop
  intro t
  exact_mod_cast (show t ≤ M t by unfold M; omega)

private theorem pole_atTop : Tendsto (fun t => (poleEnd t : ℝ)) atTop atTop := by
  refine tendsto_atTop_mono (f := fun t : ℕ => (t : ℝ)) ?_ tendsto_natCast_atTop_atTop
  intro t
  exact_mod_cast (show t ≤ poleEnd t by unfold poleEnd; omega)

private theorem pole_scale (t : ℕ) : (poleEnd t : ℝ) = d * M t := by
  unfold poleEnd d M
  push_cast
  ring

theorem psi_pole_limit :
    Tendsto (fun t => Chebyshev.psi (poleEnd t) / (M t : ℝ)) atTop (𝓝 d) := by
  have h := (OddZeta.tendsto_psi_div_atTop.comp pole_atTop).mul_const d
  rw [one_mul] at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop 1] with t ht
  have hp : (poleEnd t : ℝ) ≠ 0 := by
    exact_mod_cast (show poleEnd t ≠ 0 by unfold poleEnd; omega)
  have hm : (M t : ℝ) ≠ 0 := by exact_mod_cast (show M t ≠ 0 by unfold M; omega)
  change Chebyshev.psi (poleEnd t) / (poleEnd t : ℝ) * d = _
  rw [div_mul_eq_mul_div, div_eq_div_iff hp hm, mul_assoc, ← pole_scale t]

private theorem psi_above_pole (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ t : ℕ in atTop, ∀ y : ℕ, poleEnd t ≤ y →
      |Chebyshev.psi (y : ℝ) - (y : ℝ)| ≤ ε * (y : ℝ) := by
  obtain ⟨X, hX⟩ := Metric.tendsto_atTop.mp OddZeta.tendsto_psi_div_atTop ε he
  filter_upwards [pole_atTop.eventually (eventually_ge_atTop X),
    eventually_ge_atTop 1] with t ht ht1
  intro y hy
  have hy0 : 0 < (y : ℝ) := by
    exact_mod_cast (show 0 < y by unfold poleEnd at hy; omega)
  have hx : X ≤ (y : ℝ) := le_trans ht (by exact_mod_cast hy)
  have hh := hX y hx
  have heq : Chebyshev.psi (y : ℝ) / (y : ℝ) - 1 =
      (Chebyshev.psi (y : ℝ) - (y : ℝ)) / (y : ℝ) := by
    rw [sub_div, div_self hy0.ne']
  rw [Real.dist_eq, heq, abs_div, abs_of_pos hy0] at hh
  exact ((div_lt_iff₀ hy0).mp hh).le

private theorem length_limit (N : ℕ → ℕ) (T : ℝ) (k : ℕ)
    (hN : Tendsto (fun t => (N t : ℝ) / (M t : ℝ)) atTop (𝓝 T)) :
    Tendsto (fun t => (↑(N t - k * poleEnd t : ℕ) : ℝ) / (M t : ℝ))
      atTop (𝓝 (max (T - (k : ℝ) * d) 0)) := by
  have hz : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0) := tendsto_const_nhds
  apply ((hN.sub_const ((k : ℝ) * d)).max hz).congr'
  filter_upwards [M_atTop.eventually (eventually_gt_atTop 0)] with t ht
  have hm : 0 < (M t : ℝ) := ht
  change max ((N t : ℝ) / (M t : ℝ) - (k : ℝ) * d) 0 = _
  have he : (N t : ℝ) / (M t : ℝ) - (k : ℝ) * d =
      ((N t : ℝ) - (k : ℝ) * poleEnd t) / (M t : ℝ) := by
    rw [pole_scale, ← mul_assoc, sub_div, mul_div_cancel_right₀ _ hm.ne']
  rw [he]
  rcases le_total (k * poleEnd t) (N t) with h | h
  · have hh : (k : ℝ) * poleEnd t ≤ (N t : ℝ) := by exact_mod_cast h
    rw [max_eq_left (div_nonneg (sub_nonneg.mpr hh) hm.le), Nat.cast_sub h, Nat.cast_mul]
  · have hh : (N t : ℝ) ≤ (k : ℝ) * poleEnd t := by exact_mod_cast h
    rw [max_eq_right (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hh) hm.le),
      Nat.sub_eq_zero_of_le h, Nat.cast_zero, zero_div]

theorem tail_limit (N : ℕ → ℕ) (T : ℝ) (k : ℕ) (hk : 0 < k)
    (hN : Tendsto (fun t => (N t : ℝ) / (M t : ℝ)) atTop (𝓝 T))
    (hB : ∀ᶠ t in atTop, N t ≤ 3 * M t) :
    Tendsto (fun t => tail (poleEnd t) k (N t) / (M t : ℝ)^2)
      atTop (𝓝 ((max (T - (k : ℝ) * d) 0)^2 / (2 * (k : ℝ)))) := by
  let X (t : ℕ) := (↑(N t - k * poleEnd t : ℕ) : ℝ)
  let R (t : ℕ) := X t * (X t - 1) / (2 * (k : ℝ)) / (M t : ℝ)^2
  have hr : Tendsto R atTop (𝓝 ((max (T - (k : ℝ) * d) 0)^2 / (2 * (k : ℝ)))) := by
    have hx := length_limit N T k hN
    have hz : Tendsto (fun t => 1 / (M t : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop M_atTop
    have hh := (hx.mul (hx.sub hz)).div_const (2 * (k : ℝ))
    rw [sub_zero, ← pow_two] at hh
    apply hh.congr'
    refine Eventually.of_forall fun t => ?_
    change (X t / (M t : ℝ)) * (X t / (M t : ℝ) - 1 / (M t : ℝ)) /
      (2 * (k : ℝ)) = R t
    unfold R
    simp only [div_eq_mul_inv, ← inv_pow]
    ring
  have herr : Tendsto (fun t => tail (poleEnd t) k (N t) / (M t : ℝ)^2 - R t)
      atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε he
    filter_upwards [hB, psi_above_pole (ε / 40) (by positivity),
      M_atTop.eventually (eventually_gt_atTop (6 / ε))] with t hb hp ht
    have hn : (N t : ℝ) ≤ 3 * (M t : ℝ) := by exact_mod_cast hb
    have hm : 0 < (M t : ℝ) := lt_trans (by positivity : 0 < 6 / ε) ht
    have hlarge : 6 < (M t : ℝ) * ε := (div_lt_iff₀ he).mp ht
    have hs := psi_ramp (poleEnd t) k (N t) hk (ε / 40) (by positivity) hp
    rw [ramp_sum (poleEnd t) k (N t) hk] at hs
    have hm2 : 0 < (M t : ℝ)^2 := by positivity
    unfold R X
    rw [Real.dist_eq, sub_zero, ← sub_div, abs_div, abs_of_pos hm2,
      div_lt_iff₀ hm2, tail_eq (poleEnd t) k (N t) hk]
    refine hs.trans_lt ?_
    have hb' : (N t : ℝ) * (2 * (ε / 40) * (N t : ℝ) + 1) ≤
        (3 * (M t : ℝ)) * (2 * (ε / 40) * (3 * (M t : ℝ)) + 1) :=
      mul_le_mul hn (add_le_add (mul_le_mul_of_nonneg_left hn (by positivity)) le_rfl)
        (by positivity) (by positivity)
    refine hb'.trans_lt ?_
    linarith only [mul_lt_mul_of_pos_left hlarge hm, hm]
  simpa only [sub_add_cancel, zero_add] using herr.add hr

end UniformOddZeta.Distance
