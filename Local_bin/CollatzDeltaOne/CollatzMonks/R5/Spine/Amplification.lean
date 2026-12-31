import CollatzMonks.R5.Spine.Shell
import CollatzMonks.R3.Spine.Native
import CollatzDeltaOne.PrimeTransfer.Component.OrdinaryGap

namespace CollatzMonks.R5
open Filter CollatzDeltaOne
set_option maxHeartbeats 800000

noncomputable def floorFrac (m : ℕ) : ℝ :=
  (3 + 2 * share (2*q m) + 4 * share (4*q m) -
    share (q m) - 8 * share (8*q m)) / 3

lemma weighted (n : ℕ) (hn : 0 < n) :
    (n : ℝ) * share n = (A n : ℝ) := by
  have hp : (0 : ℝ) < n := by exact_mod_cast hn
  rw [R3.count_eq]
  unfold share hit
  field_simp

lemma floor_le (m T : ℕ) : floorFrac m ≤ frac m T := by
  have hq : 0 < q m := by unfold q; positivity
  have hp : (0 : ℝ) < q m := by exact_mod_cast hq
  have h1 := weighted (q m) hq
  have h2 := weighted (2*q m) (by omega)
  have h4 := weighted (4*q m) (by omega)
  have h8 := weighted (8*q m) (by omega)
  have hb : (3:ℝ)*q m + A (2*q m) + A (4*q m) ≤
      (A (q m) : ℝ) + A (8*q m) + J m T := by
    exact_mod_cast shell_bound m T
  push_cast at h2 h4 h8
  unfold floorFrac frac
  apply (le_div_iff₀ (by positivity : (0:ℝ) < 3*(q m : ℝ))).mpr
  linarith only [h1,h2,h4,h8,hb]

lemma q_large : Tendsto q atTop atTop := by
  have h : ∀ i : ℕ, i < 2^i := by
    intro i
    induction i with
    | zero => norm_num
    | succ i ih => rw [pow_succ]; omega
  apply tendsto_atTop.2
  intro b
  filter_upwards [eventually_ge_atTop (b+2)] with m hm
  unfold q
  have := h (m-2)
  omega

lemma floor_limit {δ : ℝ} (hd : Tendsto share atTop (nhds δ)) :
    Tendsto floorFrac atTop (nhds (1-δ)) := by
  have hs (c : ℕ) (hc : 0 < c) :
      Tendsto (fun m => share (c*q m)) atTop (nhds δ) := by
    have hg : Tendsto (fun m => c*q m) atTop atTop := by
      apply tendsto_atTop.2
      intro b
      filter_upwards [tendsto_atTop.1 q_large b] with m hm
      exact hm.trans (by simpa using Nat.mul_le_mul_right (q m) (show 1 ≤ c from hc))
    exact hd.comp hg
  have h1 : Tendsto (fun m => share (q m)) atTop (nhds δ) := hd.comp q_large
  have h3 : Tendsto (fun _ : ℕ => (3:ℝ)) atTop (nhds 3) := tendsto_const_nhds
  have h := ((((h3.add ((hs 2 (by decide)).const_mul 2)).add
    ((hs 4 (by decide)).const_mul 4)).sub h1).sub
    ((hs 8 (by decide)).const_mul 8)).div_const 3
  rw [show (1:ℝ)-δ = (3+2*δ+4*δ-δ-8*δ)/3 by ring]
  exact h

/-- Each permanent failure forces a positive fraction of the progression
shell to miss every deadline, eventually in m. The constant is uniform. -/
theorem linear_amplification :
    ∃ D : ℕ, 0 < D ∧ ∀ n : ℕ, 0 < n → ¬ Hit n →
      ∀ᶠ m in atTop, ∀ T : ℕ, 1 < (D:ℝ)*n*frac m T := by
  obtain ⟨C₀,hC,hgap⟩ := PrimeTransfer.Component.uniform_gap
  obtain ⟨δ,_,_,ht⟩ := prefix_limit
  have hd : Tendsto share atTop (nhds δ) := ht
  refine ⟨2*C₀,by omega,?_⟩
  intro n hn hf
  have hbad : ¬ CollatzDensity.OrdinaryTerminates n := by
    rintro ⟨t,he⟩
    rw [R3.orbit_eq] at he
    exact hf ⟨t,he⟩
  have hg := hgap δ hd n hn hbad
  let c : ℝ := ((2*C₀ : ℕ) : ℝ) * n
  have hc : 0 < c := by unfold c; positivity
  have hbig : 1 < c*(1-δ) := by
    unfold c
    push_cast
    linarith only [hg]
  have hl := (floor_limit hd).const_mul c
  filter_upwards [(tendsto_order.1 hl).1 1 hbig] with m hm
  intro T
  exact lt_of_lt_of_le hm (mul_le_mul_of_nonneg_left (floor_le m T) hc.le)

end CollatzMonks.R5
