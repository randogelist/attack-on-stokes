import CollatzDeltaOne.Single.Prefix.Spine.Arithmetic
import CollatzDeltaOne.Prefix
import CollatzDeltaOne.Single.Prefix.Spine.Clock
import CollatzDeltaOne.Single.Prefix.Spine.Budget
import CollatzDeltaOne.Single.Prefix.Spine.Shell

/-! A logarithmic ordinary clock from the r7 uniform tail and mass limit.
The argument in this module is independent of the new positivity proof. -/
namespace CollatzDeltaOne.Single.Prefix
open Filter Topology
set_option autoImplicit false
set_option maxHeartbeats 1400000

private theorem drift_eighth : (1:ℝ)/8 ≤ drift := by
  have h := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < (4/3:ℝ)⁻¹)
  rw [Real.log_inv, show (4/3 : ℝ)⁻¹ = 3/4 by norm_num] at h
  unfold drift
  linarith only [h]

/-- At every large cutoff and every large depth the retained parents
supply at least 15δ/128 more reciprocal weight at the doubled cutoff. -/
private theorem growth {δ : ℝ} (hd : 0 < δ) (ht : Tendsto share atTop (𝓝 δ)) :
    ∃ B N : ℕ, ∀ b t : ℕ, B ≤ b → N ≤ t →
      low b t + 15*(δ/128) ≤ low (2*b) (t+1) := by
  obtain ⟨A,hA,_,_,hl⟩ := density_limit
  have ha : δ * drift = A :=
    (eq_div_iff drift_pos.ne').mp (tendsto_nhds_unique ht hl)
  have he : δ/8 ≤ A := by
    rw [← ha, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left (by simpa only [one_div] using drift_eighth) hd.le
  have hε : 0 < δ/256 := by positivity
  obtain ⟨B,hB⟩ := Inverse.uniform_of_shell shell_mix (δ/256) hε
  obtain ⟨N,hN⟩ := eventually_atTop.1
    (hA.eventually (lt_mem_nhds (sub_lt_self A hε)))
  refine ⟨max B 2,N,?_⟩
  intro b t hb hn
  have hu := (abs_lt.mp (hB b ((le_max_left _ _).trans hb) t)).2
  have hm : A - δ/256 < Inverse.mass t := hN t hn
  have hf := flux b t ((le_max_right _ _).trans hb)
  exact Arithmetic.retained he hm hu hf

/-- Integer coefficients throughout the depth induction. One step
supplies 15 units, costs less than 6, and therefore retains 9. -/
private theorem force_hits {u : ℝ} {k b X : ℕ}
    (hu : 0 < u) (hk : 0 < k) (hb : 0 < b) (hx : 2*b ≤ X) (hx' : X ≤ 3*b)
    (hcap : low b (k+63*k) ≤ 544*u*(k:ℝ))
    (hg : ∀ t : ℕ, k ≤ t → low b t + 15*u ≤ low (2*b) (t+1)) :
    2*u*(X:ℝ) ≤ ((witnessed X (128*k)).card : ℝ) := by
  by_contra! hsmall
  have hxR : (X:ℝ) ≤ 3*(b:ℝ) := by exact_mod_cast hx'
  have hf := Arithmetic.charge hu (Nat.cast_pos.mpr hb : (0:ℝ) < b) hxR hsmall
  have step (t : ℕ) (h₁ : k ≤ t) (h₂ : t < k+63*k) :
      low b t + 9*u ≤ low b (t+1) :=
    Arithmetic.advance (hg t h₁) (low_step b t X (128*k) hb hx (Arithmetic.time h₂)) hf
  have accum (j : ℕ) (hj : j ≤ 63*k) :
      (j:ℝ) * (9*u) ≤ low b (k+j) := by
    induction j with
    | zero => simpa only [Nat.cast_zero, zero_mul, Nat.add_zero] using low_nonneg b k
    | succ j ih =>
      have hs := step (k+j) (Nat.le_add_right _ _) (by omega)
      rw [Nat.add_succ, Nat.cast_succ, add_mul, one_mul]
      exact (add_le_add (ih ((Nat.le_succ j).trans hj)) le_rfl).trans hs
  have htotal := (accum (63*k) le_rfl).trans hcap
  rw [Nat.cast_mul, Nat.cast_ofNat] at htotal
  exact (not_lt_of_ge htotal) (Arithmetic.gap hu (Nat.cast_pos.mpr hk))

/-- No effectivity of the threshold is assumed. The clock itself is fixed. -/
theorem deadline_of_limit {δ : ℝ} (hd : 0 < δ) (ht : Tendsto share atTop (𝓝 δ)) :
    ∀ᶠ X : ℕ in atTop, δ*(X:ℝ)/64 ≤ ((witnessed X (deadline X)).card : ℝ) := by
  obtain ⟨B,N,hg⟩ := growth hd ht
  obtain ⟨C,_,hb⟩ := low_budget hd ht
  let u := δ/128
  have hu : 0 < u := by unfold u; positivity
  have hp : 0 < 32*u := by positivity
  obtain ⟨J,hJ⟩ := exists_nat_ge (C/(32*u))
  filter_upwards [eventually_ge_atTop (2*B+2),
    eventually_ge_atTop (2^(N+J+1) : ℕ)] with X hx hpow
  let k := Nat.log 2 X
  have hlarge : N+J+1 ≤ k := Nat.le_log_of_pow_le (by decide : 1 < 2) hpow
  have htop : X < 2^(k+1) := Nat.lt_pow_succ_log_self (by decide : 1 < 2) X
  obtain ⟨hb₀,hB,hx₁,hx₂,hsize⟩ := Arithmetic.cut hx htop
  have hj : (J:ℝ) ≤ k := Nat.cast_le.mpr (by omega : J ≤ k)
  have hc : C ≤ 32*(δ/128)*(k:ℝ) := by
    rw [mul_comm (32*(δ/128)) (k:ℝ)]
    exact (div_le_iff₀ hp).mp (hJ.trans hj)
  have hcap := (hb k (X/2) (k+63*k) hsize).trans (Arithmetic.ceiling hc)
  have hn : N ≤ k := by omega
  rw [Arithmetic.target]
  exact force_hits (k := k) hu (by omega) hb₀ hx₁ hx₂ hcap
    (fun t h => hg (X/2) t hB (hn.trans h))

end CollatzDeltaOne.Single.Prefix
