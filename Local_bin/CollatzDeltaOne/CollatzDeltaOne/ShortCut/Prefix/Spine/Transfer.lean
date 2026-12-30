import CollatzDeltaOne.ShortCut.Prefix.Spine.Block

/-! A positive limiting density forces a positive total of bounded-time
proportions in every sufficiently large block, even for odd starts. -/
namespace CollatzDeltaOne.ShortCut.Prefix
open Finset Filter Topology
set_option autoImplicit false
set_option maxHeartbeats 1300000

/-- An elementary rational lower bound. No logarithm is evaluated. -/
theorem drift_floor : (17:ℝ)/128 < drift := by
  unfold drift
  linarith only [log_three_elevenths]

private theorem prefix_upper (f : ℕ → ℝ) (b : ℝ)
    (h : ∀ᶠ j in atTop, f j ≤ b) :
    ∃ C : ℝ, ∀ᶠ n : ℕ in atTop, (∑ j ∈ range n, f j) ≤ C + (n:ℝ)*b := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 h
  refine ⟨(∑ j ∈ range N, f j) - (N:ℝ)*b, eventually_atTop.2 ⟨N,?_⟩⟩
  intro n hn
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [sum_range_add, Nat.cast_add]
  have hs : (∑ j ∈ range k, f (N+j)) ≤ ∑ _j ∈ range k, b :=
    sum_le_sum fun j _ => hN (N+j) (by omega)
  rw [sum_const, card_range, nsmul_eq_mul] at hs
  linarith only [hs]

/-- δ is the limiting share. The index r fixes the common time 32r,
including for the largest prefix at j = 16r. -/
theorem linear_blocks {δ : ℝ} (hd : 0 < δ) (hf : Tendsto share atTop (𝓝 δ)) :
    ∀ᶠ r : ℕ in atTop, δ * r ≤ blockSum allStarts r ∧ δ * r ≤ blockSum oddStarts r := by
  obtain ⟨A,ha,_,_,ht⟩ := CollatzDeltaOne.density_limit
  have he : δ * drift = A := (eq_div_iff drift_pos.ne').mp (tendsto_nhds_unique hf ht)
  have hlo : δ * (17/128) < A :=
    (mul_lt_mul_of_pos_left drift_floor hd).trans_eq he
  have hm : ∀ᶠ t : ℕ in atTop, -Inverse.mass t ≤ -(δ * (17/128)) := by
    filter_upwards [ha.eventually (lt_mem_nhds hlo)] with t h
    exact neg_le_neg (le_of_lt h)
  have hu : δ < δ * (17/16) := by linarith only [hd]
  have hdy : Tendsto (fun j : ℕ => share (2^j)) atTop (𝓝 δ) := hf.comp dyadic_cofinal
  have hs : ∀ᶠ j : ℕ in atTop, share (2^j) ≤ δ * (17/16) := by
    filter_upwards [hdy.eventually (gt_mem_nhds hu)] with j h
    exact le_of_lt h
  obtain ⟨C,hC⟩ := prefix_upper (fun t => -Inverse.mass t) _ hm
  obtain ⟨B,hB⟩ := prefix_upper (fun j => share (2^j)) _ hs
  obtain ⟨N,hN⟩ := eventually_atTop.1 hC
  obtain ⟨M,hM⟩ := exists_nat_gt ((C+B+4)*16 / δ)
  filter_upwards [hB, eventually_ge_atTop N, eventually_ge_atTop M,
    eventually_gt_atTop (0:ℕ)] with r hbr hn hmr hr
  have hc : (∑ t ∈ range (16*r), -Inverse.mass t) ≤
      C + ((16*r:ℕ):ℝ)*(-(δ * (17/128))) := hN (16*r) (by omega)
  rw [sum_neg_distrib, Nat.cast_mul, Nat.cast_ofNat] at hc
  have herr : (C+B+4)*16 < (r:ℝ)*δ :=
    (div_lt_iff₀ hd).mp (hM.trans_le (Nat.cast_le.mpr hmr))
  have hb : blockSum allStarts r ≤ blockSum oddStarts r + 2 := by
    have e : 32*r = (32*r-1)+1 := by omega
    unfold blockSum
    rw [e]
    exact parity_sum (32*r-1) r (15*r+1)
  have hw : δ * (r:ℝ) + 2 ≤ blockSum allStarts r := by
    linarith only [block_transfer r,hbr,hc,herr]
  constructor <;> linarith only [hw,hb]

/-- With one positive limiting density, both types of prefixes have a
successful fraction at least δ/16 in every sufficiently late block. -/
theorem block_index {c : Counter} {r : ℕ} {δ : ℝ}
    (hr : 0 < r) (hd : 0 < δ) (hs : δ * r ≤ blockSum c r) :
    ∃ j : ℕ, r ≤ j ∧ j ≤ 16*r ∧ δ / 16 ≤ fraction c (32*r) j := by
  by_contra hnone
  have ht (i : ℕ) (hi : i ∈ range (15*r+1)) :
      fraction c (32*r) (r+i) < δ / 16 := by
    have hlt := mem_range.mp hi
    exact lt_of_not_ge fun h => hnone ⟨r+i,by omega,by omega,h⟩
  have hlt : blockSum c r < ∑ _i ∈ range (15*r+1), δ/16 := by
    unfold blockSum
    exact sum_lt_sum (fun i hi => (ht i hi).le)
      ⟨0,mem_range.mpr (by omega),ht 0 (mem_range.mpr (by omega))⟩
  rw [sum_const, card_range, nsmul_eq_mul] at hlt
  have hlen : ((15*r+1:ℕ):ℝ) ≤ 16 * (r:ℝ) := by
    exact_mod_cast (show 15*r+1 ≤ 16*r by omega)
  have he := mul_le_mul_of_nonneg_right hlen (show 0 ≤ δ/16 by positivity)
  linarith only [hs,hlt,he]

end CollatzDeltaOne.ShortCut.Prefix
