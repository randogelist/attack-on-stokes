import CollatzDeltaOne.Single.Prefix.Spine.Paths.IncrementPeriod
import CollatzUniformPrefixBound.Spine.Parity
import CollatzUniformPrefixBound.Spine.Primitive

/-!
Group the exact period formula by the existing histogram entries. Each
entry of height h has at most 3^(t-h) positive representatives at rank
t+1, cancelling its factor 3^h. The signed histogram has total zero, so
its absolute mass is bounded by twice the one-sided discrepancy.
-/

namespace CollatzDeltaOne.Single.Prefix.Spine.Paths
open Finset
open ConditionalClosure.Reciprocal20
open ConditionalClosure.Reciprocal20.Periods
open CollatzUniformPrefixBound
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

namespace IncrementProof

private def signed (t : ℕ) (u : ℕ × ℕ) : ℝ :=
  3 * (restrictedCount t u : ℝ) - (fullCount t u : ℝ)

private theorem signed_eq (t : ℕ) (u : ℕ × ℕ) :
    signed t u =
      ∑ i ∈ (range (period t)).filter (fun i => entry t i = u), signal (i+1) := by
  unfold signed restrictedCount fullCount signal
  rw [sum_sub_distrib, ← sum_filter, sum_const, sum_const]
  simp only [nsmul_eq_mul, mul_one]
  ring

private theorem regroup (t : ℕ) (f : ℕ × ℕ → ℝ) :
    (∑ i ∈ range (period t), f (entry t i) * signal (i+1)) =
      ∑ u ∈ supportAt t, f u * signed t u := by
  symm
  calc
    _ = ∑ u ∈ supportAt t, ∑ i ∈ range (period t),
          if entry t i = u then f (entry t i) * signal (i+1) else 0 := by
      refine sum_congr rfl ?_
      intro u _
      rw [signed_eq, mul_sum, ← sum_filter]
      refine sum_congr rfl ?_
      intro i hi
      rw [(mem_filter.mp hi).2]
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl ?_
      intro i hi
      have hm : entry t i ∈ supportAt t := mem_image_of_mem (entry t) hi
      simp [hm]

private theorem signal_zero (k : ℕ) :
    (∑ i ∈ range (3*k), signal (i+1)) = 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ, show 3*k+3 = 3*k+1+1+1 by omega,
      sum_range_succ, sum_range_succ, sum_range_succ, ih]
    have h₁ : (3*k+1) % 3 ≠ 2 := by omega
    have h₂ : (3*k+1+1) % 3 = 2 := by omega
    have h₃ : (3*k+1+1+1) % 3 ≠ 2 := by omega
    simp only [signal, if_neg h₁, if_pos h₂, if_neg h₃]
    norm_num

private theorem signed_zero (t : ℕ) : (∑ u ∈ supportAt t, signed t u) = 0 := by
  have hg := regroup t (fun _ => 1)
  simp only [one_mul] at hg
  exact hg.symm.trans (signal_zero (2^t))

private theorem signed_abs (t : ℕ) :
    (∑ u ∈ supportAt t, |signed t u|) ≤ 2 * (discrepancy t : ℝ) := by
  calc
    _ ≤ ∑ u ∈ supportAt t, (2 * (Periods.excess t u : ℝ) - signed t u) := by
      refine sum_le_sum ?_
      intro u _
      have he : signed t u ≤ (Periods.excess t u : ℝ) := by
        have hn : 3 * restrictedCount t u ≤ Periods.excess t u + fullCount t u := by
          unfold Periods.excess
          omega
        unfold signed
        rw [sub_le_iff_le_add]
        exact_mod_cast hn
      have hp : 0 ≤ (Periods.excess t u : ℝ) := Nat.cast_nonneg _
      exact abs_le.mpr ⟨by linarith only [hp], by linarith only [he]⟩
    _ = _ := by
      rw [sum_sub_distrib, ← mul_sum, signed_zero, sub_zero, discrepancy, Nat.cast_sum]

private theorem stride_count (t h v : ℕ) (hh : h ≤ t) :
    ((Icc 1 (3^(t+1))).filter (fun y => y % stride h = v)).card ≤ 3^(t-h) := by
  let s := (Icc 1 (3^(t+1))).filter (fun y => y % stride h = v)
  let block (y : ℕ) := (y-1) / stride h
  have hs : 0 < stride h := by unfold stride; positivity
  have hi : Set.InjOn block (↑s : Set ℕ) := by
    intro a ha b hb he
    change a ∈ s at ha
    change b ∈ s at hb
    obtain ⟨ha',ea⟩ := mem_filter.mp ha
    obtain ⟨hb',eb⟩ := mem_filter.mp hb
    have pa := (mem_Icc.mp ha').1
    have pb := (mem_Icc.mp hb').1
    have hm : a-1 ≡ b-1 [MOD stride h] := by
      refine Nat.ModEq.add_right_cancel' 1 ?_
      rw [Nat.sub_add_cancel pa, Nat.sub_add_cancel pb]
      exact ea.trans eb.symm
    change (a-1) % stride h = (b-1) % stride h at hm
    change (a-1) / stride h = (b-1) / stride h at he
    have hu := Nat.mod_add_div (a-1) (stride h)
    rw [hm, he, Nat.mod_add_div] at hu
    omega
  have sub : s.image block ⊆ range (3^(t-h)) := by
    intro x hx
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
    obtain ⟨pa,ua⟩ := mem_Icc.mp (mem_filter.mp ha).1
    apply mem_range.mpr
    unfold block
    rw [Nat.div_lt_iff_lt_mul hs]
    have eq : 3^(t-h) * stride h = 3^(t+1) := by
      unfold stride
      rw [Nat.mul_comm 3 (3^h), ← Nat.mul_assoc, ← pow_add,
        Nat.sub_add_cancel hh, pow_succ]
    rw [eq]
    omega
  have hc := card_le_card sub
  rw [card_image_of_injOn hi, card_range] at hc
  exact hc

private theorem kernel_mass {t : ℕ} {u : ℕ × ℕ} (hu : u ∈ supportAt t) :
    (∑ y ∈ Icc 1 (3^(t+1)), kernel y u) ≤ (3 : ℝ)^t := by
  have hh : u.1 ≤ t := by
    obtain ⟨i,_,rfl⟩ := mem_image.mp hu
    exact recordOdds_le t (i+1)
  unfold kernel
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  calc
    _ ≤ (3 : ℝ)^(t-u.1) * 3^u.1 :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast stride_count t u.1 u.2 hh)
        (by positivity)
    _ = _ := by rw [← pow_add, Nat.sub_add_cancel hh]

private theorem pointwise (t y : ℕ) (hy : 0 < y) :
    (2 : ℝ)^(t+1) * |W (t+1) y - W t y| ≤
      ∑ u ∈ supportAt t, kernel y u * |signed t u| := by
  rw [← abs_of_pos (by positivity : 0 < (2 : ℝ)^(t+1)), ← abs_mul,
    period_sum t y hy, regroup t (kernel y)]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine le_of_eq (sum_congr rfl ?_)
  intro u _
  have hp : 0 ≤ kernel y u := by unfold kernel; split <;> positivity
  rw [abs_mul, abs_of_nonneg hp]

theorem mass_le (t : ℕ) :
    (2 : ℝ)^(t+1) * (∑ y ∈ Icc 1 (3^(t+1)), |W (t+1) y - W t y|) ≤
      3^t * (2 * (discrepancy t : ℝ)) := by
  rw [mul_sum]
  calc
    _ ≤ ∑ y ∈ Icc 1 (3^(t+1)), ∑ u ∈ supportAt t,
          kernel y u * |signed t u| :=
      sum_le_sum (fun y hy => pointwise t y (mem_Icc.mp hy).1)
    _ ≤ (3 : ℝ)^t * ∑ u ∈ supportAt t, |signed t u| := by
      rw [sum_comm, mul_sum]
      refine sum_le_sum ?_
      intro u hu
      rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right (kernel_mass hu) (abs_nonneg _)
    _ ≤ _ := mul_le_mul_of_nonneg_left (signed_abs t) (by positivity)

end IncrementProof

theorem increment : ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℕ, 1 ≤ t →
    (t : ℝ)^9 * avg (t+1) (fun y => |W (t+1) y - W t y|) ≤ C := by
  obtain ⟨L,hL,hjoint⟩ := joint_of_primitive 9 (primitive_decay (9+3))
  refine ⟨L / 3, by positivity, ?_⟩
  intro t ht
  have hd : (t : ℝ)^9 * (discrepancy t : ℝ) ≤ L * 2^t :=
    (mul_le_mul_of_nonneg_left (discrepancy_le_err t)
      (by positivity : 0 ≤ (t : ℝ)^9)).trans (hjoint t ht)
  let s := ∑ y ∈ Icc 1 (3^(t+1)), |W (t+1) y - W t y|
  change (t : ℝ)^9 * (s / 3^(t+1)) ≤ L / 3
  rw [← mul_div_assoc, div_le_div_iff₀ (by positivity : 0 < (3 : ℝ)^(t+1))
    (by norm_num : 0 < (3 : ℝ))]
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (2 : ℝ)^t)
  have hs : (2 : ℝ)^t * s ≤ 3^t * (discrepancy t : ℝ) := by
    have h : (2 : ℝ)^(t+1) * s ≤ 3^t * (2 * (discrepancy t : ℝ)) :=
      IncrementProof.mass_le t
    rw [pow_succ] at h
    apply le_of_mul_le_mul_left _ (by norm_num : (0 : ℝ) < 2)
    calc
      _ = (2 : ℝ)^t * 2 * s := by ac_rfl
      _ ≤ 3^t * (2 * (discrepancy t : ℝ)) := h
      _ = _ := by ac_rfl
  calc
    _ = ((t : ℝ)^9 * 3) * ((2 : ℝ)^t * s) := by ac_rfl
    _ ≤ ((t : ℝ)^9 * 3) * (3^t * (discrepancy t : ℝ)) :=
      mul_le_mul_of_nonneg_left hs (by positivity)
    _ = (3 : ℝ)^(t+1) * ((t : ℝ)^9 * (discrepancy t : ℝ)) := by
      rw [pow_succ (3 : ℝ) t]
      ac_rfl
    _ ≤ (3 : ℝ)^(t+1) * (L * 2^t) := mul_le_mul_of_nonneg_left hd (by positivity)
    _ = _ := by ac_rfl

end
end CollatzDeltaOne.Single.Prefix.Spine.Paths
