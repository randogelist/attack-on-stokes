import RHRedWeakPNT.M40.Bounds
import RHRedWeakPNT.M40.Exchange
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-! Compact moments of the elementary correction for even real samples.
The shifted series is cancelled on finite ranges before passing to the limit. -/
set_option autoImplicit false
set_option maxHeartbeats 3000000
noncomputable section

namespace GPArithmetic.M40.BridgeDraft

open GPArithmetic.M40.RR Filter MeasureTheory
open scoped Topology

private structure Eval (n : ℕ) (f : ℝ → ℝ) (c : ℝ) : Prop where
  cont : ContinuousOn f (Set.Icc 0 1)
  value : moment f n = c

namespace Eval

variable {n : ℕ} {f g : ℝ → ℝ} {a b : ℝ}

private theorem integrable (h : Eval n f a) :
    IntervalIntegrable (fun x => x ^ n * f x) volume 0 1 :=
  ((continuous_id.pow n).continuousOn.mul h.cont).intervalIntegrable_of_Icc zero_le_one

private theorem add (h : Eval n f a) (h' : Eval n g b) :
    Eval n (fun x => f x + g x) (a + b) := by
  refine ⟨h.cont.add h'.cont, ?_⟩
  rw [← h.value, ← h'.value]
  simp only [moment, mul_add]
  exact intervalIntegral.integral_add h.integrable h'.integrable

private theorem sub (h : Eval n f a) (h' : Eval n g b) :
    Eval n (fun x => f x - g x) (a - b) := by
  refine ⟨h.cont.sub h'.cont, ?_⟩
  rw [← h.value, ← h'.value]
  simp only [moment, mul_sub]
  exact intervalIntegral.integral_sub h.integrable h'.integrable

private theorem scale (h : Eval n f a) (c : ℝ) :
    Eval n (fun x => c * f x) (c * a) := by
  refine ⟨continuousOn_const.mul h.cont, ?_⟩
  rw [← h.value, moment, moment, ← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_congr fun x _ => mul_left_comm _ _ _

private theorem mono (n p : ℕ) :
    Eval n (fun x => x ^ p) (1 / ((n : ℝ) + p + 1)) := by
  refine ⟨(continuous_id.pow p).continuousOn, ?_⟩
  simp only [moment, ← pow_add, integral_pow, one_pow, zero_pow (Nat.succ_ne_zero _),
    sub_zero, Nat.cast_add]

/-- Substitution by x ↦ x^(m+1) computes the logarithmic moment even at the
endpoint zero, since the substituted integrand is integrated on the open interval. -/
private theorem log_integral (m : ℕ) :
    (∫ x in (0 : ℝ)..1, x ^ m * Real.log x) = -1 / ((m : ℝ) + 1)^2 := by
  have he := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg
    (a := 0) (b := 1) (f := fun t : ℝ => t^(m+1))
    (f' := fun t : ℝ => ((m : ℝ)+1) * t^m) (g := Real.log)
    (by fun_prop)
    (fun t _ => by simpa using hasDerivAt_pow (m+1) t)
    (fun t ht => by
      have ht0 : 0 < t := by simpa using ht.1
      positivity)
  rw [zero_pow (Nat.succ_ne_zero m), one_pow, integral_log_from_zero, Real.log_one,
    mul_zero, zero_sub] at he
  have h : ((m : ℝ) + 1)^2 * (∫ x in (0 : ℝ)..1, x ^ m * Real.log x) = -1 := by
    rw [← intervalIntegral.integral_const_mul, ← he]
    apply intervalIntegral.integral_congr
    intro x _
    simp only [Function.comp_apply, Real.log_pow, Nat.cast_add, Nat.cast_one]
    ring
  exact (eq_div_iff (by positivity : ((m : ℝ)+1)^2 ≠ 0)).mpr ((mul_comm _ _).trans h)

private theorem monolog (n p : ℕ) (hp : 0 < p) :
    Eval n (fun x => x ^ p * Real.log x) (-1 / ((n : ℝ) + p + 1)^2) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
    simpa only [pow_succ, mul_assoc] using
      ((continuous_id.pow j).mul Real.continuous_mul_log).continuousOn
        (s := Set.Icc (0 : ℝ) 1)
  · simp only [moment, ← mul_assoc, ← pow_add, log_integral, Nat.cast_add]

end Eval

private def corePart (q : ℕ) [NeZero q] (x : ℝ) : ℝ :=
  1/2 * x^1 + (b q - k q) * x^2 - k q * (x^2 * Real.log x) +
    (oddCount q - Bstar q) * x^3 - oddCount q * (x^3 * Real.log x)

private def coreValue (q : ℕ) [NeZero q] (s : ℝ) : ℝ :=
  1/2 * (1/(s-1)) + (b q - k q) * (1/s) - k q * (-1/s^2) +
    (oddCount q - Bstar q) * (1/(s+1)) - oddCount q * (-1/(s+1)^2)

private theorem core_moment (q : ℕ) [NeZero q] (n : ℕ) :
    Eval (2*n+1) (corePart q) (coreValue q (shift (n+1))) := by
  let m := 2*n+1
  have h1 := (Eval.mono m 1).scale (1/2)
  have h2 := (Eval.mono m 2).scale (b q - k q)
  have h3 := (Eval.monolog m 2 (by decide)).scale (k q)
  have h4 := (Eval.mono m 3).scale (oddCount q - Bstar q)
  have h5 := (Eval.monolog m 3 (by decide)).scale (oddCount q)
  have h := ((((h1.add h2).sub h3).add h4).sub h5)
  refine ⟨h.cont, h.value.trans ?_⟩
  unfold coreValue m shift
  push_cast
  ring

private def tPart (q a : ℕ) (x : ℝ) : ℝ :=
  parity q (a+2) / (((a : ℝ)+2) * ((a : ℝ)+1)) * (x^3 - x^(a+4))

private theorem tPart_bound (q a : ℕ) (x : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    ‖tPart q a x‖ ≤ d q / (((a : ℝ)+2) * ((a : ℝ)+1)) := by
  have h0 : 0 ≤ x^3 - x^(a+4) := sub_nonneg.mpr
    (pow_le_pow_of_le_one hx.1 hx.2 (by omega))
  have h1 : x^3 - x^(a+4) ≤ 1 :=
    (sub_le_self _ (pow_nonneg hx.1 _)).trans (pow_le_one₀ hx.1 hx.2)
  have hp := parity_nonneg q (a+2)
  unfold tPart
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  exact (mul_le_of_le_one_right (by positivity) h1).trans
    (div_le_div_of_nonneg_right (parity_le q (a+2)) (by positivity))

private theorem elementary_split (q : ℕ) [NeZero q] :
    Eprof q = fun x => corePart q x + ∑' a : ℕ, tPart q a x := by
  funext x
  have ht : x^3 * tail q x⁻¹ = ∑' a : ℕ, tPart q a x := by
    unfold tail
    rw [← tsum_mul_left]
    refine tsum_congr fun a => ?_
    unfold tPart parity
    rw [inv_inv, show a+4 = (a+1)+3 by omega, pow_add x (a+1) 3]
    ring
  rw [← ht]
  simp only [Eprof, corePart, remTerm, Real.log_inv]
  by_cases hx : x = 0
  · simp [hx]
  · field_simp
    ring

private def edge (q a : ℕ) : ℝ :=
  parity q (a+2) / ((a : ℝ)+2)

private theorem shift_period (q a n : ℕ) :
    parity q (a + shift (n+1) + 2) = parity q (a+2) := by
  have he : Even (a + shift (n+1) + 2) ↔ Even (a+2) := by
    simp only [Nat.even_iff, shift]
    omega
  unfold parity
  simp only [he]

private theorem tPart_moment (q a n : ℕ) :
    let s : ℝ := shift (n+1)
    s*(s+1) * moment (tPart q a) (2*n+1) = edge q a - edge q (a+shift (n+1)) := by
  let m := 2*n+1
  have h := ((Eval.mono m 3).sub (Eval.mono m (a+4))).scale
    (parity q (a+2) / (((a : ℝ)+2) * ((a : ℝ)+1)))
  have ht := h.value
  change moment (tPart q a) (2*n+1) = _ at ht
  dsimp only
  rw [ht]
  unfold edge
  rw [shift_period]
  unfold m shift
  push_cast
  field_simp
  ring

private theorem edge_tendsto (q i : ℕ) :
    Tendsto (fun N => edge q (N+i)) atTop (𝓝 0) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (tendsto_const_nhds (x := (0 : ℝ)))
    (tendsto_const_div_atTop_nhds_zero_nat (d q))
  · filter_upwards with N
    exact div_nonneg (parity_nonneg _ _) (by positivity)
  · filter_upwards [eventually_gt_atTop (0 : ℕ)] with N hN
    have hN' : 0 < (N : ℝ) := by exact_mod_cast hN
    exact (div_le_div_of_nonneg_right (parity_le q (N+i+2))
      (show 0 ≤ ((N+i : ℕ) : ℝ)+2 by positivity)).trans
        (div_le_div_of_nonneg_left (d_nonneg q) hN'
          (by push_cast; linarith [Nat.cast_nonneg (α := ℝ) i]))

private theorem edge_cancel (q r N : ℕ) :
    (∑ a ∈ Finset.range N, (edge q a - edge q (a+r))) =
      (∑ i ∈ Finset.range r, edge q i) - ∑ i ∈ Finset.range r, edge q (N+i) := by
  have h := Finset.sum_range_add (edge q) r N
  rw [Nat.add_comm r N, Finset.sum_range_add] at h
  rw [Finset.sum_sub_distrib]
  have he : (∑ a ∈ Finset.range N, edge q (a+r)) =
      ∑ a ∈ Finset.range N, edge q (r+a) :=
    Finset.sum_congr rfl fun a _ => by rw [Nat.add_comm a r]
  rw [he]
  linarith only [h]

private theorem edge_limit (q r : ℕ) :
    Tendsto (fun N => ∑ a ∈ Finset.range N, (edge q a - edge q (a+r)))
      atTop (𝓝 (∑ i ∈ Finset.range r, edge q i)) := by
  have h := tendsto_finsetSum (f := fun i N => edge q (N+i)) (a := fun _ => (0 : ℝ))
    (Finset.range r) (fun i _ => edge_tendsto q i)
  simp only [Finset.sum_const_zero] at h
  simp_rw [edge_cancel]
  simpa only [sub_zero] using
    (tendsto_const_nhds (x := ∑ i ∈ Finset.range r, edge q i)).sub h

private theorem tail_moment (q n : ℕ) :
    let s : ℝ := shift (n+1)
    Eval (2*n+1) (fun x => ∑' a : ℕ, tPart q a x)
      ((∑ i ∈ Finset.range (shift (n+1)), edge q i) / (s*(s+1))) := by
  let s : ℝ := shift (n+1)
  have hs : 0 < s := by unfold s shift; positivity
  obtain ⟨hc, hm⟩ := profile_sum (tPart q) _ (fun i => by unfold tPart; fun_prop)
    (majorant q).summable (tPart_bound q)
  refine ⟨hc, ?_⟩
  apply (eq_div_iff (by positivity : s*(s+1) ≠ 0)).mpr
  rw [mul_comm]
  have h : HasSum (fun a => edge q a - edge q (a+shift (n+1)))
      (s*(s+1) * moment (fun x => ∑' a : ℕ, tPart q a x) (2*n+1)) :=
    ((hm (2*n+1)).mul_left (s*(s+1))).congr_fun (fun a => (tPart_moment q a n).symm)
  exact tendsto_nhds_unique h.tendsto_sum_nat (edge_limit q (shift (n+1)))

private def pairTerm (q i : ℕ) : ℝ :=
  evenCount q / (2*(i : ℝ)+2) + oddCount q / (2*(i : ℝ)+3)

private theorem edge_pair (q i : ℕ) :
    edge q (2*i) + edge q (2*i+1) = pairTerm q i := by
  have he : Even (2*i+2) := ⟨i+1, by omega⟩
  have ho : ¬ Even (2*i+1+2) := by rintro ⟨j,hj⟩; omega
  simp only [edge, parity, if_pos he, if_neg ho, pairTerm]
  push_cast
  ring

private theorem edge_pairs (q r : ℕ) :
    (∑ i ∈ Finset.range (2*r), edge q i) = ∑ i ∈ Finset.range r, pairTerm q i := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [show 2*(r+1) = 2*r+1+1 by omega, Finset.sum_range_succ, Finset.sum_range_succ,
      ih, Finset.sum_range_succ, add_assoc, edge_pair]

private theorem edge_total (q n : ℕ) :
    let s : ℝ := shift (n+1)
    (∑ i ∈ Finset.range (shift (n+1)), edge q i) =
      (∑ i ∈ Finset.range (n+1), pairTerm q i) + (evenCount q / s + oddCount q / (s+1)) := by
  change (∑ i ∈ Finset.range (shift (n+1)), edge q i) = _
  rw [show shift (n+1) = 2*((n+1)+1) by unfold shift; omega,
    edge_pairs, Finset.sum_range_succ]
  unfold pairTerm
  push_cast
  ring

private theorem core_algebra (s e o j w z p : ℝ) (hs : 1 < s) :
    1/2 * (1/(s-1)) + (z + j/2 - 5/2 - o - (1-e)) * (1/s) -
        (1-e) * (-1/s^2) + (o - ((j+w)/2 - 3 + e)) * (1/(s+1)) -
        o * (-1/(s+1)^2) + (p + (e/s + o/(s+1))) / (s*(s+1)) =
      (j/2 + 1/s + 1/(s-1) - 3/2 + p) / (s*(s+1)) + z/s - (w/2)/(s+1) := by
  have h0 : 0 < s := zero_lt_one.trans hs
  have h1 : 0 < s-1 := sub_pos.mpr hs
  field_simp
  ring

private theorem elementary_moment (q : ℕ) [NeZero q] (n : ℕ) :
    let s : ℝ := shift (n+1)
    Eval (2*n+1) (Eprof q)
      (arch q (n+1) / (s*(s+1)) + u q / s - (W q / 2) / (s+1)) := by
  have h := (core_moment q n).add (tail_moment q n)
  rw [elementary_split]
  refine ⟨h.cont, h.value.trans ?_⟩
  rw [edge_total]
  have hs : (1 : ℝ) < shift (n+1) := by
    exact_mod_cast (show 1 < shift (n+1) by unfold shift; omega)
  exact core_algebra _ (evenCount q) (oddCount q) (J q) (W q) (u q)
    (∑ i ∈ Finset.range (n+1), pairTerm q i) hs

theorem elementary_profile (q : ℕ) [NeZero q] (hq : 2 ≤ q) :
    ContinuousOn (Eprof q) (Set.Icc 0 1) ∧
    ∀ n : ℕ, let s : ℝ := shift (n+1)
             moment (Eprof q) (2*n+1) =
               arch q (n+1) / (s*(s+1)) + u q / s - (W q / 2) / (s+1) := by
  exact ⟨(elementary_moment q 0).cont, fun n => (elementary_moment q n).value⟩

end GPArithmetic.M40.BridgeDraft
end
