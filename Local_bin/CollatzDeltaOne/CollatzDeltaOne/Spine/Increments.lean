import CollatzDeltaOne.Spine.Limit

/-!
BX17 with bounded local increments. Apply the bounded theorem to a
single difference D. Along n upward and m downward shifts the increment
of f is (n-m)D up to o(1). The shift itself can stay in [0,1] while
n-m becomes arbitrarily large, so D must vanish in the limit.
-/

namespace CollatzDeltaOne.Limit

open Filter
open scoped Topology

set_option autoImplicit false
set_option maxHeartbeats 1000000

private theorem translated_top (t : ℝ) :
    Tendsto (fun x : ℝ => x + t) atTop atTop := by
  refine tendsto_atTop.2 ?_
  intro r
  exact eventually_atTop.2 ⟨r - t, fun x hx => by change r ≤ x + t; linarith⟩

private noncomputable def inc (f : ℝ → ℝ) (b x : ℝ) : ℝ := f (x+b) - f x

private theorem inc_average {f : ℝ → ℝ} {a b : ℝ} (hav : ApproxAverage f a b) :
    ApproxAverage (inc f b) a b := by
  unfold ApproxAverage at *
  have ht := (hav.comp (translated_top b)).sub hav
  rw [sub_self] at ht
  apply ht.congr'
  refine Eventually.of_forall ?_
  intro x
  simp only [Function.comp_apply, inc]
  rw [show x + b - a = x - a + b by ring]
  ring

private def LinearShift (f D : ℝ → ℝ) (t c : ℝ) : Prop :=
  Tendsto (fun x => D (x+t) - D x) atTop (𝓝 0) ∧
  Tendsto (fun x => f (x+t) - f x - c * D x) atTop (𝓝 0)

private theorem add_linear {f D : ℝ → ℝ} {s t c d : ℝ}
    (hs : LinearShift f D s c) (ht : LinearShift f D t d) :
    LinearShift f D (s+t) (c+d) := by
  constructor
  · have h := (ht.1.comp (translated_top s)).add hs.1
    rw [add_zero] at h
    apply h.congr'
    refine Eventually.of_forall ?_
    intro x
    simp only [Function.comp_apply, add_assoc]
    ring
  · have h := ((ht.2.comp (translated_top s)).add hs.2).add (hs.1.const_mul d)
    simp only [mul_zero,add_zero] at h
    apply h.congr'
    refine Eventually.of_forall ?_
    intro x
    simp only [Function.comp_apply, add_assoc]
    ring

private theorem mul_linear {f D : ℝ → ℝ} {s c : ℝ}
    (hs : LinearShift f D s c) (k : ℕ) :
    LinearShift f D ((k : ℝ)*s) ((k : ℝ)*c) := by
  induction k with
  | zero =>
    simp only [LinearShift,Nat.cast_zero,zero_mul,add_zero,sub_self]
    exact ⟨tendsto_const_nhds, tendsto_const_nhds⟩
  | succ k ih =>
    simp only [Nat.cast_succ, add_mul, one_mul]
    exact add_linear ih hs

private theorem increments_linear {f : ℝ → ℝ} {a b : ℝ}
    (hd : ∃ C : ℝ, ∀ x : ℝ, |inc f b x| ≤ C)
    (hav : ApproxAverage f a b) (m n : ℕ) :
    LinearShift f (inc f b) ((n : ℝ)*b - (m : ℝ)*a) ((n : ℝ) - (m : ℝ)) := by
  have hp : LinearShift f (inc f b) b 1 := by
    constructor
    · simpa only [Nat.cast_one, Nat.cast_zero, one_mul, zero_mul, sub_zero]
        using shift_limit hd (inc_average hav) 0 1
    · simp only [inc, one_mul, sub_self]
      exact tendsto_const_nhds
  have hm : LinearShift f (inc f b) (-a) (-1) := by
    constructor
    · simpa only [Nat.cast_one, Nat.cast_zero, one_mul, zero_mul, zero_sub]
        using shift_limit hd (inc_average hav) 1 0
    · unfold ApproxAverage at hav
      have h := hav.const_mul (-2)
      rw [mul_zero] at h
      apply h.congr'
      refine Eventually.of_forall ?_
      intro x
      simp only [inc, ← sub_eq_add_neg]
      ring
  have h := add_linear (mul_linear hp n) (mul_linear hm m)
  simpa only [mul_neg, mul_one, sub_eq_add_neg] using h

/-- A fixed pair of nonnegative multiplicities can give a bounded shift
and an arbitrarily large positive coefficient. -/
private theorem short_large {a b : ℝ} (h0 : 0 < b) (hlt : b < a) (ha : a ≤ 1)
    (C : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ m n : ℕ, |(n : ℝ)*b - (m : ℝ)*a| ≤ 1 ∧
      0 < (n : ℝ) - (m : ℝ) ∧ C < ((n : ℝ) - (m : ℝ))*ε := by
  have hp := h0.trans hlt
  have hq : 0 < 1 - b/a := sub_pos.mpr ((div_lt_one hp).mpr hlt)
  obtain ⟨n,hn⟩ := exists_nat_gt (max C 0 / ((1-b/a)*ε))
  let m := ⌊(n : ℝ) * (b/a)⌋₊
  have hlo : (m : ℝ) ≤ (n : ℝ) * (b/a) := Nat.floor_le (by positivity)
  have hhi : (n : ℝ) * (b/a) < (m : ℝ) + 1 := Nat.lt_floor_add_one _
  have hlow : (m : ℝ)*a ≤ (n : ℝ)*b := by
    rw [← mul_div_assoc] at hlo
    exact (le_div_iff₀ hp).mp hlo
  have hhigh : (n : ℝ)*b < ((m : ℝ)+1)*a := by
    rw [← mul_div_assoc] at hhi
    exact (div_lt_iff₀ hp).mp hhi
  have hn' := (div_lt_iff₀ (mul_pos hq hε)).mp hn
  have hwide : max C 0 < ((n : ℝ) - (m : ℝ))*ε := by
    apply hn'.trans_le
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith only [hlo]) hε.le
  refine ⟨m,n,?_,?_,(le_max_left _ _).trans_lt hwide⟩
  · rw [abs_of_nonneg (sub_nonneg.mpr hlow)]
    linarith only [hhigh,ha]
  · have hw := (le_max_right C 0).trans_lt hwide
    by_contra! h
    exact (not_le_of_gt hw) (mul_nonpos_of_nonpos_of_nonneg h hε.le)

theorem local_shift_limit {f : ℝ → ℝ} {a b : ℝ}
    (hb : ∃ C : ℝ, ∀ x h : ℝ, |h| ≤ 1 → |f (x+h) - f x| ≤ C)
    (hav : ApproxAverage f a b) (h0 : 0 < b) (hlt : b < a) (ha : a ≤ 1)
    (m n : ℕ) :
    Tendsto (fun x => f (x + ((n : ℝ)*b - (m : ℝ)*a)) - f x) atTop (𝓝 0) := by
  obtain ⟨C,hC⟩ := hb
  have hd : ∃ K : ℝ, ∀ x : ℝ, |inc f b x| ≤ K :=
    ⟨C, fun x => hC x b (by rw [abs_of_pos h0]; exact hlt.le.trans ha)⟩
  have hlim : Tendsto (inc f b) atTop (𝓝 0) := by
    refine Metric.tendsto_nhds.2 ?_
    intro ε hε
    obtain ⟨i,j,hshort,hpos,hbig⟩ := short_large h0 hlt ha (C+1) hε
    have hr := Metric.tendsto_nhds.1 (increments_linear hd hav i j).2 1 one_pos
    filter_upwards [hr] with x hx
    rw [Real.dist_eq, sub_zero] at hx ⊢
    obtain ⟨hl,hu⟩ := abs_lt.mp hx
    obtain ⟨h₁,h₂⟩ := abs_le.mp (hC x _ hshort)
    have hupper : |((j : ℝ) - (i : ℝ))*inc f b x| < ((j : ℝ) - (i : ℝ))*ε :=
      abs_lt.mpr ⟨by linarith only [hu,h₁,hbig], by linarith only [hl,h₂,hbig]⟩
    rw [abs_mul, abs_of_pos hpos] at hupper
    by_contra! h
    exact (not_le_of_gt hupper) (mul_le_mul_of_nonneg_left h hpos.le)
  have ht := (increments_linear hd hav m n).2.add (hlim.const_mul ((n : ℝ)-(m : ℝ)))
  rw [mul_zero,add_zero] at ht
  apply ht.congr'
  refine Eventually.of_forall ?_
  intro x
  exact sub_add_cancel _ _

theorem local_small_shift_limit {f : ℝ → ℝ}
    (hb : ∃ C : ℝ, ∀ x h : ℝ, |h| ≤ 1 → |f (x+h) - f x| ≤ C)
    (hav : ApproxAverage f (Real.log 2) (Real.log (3/2)))
    (ε : ℝ) (hε : 0 < ε) :
    ∃ h : ℝ, 0 < h ∧ h < ε ∧
      Tendsto (fun x => f (x + h) - f x) atTop (𝓝 0) := by
  obtain ⟨m,n,hp,hs⟩ := small_shift ε hε
  let t := (n : ℝ) * Real.log (3/2) - (m : ℝ) * Real.log 2
  refine ⟨|t|,hp,hs,?_⟩
  have ha : Real.log 2 ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  have ht := local_shift_limit hb hav (Real.log_pos (by norm_num))
    (Real.log_lt_log (by norm_num) (by norm_num)) ha m n
  change Tendsto (fun x => f (x+t) - f x) atTop (𝓝 0) at ht
  rcases le_total 0 t with hh | hh
  · rw [abs_of_nonneg hh]
    exact ht
  · rw [abs_of_nonpos hh]
    have hn := (ht.comp (translated_top (-t))).neg
    rw [neg_zero] at hn
    apply hn.congr'
    refine Eventually.of_forall ?_
    intro x
    simp only [Function.comp_apply, Pi.neg_apply, show x + -t + t = x by ring, neg_sub]

end CollatzDeltaOne.Limit
