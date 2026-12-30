import Mathlib

/-!
BX17. A bounded function satisfying a two-shift averaging law up to o(1)
is asymptotically invariant under each shift. Apply a maximum argument to
the difference of the two branches. Near a late maximum, all differences
along any one fixed row of the shift tree are large. Their sum telescopes.
-/

namespace CollatzDeltaOne.Limit

open Filter
open scoped Topology BigOperators

set_option autoImplicit false
set_option maxHeartbeats 1000000

def ApproxAverage (f : ℝ → ℝ) (a b : ℝ) : Prop :=
  Tendsto (fun x => f x - (f (x - a) + f (x + b)) / 2) atTop (𝓝 0)

private def Near (f : ℝ → ℝ) (L h : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
    ∀ᶠ x : ℝ in atTop, L - δ < f x → L - ε < f (x + h)

private theorem add_atTop (t : ℝ) :
    Tendsto (fun x : ℝ => x + t) atTop atTop := by
  refine tendsto_atTop.2 ?_
  intro r
  exact eventually_atTop.2 ⟨r - t, fun x hx => by change r ≤ x + t; linarith⟩

private theorem near_zero (f : ℝ → ℝ) (L : ℝ) : Near f L 0 := by
  intro ε hε
  refine ⟨ε, hε, Eventually.of_forall ?_⟩
  intro x hx
  simpa only [add_zero] using hx

private theorem near_add {f : ℝ → ℝ} {L s t : ℝ}
    (hs : Near f L s) (ht : Near f L t) : Near f L (s + t) := by
  intro ε hε
  obtain ⟨u,hu,hu'⟩ := ht ε hε
  obtain ⟨v,hv,hv'⟩ := hs u hu
  refine ⟨v,hv,?_⟩
  filter_upwards [hv', (add_atTop s).eventually hu'] with x hx hx'
  intro h
  rw [← add_assoc]
  exact hx' (hx h)

private theorem near_mul {f : ℝ → ℝ} {L s : ℝ}
    (hs : Near f L s) (k : ℕ) : Near f L ((k : ℝ) * s) := by
  induction k with
  | zero => simpa only [Nat.cast_zero, zero_mul] using near_zero f L
  | succ k ih =>
    rw [Nat.cast_succ, add_mul, one_mul]
    exact near_add ih hs

private theorem near_all {f : ℝ → ℝ} {L : ℝ} (s : ℕ → ℝ)
    (hs : ∀ j, Near f L (s j)) (N : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ x : ℝ in atTop,
      L - δ < f x → ∀ j ∈ Finset.range N, L - ε < f (x + s j) := by
  induction N with
  | zero =>
    exact ⟨1,by norm_num,Eventually.of_forall (by simp)⟩
  | succ N ih =>
    obtain ⟨u,hu,hu'⟩ := ih
    obtain ⟨v,hv,hv'⟩ := hs N ε hε
    refine ⟨min u v,lt_min hu hv,?_⟩
    filter_upwards [hu',hv'] with x hx hx'
    intro h j hj
    rw [Finset.range_add_one, Finset.mem_insert] at hj
    rcases hj with rfl | hj
    · exact hx' (by linarith [min_le_right u v])
    · exact hx (by linarith [min_le_left u v]) j hj

private def Caps (f : ℝ → ℝ) : Set ℝ :=
  {u | ∀ᶠ x : ℝ in atTop, f x ≤ u}

private theorem caps_bounds {f : ℝ → ℝ} (hb : ∃ C : ℝ, ∀ x : ℝ, |f x| ≤ C) :
    (Caps f).Nonempty ∧ BddBelow (Caps f) := by
  obtain ⟨C,hC⟩ := hb
  refine ⟨⟨C,Eventually.of_forall (fun x => (abs_le.mp (hC x)).2)⟩, -C, ?_⟩
  intro u hu
  change ∀ᶠ x : ℝ in atTop, f x ≤ u at hu
  obtain ⟨x,hx⟩ := hu.exists
  exact (abs_le.mp (hC x)).1.trans hx

private theorem below_cap {f : ℝ → ℝ}
    (hne : (Caps f).Nonempty) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ x : ℝ in atTop, f x ≤ sInf (Caps f) + ε := by
  obtain ⟨u, hu, hlu⟩ := exists_lt_of_csInf_lt hne (lt_add_of_pos_right (sInf (Caps f)) hε)
  change ∀ᶠ x : ℝ in atTop, f x ≤ u at hu
  exact hu.mono fun _ hx => hx.trans hlu.le

private theorem near_edges {f : ℝ → ℝ} {a b : ℝ}
    (hne : (Caps f).Nonempty) (hav : ApproxAverage f a b) :
    Near f (sInf (Caps f)) (-a) ∧ Near f (sInf (Caps f)) b := by
  let L := sInf (Caps f)
  unfold ApproxAverage at hav
  have both : ∀ ε : ℝ, 0 < ε →
      ∀ᶠ x : ℝ in atTop, L - ε/8 < f x →
        L - ε < f (x + -a) ∧ L - ε < f (x + b) := by
    intro ε hε
    have hu := below_cap hne (show 0 < ε/8 by linarith)
    have he : ∀ᶠ x : ℝ in atTop, f x - (f (x - a) + f (x + b)) / 2 < ε/8 :=
      hav.eventually (gt_mem_nhds (by linarith : (0 : ℝ) < ε/8))
    filter_upwards [(add_atTop (-a)).eventually hu, (add_atTop b).eventually hu, he]
      with x h₁ h₂ h₃
    intro hx
    change f (x + -a) ≤ sInf (Caps f) + ε / 8 at h₁
    change f (x + b) ≤ sInf (Caps f) + ε / 8 at h₂
    dsimp [L] at hx ⊢
    rw [← sub_eq_add_neg] at h₁ ⊢
    constructor <;> linarith
  constructor
  · intro ε hε
    exact ⟨ε/8,by linarith,(both ε hε).mono (fun _ hx h => (hx h).1)⟩
  · intro ε hε
    exact ⟨ε/8,by linarith,(both ε hε).mono (fun _ hx h => (hx h).2)⟩

private noncomputable def diff (f : ℝ → ℝ) (a b x : ℝ) : ℝ := f (x+b) - f (x-a)

private theorem diff_average {f : ℝ → ℝ} {a b : ℝ} (hav : ApproxAverage f a b) :
    ApproxAverage (diff f a b) a b := by
  unfold ApproxAverage at *
  have ht := (hav.comp (add_atTop b)).sub (hav.comp (add_atTop (-a)))
  rw [sub_self] at ht
  apply ht.congr'
  refine Eventually.of_forall ?_
  intro x
  simp only [Function.comp_apply, diff]
  rw [show x + -a = x - a by ring, show x + b - a = x - a + b by ring]
  ring

private theorem diff_upper {f : ℝ → ℝ} {a b : ℝ}
    (hb : ∃ C : ℝ, ∀ x : ℝ, |f x| ≤ C) (hav : ApproxAverage f a b)
    {ε : ℝ} (hε : 0 < ε) : ∀ᶠ x in atTop, diff f a b x < ε := by
  obtain ⟨C,hC⟩ := hb
  let g := diff f a b
  let L := sInf (Caps g)
  have hg : ∃ K : ℝ, ∀ x : ℝ, |g x| ≤ K := by
    refine ⟨C+C,fun x => ?_⟩
    have h₁ := abs_le.mp (hC (x+b))
    have h₂ := abs_le.mp (hC (x-a))
    change |f (x+b) - f (x-a)| ≤ C+C
    exact abs_le.mpr ⟨by linarith only [h₁.1,h₂.2], by linarith only [h₁.2,h₂.1]⟩
  obtain ⟨hne,hbdd⟩ := caps_bounds hg
  have hL : L ≤ 0 := by
    by_contra! h
    obtain ⟨N,hN⟩ := exists_nat_gt ((C+C)/(L/2))
    have hlarge := (div_lt_iff₀ (half_pos h)).mp hN
    let s (j : ℕ) := (j : ℝ)*b + ((N-j : ℕ) : ℝ)*(-a)
    obtain ⟨hl,hr⟩ := near_edges hne (diff_average hav)
    have hs : ∀ j, Near g L (s j) :=
      fun j => near_add (near_mul hr j) (near_mul hl (N-j))
    obtain ⟨δ,hδ,hprop⟩ := near_all s hs N (half_pos h)
    have hcap : L - δ ∈ Caps g := by
      change ∀ᶠ x : ℝ in atTop, g x ≤ L - δ
      filter_upwards [hprop] with x hx
      by_contra! hhigh
      let F (j : ℕ) := f (x + (j : ℝ)*b - ((N : ℝ) + 1 - (j : ℝ))*a)
      have hsum : (∑ _j ∈ Finset.range N, (L - L/2)) ≤
          ∑ j ∈ Finset.range N, (F (j+1) - F j) := by
        refine Finset.sum_le_sum ?_
        intro j hj
        have hrow : g (x + s j) = F (j+1) - F j := by
          dsimp [g,diff,s,F]
          rw [Nat.cast_sub (Finset.mem_range.mp hj).le, Nat.cast_succ]
          congr 2 <;> ring
        rw [← hrow]
        exact (hx hhigh j hj).le
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Finset.sum_range_sub] at hsum
      have hbound (j : ℕ) : -C ≤ F j ∧ F j ≤ C := abs_le.mp (hC _)
      linarith only [hsum,hlarge,(hbound N).2,(hbound 0).1]
    have hle : L ≤ L - δ := csInf_le hbdd hcap
    linarith
  filter_upwards [below_cap hne (half_pos hε)] with x hx
  change diff f a b x ≤ L + ε/2 at hx
  linarith

private theorem diff_zero {f : ℝ → ℝ} {a b : ℝ}
    (hb : ∃ C : ℝ, ∀ x : ℝ, |f x| ≤ C) (hav : ApproxAverage f a b) :
    Tendsto (diff f a b) atTop (𝓝 0) := by
  have hb' : ∃ C : ℝ, ∀ x : ℝ, |(-f) x| ≤ C := by
    obtain ⟨C,hC⟩ := hb
    exact ⟨C,fun x => by simpa only [Pi.neg_apply, abs_neg] using hC x⟩
  have hav' : ApproxAverage (-f) a b := by
    unfold ApproxAverage at *
    have ht := hav.neg
    rw [neg_zero] at ht
    apply ht.congr'
    refine Eventually.of_forall ?_
    intro x
    simp only [Pi.neg_apply]
    ring
  refine Metric.tendsto_nhds.2 ?_
  intro ε hε
  filter_upwards [diff_upper hb hav hε, diff_upper hb' hav' hε] with x hx hy
  rw [Real.dist_eq, sub_zero]
  simp only [diff,Pi.neg_apply] at hx hy ⊢
  exact abs_lt.mpr ⟨by linarith, hx⟩

private def Stable (f : ℝ → ℝ) (h : ℝ) : Prop :=
  Tendsto (fun x => f (x + h) - f x) atTop (𝓝 0)

private theorem stable_add {f : ℝ → ℝ} {s t : ℝ}
    (hs : Stable f s) (ht : Stable f t) : Stable f (s+t) := by
  unfold Stable at *
  have h := (ht.comp (add_atTop s)).add hs
  rw [add_zero] at h
  apply h.congr'
  refine Eventually.of_forall ?_
  intro x
  simp only [Function.comp_apply, add_assoc]
  ring

private theorem stable_mul {f : ℝ → ℝ} {s : ℝ}
    (hs : Stable f s) (k : ℕ) : Stable f ((k : ℝ)*s) := by
  induction k with
  | zero =>
    simp only [Stable,Nat.cast_zero,zero_mul,add_zero,sub_self]
    exact tendsto_const_nhds
  | succ k ih =>
    rw [Nat.cast_succ,add_mul,one_mul]
    exact stable_add ih hs

theorem shift_limit {f : ℝ → ℝ} {a b : ℝ}
    (hb : ∃ C : ℝ, ∀ x : ℝ, |f x| ≤ C) (hav : ApproxAverage f a b) (m n : ℕ) :
    Tendsto (fun x => f (x + ((n : ℝ) * b - (m : ℝ) * a)) - f x) atTop (𝓝 0) := by
  have ht := (diff_zero hb hav).div_const 2
  rw [zero_div] at ht
  unfold ApproxAverage at hav
  have hb' : Stable f b := by
    have hg := ht.sub hav
    rw [sub_zero] at hg
    unfold Stable
    apply hg.congr'
    refine Eventually.of_forall ?_
    intro x
    dsimp [diff]
    ring
  have ha' : Stable f (-a) := by
    have hg := ht.neg.sub hav
    rw [neg_zero,sub_zero] at hg
    unfold Stable
    apply hg.congr'
    refine Eventually.of_forall ?_
    intro x
    simp only [diff,Pi.neg_apply,← sub_eq_add_neg]
    ring
  change Stable f ((n : ℝ) * b - (m : ℝ) * a)
  rw [sub_eq_add_neg, ← mul_neg]
  exact stable_add (stable_mul hb' n) (stable_mul ha' m)

private theorem nonresonance {n : ℕ} (hn : 0 < n) (m : ℕ) :
    (n : ℝ) * Real.log (3/2) - (m : ℝ) * Real.log 2 ≠ 0 := by
  intro h
  rw [Real.log_div (by norm_num : (3:ℝ) ≠ 0) (by norm_num : (2:ℝ) ≠ 0)] at h
  have heq : Real.log ((3 : ℝ)^n) = Real.log ((2 : ℝ)^(n+m)) := by
    rw [Real.log_pow,Real.log_pow,Nat.cast_add]
    linarith
  have heq' : (3 : ℝ)^n = (2 : ℝ)^(n+m) := by
    apply_fun Real.exp at heq
    simpa only [Real.exp_log (by positivity : 0 < (3 : ℝ)^n),
      Real.exp_log (by positivity : 0 < (2 : ℝ)^(n+m))] using heq
  have hnat : (3 : ℕ)^n = 2^(n+m) := by exact_mod_cast heq'
  have hd : 2 ∣ (3 : ℕ)^n := by
    rw [hnat]
    exact dvd_pow_self 2 (by omega)
  exact (by decide : ¬ (2 : ℕ) ∣ 3) (Nat.prime_two.dvd_of_dvd_pow hd)

theorem small_shift (ε : ℝ) (hε : 0 < ε) :
    ∃ m n : ℕ, 0 < |(n : ℝ) * Real.log (3/2) - (m : ℝ) * Real.log 2| ∧
      |(n : ℝ) * Real.log (3/2) - (m : ℝ) * Real.log 2| < ε := by
  let a := Real.log 2
  let b := Real.log (3/2)
  have ha : 0 < a := Real.log_pos (by norm_num)
  have hb : 0 < b := Real.log_pos (by norm_num)
  obtain ⟨N,hN⟩ := exists_nat_gt (a / ε)
  have hN₀ : 0 < N := by
    exact_mod_cast (show (0 : ℝ) < N from lt_trans (div_pos ha hε) hN)
  obtain ⟨j,k,hk,_,h⟩ := Real.exists_int_int_abs_mul_sub_le (b/a) hN₀
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hj : 0 ≤ j := by
    by_contra! hneg
    have hj' : (j : ℝ) ≤ -1 := by exact_mod_cast (show j ≤ -1 by omega)
    have h₁ : (1 : ℝ) / ((N : ℝ) + 1) ≤ 1 := by
      rw [div_le_iff₀ (by positivity : (0 : ℝ) < (N : ℝ) + 1)]
      linarith [show (0 : ℝ) ≤ (N : ℝ) by positivity]
    linarith [(abs_le.mp h).2, mul_pos hk' (div_pos hb ha)]
  refine ⟨j.toNat,k.toNat,abs_pos.mpr (nonresonance (n := k.toNat) (by omega) j.toNat),?_⟩
  have hjc : (j.toNat : ℝ) = (j : ℝ) := by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg hj]
  have hkc : (k.toNat : ℝ) = (k : ℝ) := by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg hk.le]
  rw [hjc,hkc]
  change |(k : ℝ)*b - (j : ℝ)*a| < ε
  calc
    _ = |(k : ℝ)*(b/a) - (j : ℝ)| * a := by
      rw [show |(k : ℝ)*(b/a) - (j : ℝ)| * a = |(k : ℝ)*(b/a) - (j : ℝ)| * |a| by rw [abs_of_pos ha], ← abs_mul]
      congr 1
      field_simp
      <;> ring
    _ ≤ 1/((N : ℝ)+1) * a := mul_le_mul_of_nonneg_right h ha.le
    _ < ε := by
      rw [div_mul_eq_mul_div, one_mul, div_lt_iff₀ (by positivity : (0 : ℝ) < (N : ℝ) + 1)]
      linarith [(div_lt_iff₀ hε).mp hN]

theorem small_shift_limit {f : ℝ → ℝ}
    (hb : ∃ C : ℝ, ∀ x : ℝ, |f x| ≤ C)
    (hav : ApproxAverage f (Real.log 2) (Real.log (3/2)))
    (ε : ℝ) (hε : 0 < ε) :
    ∃ h : ℝ, 0 < h ∧ h < ε ∧
      Tendsto (fun x => f (x + h) - f x) atTop (𝓝 0) := by
  obtain ⟨m,n,hp,hs⟩ := small_shift ε hε
  let t := (n : ℝ) * Real.log (3/2) - (m : ℝ) * Real.log 2
  refine ⟨|t|,hp,hs,?_⟩
  have ht := shift_limit hb hav m n
  change Tendsto (fun x => f (x+t) - f x) atTop (𝓝 0) at ht
  rcases le_total 0 t with hh | hh
  · rw [abs_of_nonneg hh]
    exact ht
  · rw [abs_of_nonpos hh]
    have hn := (ht.comp (add_atTop (-t))).neg
    rw [neg_zero] at hn
    apply hn.congr'
    refine Eventually.of_forall ?_
    intro x
    simp only [Function.comp_apply, Pi.neg_apply, show x + -t + t = x by ring, neg_sub]

end CollatzDeltaOne.Limit
