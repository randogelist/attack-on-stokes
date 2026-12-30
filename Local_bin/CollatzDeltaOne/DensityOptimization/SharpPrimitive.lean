import CollatzDeltaOne.Positive.SharpScale
import CollatzDeltaOne.Positive.Spine.EffectivePrimitive

/-!
Order twelve for the primitive characters. The two parts of the damping
estimate have different budgets. The central paths use at most 2047/2048
of the induction constant and the atypical paths use the remainder.

This file specializes the argument in Positive.Spine.EffectivePrimitive.
-/
noncomputable section
namespace CollatzDeltaOne.Positive.Sharp
open Finset CollatzUniformPrefixBound
open scoped Classical Real
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

def coeffCost : ℝ := (2:ℝ)^(12*246592)

private theorem level_cost : (level:ℝ)^12 = coeffCost := by
  have aux (u : ℕ) : ((2^u : ℕ) : ℝ)^12 = (2:ℝ)^(12*u) := by
    rw [Nat.cast_pow, Nat.cast_ofNat, ← pow_mul, Nat.mul_comm u 12]
  exact aux 246592

theorem theta_le : (1+pairRho)/2 ≤ (987465:ℝ)/1000000 := by
  have ht : (111964:ℝ)/1000000 ≤ Real.sin (π/28) := by
    refine le_trans ?_ (Real.sin_ge_sub_cube (show 0 ≤ π/28 by positivity))
    have hu : π < (3141593:ℝ)/1000000 := Real.pi_lt_d6.trans_le (by norm_num)
    have hl : (3141592:ℝ)/1000000 < π := lt_of_le_of_lt (by norm_num) Real.pi_gt_d6
    have hc : (π/28)^3 ≤ ((3141593:ℝ)/28000000)^3 :=
      pow_le_pow_left₀ (by positivity) (by linarith only [hu]) _
    linarith only [hc, hl]
  unfold pairRho
  rw [show π/14 = 2*(π/28) by ring, Real.cos_two_mul_eq_one_sub]
  linarith only [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 111964/1000000) ht 2]

-- Split 2850 = 57 * 50 so the two rational comparisons stay small.
private theorem quota_decay :
    (20:ℝ)^12 * (2*(5701+1:ℝ)*epsilon + ((1+pairRho)/2)^2850) ≤ 2047/2048 := by
  have hp : (0:ℝ) ≤ (1+pairRho)/2 := by linarith only [pairRho_nonneg]
  have h57 : ((1+pairRho)/2)^57 ≤ (487234:ℝ)/1000000 :=
    (pow_le_pow_left₀ hp theta_le 57).trans (by norm_num)
  have he : ((1+pairRho)/2)^2850 ≤ ((487234:ℝ)/1000000)^50 := by
    rw [show (2850:ℕ) = 57*50 by decide, pow_mul]
    exact pow_le_pow_left₀ (pow_nonneg hp 57) h57 50
  refine (mul_le_mul_of_nonneg_left
    (add_le_add (le_refl (2*(5701+1:ℝ)*epsilon)) he) (by positivity :
      (0:ℝ) ≤ 20^12)).trans ?_
  norm_num [epsilon]

private theorem damping_bound :
    ∀ i n h : ℕ, level ≤ i → n = 9*i/10 →
      ∀ z : Res h, z*3^h ≠ 0 → ∀ t j : ℕ, i+j=h → 2*n+2 ≤ t →
      ∀ S : Finset (Word (2*n)), (∀ w ∈ S, wt w ≤ i) →
        (20:ℝ)^12 * (∑ w ∈ S, prodDamp h z t j w) ≤ (2047/2048) * 4^n := by
  intro i n h hri hn z hz t j hij ht S hw
  obtain ⟨hi,hg,hL,hcost⟩ := cutoff_bound i hri
  let p := fun w : Word (2*n) => lowCount h z t j pairRho w < 2850
  let F := fun w : Word (2*n) => prodDamp h z t j w
  have hf : (∑ w ∈ S.filter p, F w) ≤ 2*(5701+1:ℝ)*epsilon * 4^n := by
    calc
      _ ≤ ∑ _w ∈ S.filter p, (1:ℝ) := sum_le_sum (fun w _ => prodDamp_le_one h z t j w)
      _ = ((S.filter p).card:ℝ) := by simp
      _ ≤ cost 5701 i * 4^n :=
        few_norms (M := 2850) hi hg hL hn hz hij ht _ (fun w h' => hw w (mem_filter.mp h').1)
          (fun _ h' => (mem_filter.mp h').2)
      _ ≤ _ := mul_le_mul_of_nonneg_right hcost (by positivity)
  have hm : (∑ w ∈ S.filter (fun w => ¬ p w), F w) ≤ ((1+pairRho)/2)^2850 * 4^n := by
    rw [mul_comm (((1+pairRho)/2)^2850)]
    exact sum_prodDamp_many h z t j n 2850 pairRho_nonneg pairRho_lt_one.le _
      (fun _ h' => le_of_not_gt (mem_filter.mp h').2)
  change (20:ℝ)^12 * (∑ w ∈ S, F w) ≤ _
  rw [← sum_filter_add_sum_filter_not S p F]
  refine (mul_le_mul_of_nonneg_left (add_le_add hf hm) (by positivity :
    (0:ℝ) ≤ 20^12)).trans ?_
  rw [← add_mul, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right quota_decay (by positivity)

private theorem outside_small : 2048 * Effective.outsideCost 12 ≤ coeffCost := by
  have h : 2048 * Effective.outsideCost 12 ≤ (2:ℝ)^200 := by
    norm_num [Effective.outsideCost, Effective.geom,
      ConditionalClosure.Reciprocal20.expConstant, Nat.factorial]
  exact h.trans (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2)
    (by decide : (200:ℕ) ≤ 12*246592))

theorem outside_bound (k : ℕ) :
    0 ≤ Effective.outsideCost k ∧ ∀ i n : ℕ, n=9*i/10 →
      (((i:ℝ)+1)^k * ((univ.filter fun w : Word (2*n) => ¬Typical i (wt w)).card:ℝ)
        ≤ Effective.outsideCost k * (4:ℝ)^n) ∧
      (∀ h : ℕ, ∀ z : Res h, ∀ t j : ℕ, t < 2*n+2 →
        ((i:ℝ)+1)^k * coeff h z t i j ≤ Effective.outsideCost k) := by
  obtain ⟨hA,hcost⟩ := Effective.geom_bound k (by norm_num : (0:ℝ) < 999/1000) (by norm_num)
  unfold Effective.outsideCost
  generalize Effective.geom k (999/1000) = A at hA hcost ⊢
  refine ⟨by positivity, ?_⟩
  intro i n hn
  constructor
  · calc
      _ ≤ ((i:ℝ)+1)^k * (20 * (999/1000:ℝ)^i * 4^n) :=
        mul_le_mul_of_nonneg_left (atypical_card hn) (by positivity)
      _ = 20 * (((i:ℝ)+1)^k * (999/1000:ℝ)^i) * 4^n := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hcost i) (by norm_num)) (by positivity)
  · intro h z t j ht
    calc
      _ ≤ ((i:ℝ)+1)^k * (10 * (999/1000:ℝ)^i) :=
        mul_le_mul_of_nonneg_left (short_coeff hn h z t j ht) (by positivity)
      _ = 10 * (((i:ℝ)+1)^k * (999/1000:ℝ)^i) := by ring
      _ ≤ 10*A := mul_le_mul_of_nonneg_left (hcost i) (by norm_num)
      _ ≤ 20*A := mul_le_mul_of_nonneg_right (by norm_num) hA

private theorem residual {k i h j : ℕ} {z : Res h} {C : ℝ} (t : ℕ)
    (hi : 1 ≤ i) (hij : i+j=h)
    (ih : ∀ a < i, ∀ b : ℕ, a+b=h → ((a:ℝ)+1)^k * coeff h z t a b ≤ C)
    (s : ℕ) (hs : Typical i s) :
    ((i:ℝ)+1)^k * coeff h z t (i-s) (j+s) ≤ (20:ℝ)^k * C := by
  obtain ⟨hl,hu⟩ := hs
  have he : (i:ℝ)+1 ≤ 20 * (((i-s:ℕ):ℝ)+1) := by
    exact_mod_cast (show i+1 ≤ 20*(i-s+1) by omega)
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) he k)
    (coeff_nonneg h z t (i-s) (j+s))).trans ?_
  rw [mul_pow,mul_assoc]
  exact mul_le_mul_of_nonneg_left (ih (i-s) (by omega) (j+s) (by omega)) (by positivity)

theorem inductive_step {i n k h j : ℕ} {z : Res h} {C B : ℝ} (t : ℕ)
    (hi : 1 ≤ i) (hij : i+j=h) (hC : 0 ≤ C) (hB : 2048*B ≤ C)
    (ih : ∀ a < i, ∀ b : ℕ, a+b=h → ((a:ℝ)+1)^k * coeff h z t a b ≤ C)
    (hc : ((i:ℝ)+1)^k * ((univ.filter fun w : Word (2*n) => ¬Typical i (wt w)).card:ℝ)
        ≤ B * (4:ℝ)^n)
    (hd : ∀ S : Finset (Word (2*n)), (∀ w ∈ S, wt w ≤ i) →
      (20:ℝ)^k * (∑ w ∈ S, prodDamp h z (t+2*n) j w) ≤ (2047/2048) * 4^n) :
    ((i:ℝ)+1)^k * coeff h z (t+2*n) i j ≤ C := by
  let G := fun w : Word (2*n) => Typical i (wt w)
  let D := fun w : Word (2*n) => prodDamp h z (t+2*n) j w
  let F := fun w : Word (2*n) => D w * coeff h z t (i-wt w) (j+wt w)
  let A := ((i:ℝ)+1)^k
  have hA : 0 ≤ A := by unfold A; positivity
  have hh : A * (∑ w ∈ univ.filter G, F w) ≤ C * ((2047/2048) * 4^n) := by
    have hg : ∀ w ∈ univ.filter G, wt w ≤ i := by
      intro w hw
      have hw' : Typical i (wt w) := (mem_filter.mp hw).2
      obtain ⟨_,hu⟩ := hw'
      omega
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (hd _ hg) hC)
    change A * (∑ w ∈ univ.filter G, F w) ≤ C * (20^k * ∑ w ∈ univ.filter G, D w)
    simp only [mul_sum]
    refine sum_le_sum ?_
    intro w hw
    have hs := residual (z := z) t hi hij ih (wt w) (mem_filter.mp hw).2
    calc
      _ = D w * (A * coeff h z t (i-wt w) (j+wt w)) := mul_left_comm _ _ _
      _ ≤ D w * (20^k*C) := mul_le_mul_of_nonneg_left hs (prodDamp_nonneg _ _ _ _ _)
      _ = _ := by ring
  have he : A * (∑ w ∈ univ.filter (fun w => ¬ G w), F w) ≤ B * 4^n := by
    refine le_trans (mul_le_mul_of_nonneg_left ?_ hA) hc
    calc
      _ ≤ ∑ _w ∈ univ.filter (fun w => ¬ G w), (1:ℝ) :=
        sum_le_sum fun w _ => (mul_le_of_le_one_right
          (prodDamp_nonneg h z (t+2*n) j w) (coeff_le_one h z t (i-wt w) (j+wt w))).trans
            (prodDamp_le_one h z (t+2*n) j w)
      _ = _ := by simp [G]
  apply le_of_mul_le_mul_right _ (by positivity : (0:ℝ) < 4^n)
  rw [mul_assoc]
  refine (mul_le_mul_of_nonneg_left (coeff_paths h z t i j n) hA).trans ?_
  change A * (∑ w, F w) ≤ _
  rw [← sum_filter_add_sum_filter_not univ G F, mul_add]
  refine (add_le_add hh he).trans ?_
  linarith only [mul_le_mul_of_nonneg_right hB (by positivity : (0:ℝ) ≤ 4^n)]

/-- Uniform in the modulus, primitive character, length and exposed weight. -/
theorem coeff_bound : 0 ≤ coeffCost ∧
    ∀ h : ℕ, ∀ z : Res h, z*3^h ≠ 0 → ∀ t i j : ℕ, i+j=h →
      ((i:ℝ)+1)^12 * coeff h z t i j ≤ coeffCost := by
  have hR : 1 ≤ level := Nat.succ_le_of_lt (by unfold level; positivity)
  have hC : 0 ≤ coeffCost := by rw [← level_cost]; positivity
  have hRC := level_cost
  have hd := damping_bound
  obtain ⟨hB,hc⟩ := outside_bound 12
  have hb := outside_small
  generalize level = R at hR hRC hd
  generalize Effective.outsideCost 12 = B at hB hc hb
  generalize coeffCost = C at hC hRC hb ⊢
  refine ⟨hC,?_⟩
  intro h z hz t i j hij
  induction i using Nat.strongRecOn generalizing t j with
  | ind i ih =>
    by_cases hr : R ≤ i
    · let n := 9*i/10
      obtain ⟨hout,hshort⟩ := hc i n rfl
      by_cases ht : 2*n+2 ≤ t
      · let a := t-2*n
        have ha : a+2*n=t := Nat.sub_add_cancel (by omega)
        have hstep := inductive_step (z := z) (n := n) (k := 12) a (hR.trans hr) hij hC hb
          (fun q hq b h' => ih q hq a b h') hout
          (hd i n h hr rfl z hz (a+2*n) j hij (by omega))
        rwa [ha] at hstep
      · exact (hshort h z t j (by omega)).trans (by linarith only [hb,hB])
    · have hsmall : (i:ℝ)+1 ≤ (R:ℝ) := by
        exact_mod_cast (show i+1 ≤ R from Nat.lt_of_not_ge hr)
      exact (mul_le_of_le_one_right (by positivity) (coeff_le_one h z t i j)).trans
        ((pow_le_pow_left₀ (by positivity) hsmall 12).trans_eq hRC)

#print axioms coeff_bound

end CollatzDeltaOne.Positive.Sharp
end
