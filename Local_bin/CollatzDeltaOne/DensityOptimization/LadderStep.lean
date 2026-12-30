import CollatzDeltaOne.Positive.LadderScale

/-! Raise the order by one. Below the new threshold the previous order
pays for all but one factor of i+1. -/
noncomputable section
namespace CollatzDeltaOne.Positive.Sharp.Ladder
open Finset CollatzUniformPrefixBound
open scoped Classical Real
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

def Bound (k P : ℕ) : Prop :=
  ∀ h : ℕ, ∀ z : Res h, z*3^h ≠ 0 → ∀ t i j : ℕ, i+j=h →
    ((i:ℝ)+1)^k * coeff h z t i j ≤ 2^P

theorem initial : Bound 0 0 := by
  intro h z _ t i j _
  simpa only [pow_zero, one_mul] using coeff_le_one h z t i j

def Quota (k M : ℕ) : Prop :=
  (20:ℝ)^k * (2*((↑(2*M+1):ℝ)+1)*epsilon + ((1+pairRho)/2)^M) ≤ 2047/2048

theorem quota (k q r : ℕ)
    (ht : (20:ℝ)^k * (2*((↑(2*(57*q+r)+1):ℝ)+1)*epsilon +
      ((487234:ℝ)/1000000)^q * ((987465:ℝ)/1000000)^r) ≤ 2047/2048) :
    Quota k (57*q+r) := by
  have hp : (0:ℝ) ≤ (1+pairRho)/2 := by linarith only [pairRho_nonneg]
  have h57 : ((1+pairRho)/2)^57 ≤ (487234:ℝ)/1000000 :=
    (pow_le_pow_left₀ hp theta_le 57).trans (by norm_num)
  have he : ((1+pairRho)/2)^(57*q+r) ≤
      ((487234:ℝ)/1000000)^q * ((987465:ℝ)/1000000)^r := by
    rw [pow_add, pow_mul]
    exact mul_le_mul (pow_le_pow_left₀ (pow_nonneg hp _) h57 q)
      (pow_le_pow_left₀ hp theta_le r) (pow_nonneg hp _) (by positivity)
  exact (mul_le_mul_of_nonneg_left (add_le_add le_rfl he) (by positivity : 0 ≤ (20:ℝ)^k)).trans ht

private theorem damping_bound {k M U : ℕ} (hs : Scale (2*M+1) U) (hq : Quota k M) :
    ∀ i n h : ℕ, 2^U ≤ i → n = 9*i/10 →
      ∀ z : Res h, z*3^h ≠ 0 → ∀ t j : ℕ, i+j=h → 2*n+2 ≤ t →
      ∀ S : Finset (Word (2*n)), (∀ w ∈ S, wt w ≤ i) →
        (20:ℝ)^k * (∑ w ∈ S, prodDamp h z t j w) ≤ (2047/2048) * 4^n := by
  intro i n h hri hn z hz t j hij ht S hw
  obtain ⟨hi,hg,hL,hcost⟩ := scale_bound hs i hri
  let p := fun w : Word (2*n) => lowCount h z t j pairRho w < M
  let F := fun w : Word (2*n) => prodDamp h z t j w
  have hf : (∑ w ∈ S.filter p, F w) ≤ 2*((↑(2*M+1):ℝ)+1)*epsilon * 4^n := by
    calc
      _ ≤ ∑ _w ∈ S.filter p, (1:ℝ) := sum_le_sum (fun w _ => prodDamp_le_one h z t j w)
      _ = ((S.filter p).card:ℝ) := by simp
      _ ≤ cost (2*M+1) i * 4^n :=
        few_norms (M := M) hi hg hL hn hz hij ht _ (fun w h' => hw w (mem_filter.mp h').1)
          (fun _ h' => (mem_filter.mp h').2)
      _ ≤ _ := mul_le_mul_of_nonneg_right hcost (by positivity)
  have hm : (∑ w ∈ S.filter (fun w => ¬ p w), F w) ≤ ((1+pairRho)/2)^M * 4^n := by
    rw [mul_comm (((1+pairRho)/2)^M)]
    exact sum_prodDamp_many h z t j n M pairRho_nonneg pairRho_lt_one.le _
      (fun _ h' => le_of_not_gt (mem_filter.mp h').2)
  change (20:ℝ)^k * (∑ w ∈ S, F w) ≤ _
  rw [← sum_filter_add_sum_filter_not S p F]
  refine (mul_le_mul_of_nonneg_left (add_le_add hf hm) (by positivity :
    (0:ℝ) ≤ 20^k)).trans ?_
  rw [← add_mul, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right hq (by positivity)

theorem raise_order {k P M U : ℕ} (prev : Bound k P)
    (hs : Scale (2*M+1) U) (hq : Quota (k+1) M)
    (hl : 2048 * Effective.outsideCost (k+1) ≤ (2:ℝ)^200)
    (hu : 200 ≤ U) : Bound (k+1) (P+U) := by
  have hR : 1 ≤ (2:ℕ)^U := Nat.succ_le_of_lt (by positivity)
  have hC : 0 ≤ (2:ℝ)^(P+U) := by positivity
  have hRC : (2:ℝ)^P * ((2^U:ℕ):ℝ) = (2:ℝ)^(P+U) := by
    rw [Nat.cast_pow,Nat.cast_ofNat,pow_add]
  have hd := damping_bound hs hq
  obtain ⟨hB,hc⟩ := outside_bound (k+1)
  have hb := hl.trans (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2)
    (show 200 ≤ P+U by omega))
  unfold Bound
  generalize (2:ℕ)^U = R at hR hRC hd
  generalize Effective.outsideCost (k+1) = B at hB hc hb
  generalize (2:ℝ)^(P+U) = C at hC hRC hb ⊢
  intro h z hz t i j hij
  induction i using Nat.strongRecOn generalizing t j with
  | ind i ih =>
    by_cases hr : R ≤ i
    · let n := 9*i/10
      obtain ⟨hout,hshort⟩ := hc i n rfl
      by_cases ht : 2*n+2 ≤ t
      · let a := t-2*n
        have ha : a+2*n=t := Nat.sub_add_cancel (by omega)
        have hstep := inductive_step (z := z) (n := n) (k := k+1) a (hR.trans hr) hij hC hb
          (fun q hq b h' => ih q hq a b h') hout
          (hd i n h hr rfl z hz (a+2*n) j hij (by omega))
        rwa [ha] at hstep
      · exact (hshort h z t j (by omega)).trans (by linarith only [hb,hB])
    · have hsmall : (i:ℝ)+1 ≤ (R:ℝ) := by
        exact_mod_cast (show i+1 ≤ R from Nat.lt_of_not_ge hr)
      rw [pow_succ, mul_right_comm]
      exact (mul_le_mul (prev h z hz t i j hij) hsmall (by positivity) (by positivity)).trans_eq hRC

#print axioms raise_order
end CollatzDeltaOne.Positive.Sharp.Ladder
end
