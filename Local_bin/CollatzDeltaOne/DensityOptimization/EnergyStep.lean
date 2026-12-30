import CollatzDeltaOne.Positive.EnergyScale
import CollatzDeltaOne.Positive.EnergyPath
import CollatzDeltaOne.Positive.EnergyTail
import CollatzDeltaOne.Positive.LadderStep

/-! Raise the order while paying the scale cost of each order once. -/
noncomputable section
namespace CollatzDeltaOne.Positive.Sharp.Energy
open Finset CollatzUniformPrefixBound CollatzUniformPrefixBound.Carry
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 1100

open Ladder

def Enough (k K e : ℕ) : Prop :=
  (5:ℝ)^k * (((K:ℝ)+1)*(2*eps e + 1/2^60) + (35/27)*(67/69)^(K+1)) ≤ 2047/2048

private theorem damping_bound {k K e U : ℕ} (hs : Adequate K e U) (hq : Enough k K e) :
    ∀ i n h : ℕ, 2^U ≤ i → n = 319*i/400 →
      ∀ z : Res h, z*3^h ≠ 0 → ∀ t j : ℕ, i+j=h → 2*n+2 ≤ t →
      ∀ S : Finset (Word (2*n)), (∀ w ∈ S, wt w ≤ i) →
        (5:ℝ)^k * (∑ w ∈ S, prodDamp h z t j w) ≤ (2047/2048) * 4^n := by
  intro i n h hri hn z hz t j hij ht S hw
  obtain ⟨hi,hg,hL,hcost⟩ := Energy.scale_bound hs i hri
  let p := fun w : Word (2*n) => fuel (phaseCarry z t j (pc w)) n ≤ K
  let F := fun w : Word (2*n) => prodDamp h z t j w
  have hf : (∑ w ∈ S.filter p, F w) ≤ ((K:ℝ)+1)*(2*eps e + 1/2^60) * 4^n := by
    calc
      _ ≤ ∑ _w ∈ S.filter p, (1:ℝ) := sum_le_sum (fun w _ => prodDamp_le_one h z t j w)
      _ = ((S.filter p).card:ℝ) := by simp
      _ ≤ ((K+1:ℕ):ℝ)*expense i K (i/(1000*(K+1))) (span i) * 4^n :=
        few_carries (K := K) hi hg hL hn hz hij ht _ (fun w h' => hw w (mem_filter.mp h').1)
          (fun _ h' => (mem_filter.mp h').2)
      _ ≤ _ := mul_le_mul_of_nonneg_right hcost (by positivity)
  have hm : (∑ w ∈ S.filter (fun w => ¬ p w), F w) ≤ (35/27)*(67/69:ℝ)^(K+1) * 4^n :=
    many h z t j n (K+1) ht _ (fun _ h' => Nat.lt_of_not_ge (mem_filter.mp h').2)
  change (5:ℝ)^k * (∑ w ∈ S, F w) ≤ _
  rw [← sum_filter_add_sum_filter_not S p F]
  refine (mul_le_mul_of_nonneg_left (add_le_add hf hm) (by positivity :
    (0:ℝ) ≤ 5^k)).trans ?_
  rw [← add_mul, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right hq (by positivity)

theorem next_order {k P K e U : ℕ} (prev : Bound k P)
    (hs : Adequate K e U) (hq : Enough (k+1) K e)
    (hl : 2048 * tailCost (k+1) ≤ (2:ℝ)^400) : Bound (k+1) (P+U) := by
  have hR : 1 ≤ (2:ℕ)^U := Nat.succ_le_of_lt (by positivity)
  have hC : 0 ≤ (2:ℝ)^(P+U) := by positivity
  have hRC : (2:ℝ)^P * ((2^U:ℕ):ℝ) = (2:ℝ)^(P+U) := by
    rw [Nat.cast_pow,Nat.cast_ofNat,pow_add]
  have hd := damping_bound hs hq
  obtain ⟨hB,hc⟩ := tail_bound (k+1)
  have hb := hl.trans (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2)
    (show 400 ≤ P+U by have := hs.minimum; omega))
  unfold Bound
  generalize (2:ℕ)^U = R at hR hRC hd
  generalize tailCost (k+1) = B at hB hc hb
  generalize (2:ℝ)^(P+U) = C at hC hRC hb ⊢
  intro h z hz t i j hij
  induction i using Nat.strongRecOn generalizing t j with
  | ind i ih =>
    by_cases hr : R ≤ i
    · let n := 319*i/400
      obtain ⟨hout,hshort⟩ := hc i n rfl
      by_cases ht : 2*n+2 ≤ t
      · let a := t-2*n
        have ha : a+2*n=t := Nat.sub_add_cancel (by omega)
        have hstep := induct_step (z := z) (n := n) (k := k+1) a (hR.trans hr) hij hC hb
          (fun q hq b h' => ih q hq a b h') hout
          (hd i n h hr rfl z hz (a+2*n) j hij (by omega))
        rwa [ha] at hstep
      · exact (hshort h z t j (by omega)).trans (by linarith only [hb,hB])
    · have hsmall : (i:ℝ)+1 ≤ (R:ℝ) := by
        exact_mod_cast (show i+1 ≤ R from Nat.lt_of_not_ge hr)
      rw [pow_succ, mul_right_comm]
      exact (mul_le_mul (prev h z hz t i j hij) hsmall (by positivity) (by positivity)).trans_eq hRC

#print axioms next_order

end CollatzDeltaOne.Positive.Sharp.Energy
end
