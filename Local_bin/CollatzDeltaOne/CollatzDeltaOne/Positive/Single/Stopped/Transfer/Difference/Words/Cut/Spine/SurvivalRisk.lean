import CollatzDeltaOne.Positive.Single.Stopped.Transfer.Difference.Words.Cut.Spine.Outer

/-!
Past the retained cut, a fair pair preserves the expected risk.
At the first failed pair its credit is nonpositive. This bounds the
mass that can be lost when requiring every later pair to survive.
-/
noncomputable section
namespace CollatzDeltaOne.Positive.Single.Stopped.Transfer.Difference.Words
open Finset CollatzUniformPrefixBound
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

def cutRisk (n h : ℕ) : ℝ := (6/5:ℝ)^h * (100/121:ℝ)^n

private def cutCredit (n h : ℕ) : ℝ := 1 - cutRisk n h

theorem cut_risk_small {r n h : ℕ} (hr : 2000 ≤ r)
    (hn : 160*r ≤ 200*n) (hh : h ≤ 805*r/1000+1) :
    cutRisk n h ≤ 1/1001 := by
  have hc : (6/5:ℝ)^162 * (100/121:ℝ)^160 ≤ 1/2 := by norm_num
  have he : cutRisk n h ^ 200 ≤ ((1:ℝ)/1001)^200 := by
    calc
      _ = (6/5:ℝ)^(h*200) * (100/121:ℝ)^(n*200) := by
        rw [cutRisk,mul_pow,← pow_mul,← pow_mul]
      _ ≤ (6/5:ℝ)^(162*r) * (100/121:ℝ)^(160*r) :=
        mul_le_mul (pow_le_pow_right₀ (by norm_num) (by omega))
          (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega))
          (by positivity) (by positivity)
      _ = ((6/5:ℝ)^162 * (100/121:ℝ)^160)^r := by rw [mul_pow,← pow_mul,← pow_mul]
      _ ≤ (1/2:ℝ)^r := pow_le_pow_left₀ (by positivity) hc r
      _ ≤ (1/2:ℝ)^(10*200) := pow_le_pow_of_le_one (by norm_num) (by norm_num) hr
      _ = ((1/2:ℝ)^10)^200 := pow_mul _ _ _
      _ ≤ _ := pow_le_pow_left₀ (by positivity) (by norm_num) _
  exact le_of_not_gt fun h' => he.not_gt (pow_lt_pow_left₀ h' (by norm_num) (by decide))

private theorem credit_outside {n h : ℕ} (he : ¬ 20*h ≤ 21*n) : cutCredit n h ≤ 0 := by
  have hl : 1 ≤ cutRisk n h ^ 20 := by
    calc
      (1:ℝ) ≤ ((6/5:ℝ)^21 * (100/121:ℝ)^20)^n := one_le_pow₀ (by norm_num)
      _ = (6/5:ℝ)^(21*n) * (100/121:ℝ)^(n*20) := by
        rw [mul_pow, ← pow_mul, ← pow_mul, Nat.mul_comm 20 n]
      _ ≤ (6/5:ℝ)^(h*20) * (100/121:ℝ)^(n*20) :=
        mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (by omega))
          (by positivity)
      _ = cutRisk n h ^ 20 := by rw [cutRisk,mul_pow,← pow_mul,← pow_mul]
  unfold cutCredit
  apply sub_nonpos.mpr
  by_contra! hlt
  have hu : cutRisk n h ^ 20 ≤ cutRisk n h ^ 1 :=
    pow_le_pow_of_le_one (by unfold cutRisk; positivity) hlt.le (by decide)
  rw [pow_one] at hu
  exact (not_lt_of_ge hl) (hu.trans_lt hlt)

private theorem credit_pair (n h : ℕ) :
    cutCredit (n+1) h + cutCredit (n+1) (1+h) +
      (cutCredit (n+1) (1+h) + cutCredit (n+1) (2+h)) = 4 * cutCredit n h := by
  unfold cutCredit cutRisk
  rw [pow_succ (100/121:ℝ) n, pow_add _ 1 h, pow_add _ 2 h]
  ring

/-- All payments at a fixed horizon from one inverse prefix. -/
def continuePay (s y : ℕ) : ℕ → {ℓ : ℕ} → Word ℓ → ℝ
  | 0, _, w => pay s y w
  | k+1, ℓ, w => continuePay s y k (firstBit ℓ (false,w)) +
      continuePay s y k (firstBit ℓ (true,w))

theorem continue_nonneg {ℓ : ℕ} (s y k : ℕ) (w : Word ℓ) :
    0 ≤ continuePay s y k w := by
  induction k generalizing ℓ with
  | zero => rw [continuePay,pay]; split <;> positivity
  | succ k ih => rw [continuePay]; exact add_nonneg (ih _) (ih _)

private theorem class_head {ℓ s y : ℕ} (b : Bool) (w : Word ℓ)
    (hw : s ≤ wt w) (hc : OnClass s y w) : OnClass s y (firstBit ℓ (b,w)) := by
  unfold OnClass at hc ⊢
  have hd : 3^s ∣ 3^wt w * b.toNat := dvd_mul_of_dvd_left (pow_dvd_pow _ hw) _
  have hz : 3^wt w * b.toNat ≡ 0 [MOD 3^s] := Nat.modEq_zero_iff_dvd.mpr hd
  rw [offset_head,pow_succ' (2:ℕ), Nat.mul_assoc]
  have he := (hc.mul_left 2).add hz.symm
  rwa [Nat.add_zero] at he

private theorem next_pair {n s y : ℕ} (a b : Bool) (w : Word (2*n))
    (hw : s ≤ wt w) (hc : OnClass s y w) : OnClass s y (pairCons a b w) :=
  class_head a (firstBit (2*n) (b,w)) (by rw [wt_head]; omega) (class_head b w hw hc)

private theorem even_credit {n s y : ℕ} (k : ℕ) (w : Word (2*n))
    (hs : PairSafe w) (hw : s ≤ wt w) (hc : OnClass s y w) :
    ((3:ℝ)^s / 2^(2*n)) * cutCredit n (wt w) ≤ continuePay s y (2*k) w := by
  induction k generalizing n with
  | zero =>
    have hp : Pass s y w := ⟨hs, fun _ => hc⟩
    rw [Nat.mul_zero,continuePay,pay,if_pos hp]
    exact mul_le_of_le_one_right (by positivity) (sub_le_self _ (by unfold cutRisk; positivity))
  | succ k ih =>
    let c := (3:ℝ)^s / 2^(2*(n+1))
    have step (a b : Bool) :
        c * cutCredit (n+1) (a.toNat + b.toNat + wt w) ≤
          continuePay s y (2*k) (pairCons a b w) := by
      by_cases he : 20 * (a.toNat + b.toNat + wt w) ≤ 21*(n+1)
      · have hb := (pairSafe_cons a b w).mpr ⟨hs,he⟩
        have hh := ih (n := n+1) (pairCons a b w) hb
          (by rw [wt_pairCons]; omega) (next_pair a b w hw hc)
        rw [wt_pairCons] at hh
        exact hh
      · have hz : 0 ≤ c := by unfold c; positivity
        exact (mul_nonpos_of_nonneg_of_nonpos hz
          (credit_outside he)).trans (continue_nonneg s y (2*k) (pairCons a b w))
    have h := add_le_add (add_le_add (step false false) (step true false))
      (add_le_add (step false true) (step true true))
    simp only [Bool.toNat_false,Bool.toNat_true,Nat.zero_add,Nat.add_zero,
      show (1:ℕ)+1 = 2 from rfl,← mul_add] at h
    rw [credit_pair] at h
    rw [Nat.mul_succ,continuePay,continuePay,continuePay]
    refine le_trans (le_of_eq ?_) h
    unfold c
    rw [Nat.mul_succ,pow_add]
    field_simp <;> ring

private theorem odd_safe {n r : ℕ} (hr : 2000 ≤ r) (hℓ : 321*r ≤ 200*(2*n+1))
    (w : Word (2*n+1)) (hw : wt w = 805*r/1000) (hs : PairSafe w) (b : Bool) :
    PairSafe (firstBit (2*n+1) (b,w)) := by
  intro i hi
  by_cases he : i = n+1
  · subst i
    rw [suffixOnes,Nat.mul_succ,Nat.sub_self,ones_zero,Nat.sub_zero,wt_head]
    cases b <;> simp only [Bool.toNat_false,Bool.toNat_true] <;> omega
  · have hh : 2*i ≤ 2*n+1 := by omega
    rw [suffixOnes_head b w hh]
    exact hs i hh

/-- At every even horizon, continuing after a central first hit
keeps at least 1000/1001 of its payment. -/
theorem continued_outer {ℓ r y : ℕ} (hr : 2000 ≤ r) (hℓ : 321*r ≤ 200*ℓ)
    (w : Word ℓ) (hs : PairSafe w) (hw : wt w = 805*r/1000)
    (hc : OnClass (805*r/1000) y w) (N : ℕ) (hN : ℓ ≤ 2*N) :
    ((3:ℝ)^(805*r/1000) / 2^ℓ) * (1000/1001) ≤
      continuePay (805*r/1000) y (2*N-ℓ) w := by
  obtain ⟨n,hn⟩ : ∃ n : ℕ, ℓ = 2*n ∨ ℓ = 2*n+1 := ⟨ℓ/2, by omega⟩
  rcases hn with rfl | rfl
  · rw [show 2*N-2*n = 2*(N-n) by omega]
    refine le_trans ?_ (even_credit (N-n) w hs hw.ge hc)
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    unfold cutCredit
    linarith only [cut_risk_small (n := n) (h := wt w) hr (by omega) (by omega)]
  · let k := N-(n+1)
    have h (b : Bool) :
        ((3:ℝ)^(805*r/1000) / 2^(2*(n+1))) * (1000/1001) ≤
          continuePay (805*r/1000) y (2*k) (firstBit (2*n+1) (b,w)) := by
      have hh := even_credit (n := n+1) k (firstBit (2*n+1) (b,w)) (odd_safe hr hℓ w hw hs b)
        (by rw [wt_head]; omega : 805*r/1000 ≤ wt (firstBit (2*n+1) (b,w)))
        (class_head b w hw.ge hc)
      refine le_trans ?_ hh
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      unfold cutCredit
      have hb : wt (firstBit (2*n+1) (b,w)) ≤ 805*r/1000+1 := by
        rw [wt_head]
        cases b <;> simp only [Bool.toNat_false,Bool.toNat_true] <;> omega
      linarith only [cut_risk_small (n := n+1) hr (by omega) hb]
    rw [show 2*N-(2*n+1) = 2*k+1 by unfold k; omega,continuePay]
    refine le_trans (le_of_eq ?_) (add_le_add (h false) (h true))
    rw [Nat.mul_succ,pow_succ (2:ℝ) (2*n+1)]
    field_simp <;> ring

#print axioms cut_risk_small
#print axioms continued_outer
end CollatzDeltaOne.Positive.Single.Stopped.Transfer.Difference.Words
end

noncomputable section
namespace CollatzDeltaOne.Positive.Single.Stopped.Transfer.Difference.Words
open Finset Filter Topology CollatzUniformPrefixBound
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1600000

/-- The newly prepended bit reaches count s for the first time. -/
def firstHit (s : ℕ) : {ℓ : ℕ} → Word ℓ → Prop
  | 0, _ => False
  | ℓ+1, w => wt w = s ∧ wt ((firstBit ℓ).symm w).2 < s

private def pending (s y N ℓ : ℕ) : ℝ :=
  ∑ w : Word ℓ, if wt w < s then continuePay s y (N-ℓ) w else 0

def hitMass (s y N ℓ : ℕ) : ℝ :=
  ∑ w : Word ℓ, if firstHit s w then continuePay s y (N-ℓ) w else 0

private theorem hit_nonneg (s y N ℓ : ℕ) : 0 ≤ hitMass s y N ℓ :=
  sum_nonneg fun w _ => by split <;> first | exact continue_nonneg _ _ _ _ | exact le_rfl

private theorem pending_nonneg (s y N ℓ : ℕ) : 0 ≤ pending s y N ℓ :=
  sum_nonneg fun w _ => by split <;> first | exact continue_nonneg _ _ _ _ | exact le_rfl

private theorem hit_step {ℓ N : ℕ} (s y : ℕ) (hℓ : ℓ < N) :
    pending s y N ℓ = hitMass s y N (ℓ+1) + pending s y N (ℓ+1) := by
  have he (w : Word ℓ) (b : Bool) (x : ℝ) :
      (if wt w < s then x else 0) =
        (if firstHit s (firstBit ℓ (b,w)) then x else 0) +
        (if wt (firstBit ℓ (b,w)) < s then x else 0) := by
    simp only [firstHit,Equiv.symm_apply_apply,wt_head]
    cases b <;> simp only [Bool.toNat_false,Bool.toNat_true] <;>
      split_ifs <;> first | omega | ring
  unfold pending hitMass
  rw [CollatzUniformPrefixBound.sum_cons,CollatzUniformPrefixBound.sum_cons,← sum_add_distrib]
  refine sum_congr rfl ?_
  intro w _
  rw [show N-ℓ = N-(ℓ+1)+1 by omega,continuePay]
  have h₀ := he w false (continuePay s y (N-(ℓ+1)) (firstBit ℓ (false,w)))
  have h₁ := he w true (continuePay s y (N-(ℓ+1)) (firstBit ℓ (true,w)))
  rw [add_add_add_comm,← h₀,← h₁]
  split <;> simp

private theorem continue_total (s y k ℓ : ℕ) :
    (∑ w : Word ℓ, continuePay s y k w) = finiteMass s y (ℓ+k) := by
  induction k generalizing ℓ with
  | zero => simp only [continuePay,finiteMass,Nat.add_zero]
  | succ k ih =>
    rw [Nat.add_succ,← Nat.succ_add,← ih (ℓ+1),CollatzUniformPrefixBound.sum_cons]
    exact sum_congr rfl fun w _ => by rw [continuePay]

theorem hit_total (s y N : ℕ) :
    (∑ ℓ ∈ range (N+1), hitMass s y N ℓ) ≤ finiteMass s y N := by
  have ha (M : ℕ) (hM : M ≤ N) :
      (∑ ℓ ∈ range (M+1), hitMass s y N ℓ) + pending s y N M = pending s y N 0 := by
    induction M with
    | zero => simp [hitMass,firstHit]
    | succ M ih =>
      rw [sum_range_succ,add_assoc,← hit_step s y (show M < N by omega)]
      exact ih (by omega)
  calc
    _ ≤ (∑ ℓ ∈ range (N+1), hitMass s y N ℓ) + pending s y N N :=
      le_add_of_nonneg_right (pending_nonneg _ _ _ _)
    _ = pending s y N 0 := ha N le_rfl
    _ ≤ ∑ w : Word 0, continuePay s y N w := by
      unfold pending
      rw [Nat.sub_zero]
      exact sum_le_sum fun w _ => by split <;> first | exact le_rfl | exact continue_nonneg _ _ _ _
    _ = finiteMass s y N := by rw [continue_total,Nat.zero_add]

theorem outer_hit_bound {ℓ r y q : ℕ} (hr : 2000 ≤ r) (hℓ : 321*r ≤ 200*ℓ)
    (keep : Word ℓ → Prop) (hkeep : ∀ w, wt w = 805*r/1000 → keep w → firstHit (805*r/1000) w)
    (p : Word ℓ → ℝ) (hp : ∀ w, p w ≤ 1) (N : ℕ) (hN : ℓ ≤ 2*N) :
    residueMean (outerWeight (805*r/1000) q y keep p) ≤
      1001/1000 * hitMass (805*r/1000) y (2*N) ℓ := by
  rw [outer_mean,sum_filter,hitMass,mul_sum,mul_sum]
  refine sum_le_sum ?_
  intro w _
  by_cases hw : PairSafe w ∧ wt w = 805*r/1000 ∧ keep w ∧ OnClass (805*r/1000) y w
  · rw [if_pos hw, if_pos (hkeep w hw.2.1 hw.2.2.1)]
    have hz : 0 ≤ (3:ℝ)^(805*r/1000) / 2^ℓ := by positivity
    refine (mul_le_of_le_one_right hz (hp w)).trans ?_
    linarith only [continued_outer hr hℓ w hw.1 hw.2.1 hw.2.2.2 N hN]
  · rw [if_neg hw,mul_zero]
    refine mul_nonneg (by norm_num) ?_
    split <;> first | exact continue_nonneg _ _ _ _ | exact le_rfl

/-- The outer mass bound required by CutAt. The retained lengths can be
any distinct central lengths, and the extra weights are at most one. -/
theorem outer_sum {n r y q : ℕ} (hr : 2000 ≤ r)
    (ℓ : Fin n → ℕ) (hinj : Function.Injective ℓ)
    (hℓ : ∀ i, 321*r ≤ 200*ℓ i) (keep : ∀ i, Word (ℓ i) → Prop)
    (hkeep : ∀ i w, wt w = 805*r/1000 → keep i w → firstHit (805*r/1000) w)
    (p : ∀ i, Word (ℓ i) → ℝ) (hp : ∀ i w, p i w ≤ 1) :
    (∑ i, residueMean (outerWeight (805*r/1000) q y (keep i) (p i))) ≤
      1001/1000 * stopped y (805*r/1000) := by
  let s := 805*r/1000
  have ht : Tendsto (fun N : ℕ => 2*N) atTop atTop :=
    tendsto_atTop.2 fun M => (eventually_ge_atTop M).mono (by intro N hN; omega)
  apply ge_of_tendsto (((finite_limit s y).comp ht).const_mul ((1001:ℝ)/1000))
  filter_upwards [eventually_ge_atTop (∑ i, ℓ i)] with N hN
  have hb (i : Fin n) : ℓ i ≤ 2*N := by
    have hh : ℓ i ≤ ∑ j, ℓ j := single_le_sum (fun j _ => Nat.zero_le (ℓ j)) (mem_univ i)
    omega
  have hsub : univ.image ℓ ⊆ range (2*N+1) := by
    intro k hk
    obtain ⟨i,_,rfl⟩ := mem_image.mp hk
    exact mem_range.mpr (Nat.lt_succ_of_le (hb i))
  calc
    _ ≤ ∑ i, (1001:ℝ)/1000 * hitMass s y (2*N) (ℓ i) :=
      sum_le_sum fun i _ => outer_hit_bound hr (hℓ i) (keep i) (hkeep i) (p i) (hp i) N (hb i)
    _ = (1001:ℝ)/1000 * ∑ k ∈ univ.image ℓ, hitMass s y (2*N) k := by
      rw [sum_image hinj.injOn,mul_sum]
    _ ≤ (1001:ℝ)/1000 * finiteMass s y (2*N) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      exact (sum_le_sum_of_subset_of_nonneg hsub
        (fun k _ _ => hit_nonneg s y (2*N) k)).trans (hit_total s y (2*N))

#print axioms hit_total
#print axioms outer_sum
end CollatzDeltaOne.Positive.Single.Stopped.Transfer.Difference.Words
end
