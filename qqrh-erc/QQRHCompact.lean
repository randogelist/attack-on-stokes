import QQRH_PartB.Spine.AbelReduction
import QQRH_PartB.Spine.BudgetHigh
import QQRH_PartB.Spine.BudgetMain
import QQRH_PartB.Spine.Factor
import QQRH_PartB.Spine.TermProof
import RHNative.ZeroExclusion
import RHMaster.QQRHClosure
import PrimeRootInfinitude

set_option autoImplicit false
set_option maxHeartbeats 4000000

/-!
Check only the six residue and multiplier pairs compatible with both
ends of a small edge modulo 24. The 960 admissible residues have
coordinates of sizes 4, 4, 6 and 10. Only the checked local inequalities
are needed from the table, so the proof is independent of the packing scheme.
-/
namespace QQRHPrimeRootArithmetic.PackedJump
open PrimeSeedAdmissibility

private def good (a : ℕ) : Prop :=
  (a % 8 = 1 ∨ a % 8 = 7) ∧ a % 3 ≠ 0

private instance decGood (a : ℕ) : Decidable (good a) := by
  unfold good
  infer_instance

-- The offset theorem handles 8 and 3 once, for both ends of a step.
private def coprimeRow (a : ℕ) : Prop :=
  a % 5 ≠ 0 ∧ a % 7 ≠ 0 ∧ a % 11 ≠ 0

private instance decCoprimeRow (a : ℕ) : Decidable (coprimeRow a) := by
  unfold coprimeRow
  infer_instance

private def admissibleRow (a : ℕ) : Prop := good a ∧ coprimeRow a

-- Count survival in the first 28 rounds, with five bits per row.
private def table : ℕ :=
  0xe1066100a70a3959da42be23ae5a97942b98e8a4294a5014a1e52b8942d98e766ac4d32eae6084210802108535405a0616246dae1981ee8e800000000000018c611806318cca9052033ac6000000000000042108420084142e843c00360ca54b6350150c63aadb401991b6eace3606aef1084210042089d8a4241b882f2108420c83190254b6350110c525cd91ac63182e6ca360e94a000000000000042108420084142e843c003604a4294a5014a1626ad4c01988764ac4b306ae10802108421086607a96638877200832108420a807a2085e188a0243b135980c0000000000000802108421086627a9663887742e843c08460e857b6355e18ca3aadb435991b6eace3606aef0802108421086617a9663887720c832108420e857b6355e18ca1a46b1b598142e6ca360694a10f029c6b9780e7b9e6e7a96010c6118c63181250da4e51840000000000000084290a5294a010f029c6b9780e7b9e6e7a96010c6118c63181250da4e51840000000000000084290a5294a010f029c6b9780e7b9e6e7a96010c6118c63181250da4e51840000000000000084290a5294a010f029c6b9780e7b9e6e7a96010c6118c63181250da4e51840000000000000084290a5294a00000000000000000000000000000000000000000000000000000000000000000000000000000802108421086607a96638877200832108420a807a2085e188a0243b135980c0000000000000802108421086607a96638877200832108420a807a2085e188a0243b135980c0000000000000802108421086607a96638877200832108420a807a2085e188a0243b135980c000000000000

private def label (a : ℕ) : ℕ :=
  let i := 240 * (a / 6 % 4) + 60 * (a % 5) + 10 * (a % 7) + a % 11 - 71
  Nat.shiftRight table (5 * i) % 32

private def localTest (a k : ℕ) : Prop :=
  let b := (2 * k * a + 1) % 9240
  coprimeRow b →
    (if label a < 28 then decide (label b < label a)
     else decide (label b < 12 ∨ (k = 1 ∧ 28 ≤ label b))) = true

private instance decLocal (a k : ℕ) : Decidable (localTest a k) := by
  unfold localTest
  infer_instance

private def blockTest (q : ℕ) : Prop :=
  (coprimeRow (24*q + 1) → localTest (24*q + 1) 3) ∧
  (coprimeRow (24*q + 7) → localTest (24*q + 7) 5) ∧
  (coprimeRow (24*q + 17) → localTest (24*q + 17) 3 ∧ localTest (24*q + 17) 4) ∧
  (coprimeRow (24*q + 23) → localTest (24*q + 23) 1 ∧ localTest (24*q + 23) 4)

private instance decBlock (q : ℕ) : Decidable (blockTest q) := by
  unfold blockTest
  infer_instance

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem checked : ∀ q : Fin 385, blockTest q.val := by
  decide +kernel

private theorem offsets : ∀ r : Fin 24, ∀ k : Fin 7, 1 ≤ k.val →
    good r.val → good ((2 * k.val * r.val + 1) % 24) →
    (r.val = 1 ∧ k.val = 3) ∨ (r.val = 7 ∧ k.val = 5) ∨
    (r.val = 17 ∧ k.val = 3) ∨ (r.val = 17 ∧ k.val = 4) ∨
    (r.val = 23 ∧ k.val = 1) ∨ (r.val = 23 ∧ k.val = 4) := by
  decide +kernel

private theorem good_of_row {a : ℕ} (h : admissibleRow a) : good (a % 24) := by
  unfold good
  rw [Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 24),
    Nat.mod_mod_of_dvd _ (by decide : 3 ∣ 24)]
  exact h.1

private theorem step_mod (a k d : ℕ) :
    (2*k*a+1) % d = (2*k*(a % d)+1) % d := by
  rw [Nat.add_mod (2*k*a) 1, Nat.add_mod (2*k*(a % d)) 1,
    Nat.mul_mod (2*k) a, Nat.mul_mod (2*k) (a % d), Nat.mod_mod]

private theorem edgeTest {a k : ℕ} (ha : a < 9240) (hrow : admissibleRow a)
    (hk : 1 ≤ k) (hk' : k ≤ 6) (hnext : admissibleRow ((2*k*a+1) % 9240)) :
    localTest a k := by
  have hs := good_of_row hnext
  rw [Nat.mod_mod_of_dvd _ (by decide : 24 ∣ 9240), step_mod a k 24] at hs
  have hc := offsets ⟨a % 24, Nat.mod_lt _ (by decide)⟩ ⟨k, by omega⟩ hk
    (good_of_row hrow) hs
  change (a%24 = 1 ∧ k = 3) ∨ (a%24 = 7 ∧ k = 5) ∨
    (a%24 = 17 ∧ k = 3) ∨ (a%24 = 17 ∧ k = 4) ∨
    (a%24 = 23 ∧ k = 1) ∨ (a%24 = 23 ∧ k = 4) at hc
  have hb : blockTest (a / 24) := checked ⟨a / 24, by omega⟩
  have ht : coprimeRow a → localTest a k := by
    rw [← Nat.div_add_mod a 24]
    rcases hc with ⟨h,rfl⟩ | ⟨h,rfl⟩ | ⟨h,rfl⟩ | ⟨h,rfl⟩ | ⟨h,rfl⟩ | ⟨h,rfl⟩
    all_goals rw [h]
    · exact hb.1
    · exact hb.2.1
    · exact fun hr => (hb.2.2.1 hr).1
    · exact fun hr => (hb.2.2.1 hr).2
    · exact fun hr => (hb.2.2.2 hr).1
    · exact fun hr => (hb.2.2.2 hr).2
  exact ht hrow.2

private def node (i : ℕ) := primeChain 5 i

private theorem nodePrime (i : ℕ) : Nat.Prime (node i) ∧ 3 ≤ node i :=
  primeChain_invariant (p := 5) (by decide) (by decide) i

private theorem nodeEdge (i : ℕ) : Admissible (node i) (node (i+1)) :=
  primeChain_admissible (p := 5) (by decide) (by decide) i

private theorem increasing : StrictMono node :=
  strictMono_nat_of_lt_succ fun i => primeChain_step_gt (p := 5) (by decide) (by decide) i

private theorem avoid {p d : ℕ} (hp : Nat.Prime p) (h1 : 1 < d) (hd : d < p) :
    p % d ≠ 0 := by
  intro h
  rcases (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero h) with h2 | h2 <;> omega

private theorem nodeRow (i : ℕ) (hi : 2 ≤ i) : admissibleRow (node i % 9240) := by
  obtain ⟨j,rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
  have hgt : 11 < node (j+1) := by
    have h0 := (nodeEdge 0).lower_bound
    have hn0 : node 0 = 5 := rfl
    have hle : 11 ≤ node (0 + 1) := by omega
    exact lt_of_le_of_lt hle (increasing (show 0 + 1 < j + 1 by omega))
  have hp := (nodePrime (j+1)).1
  have h8 : node (j+1) % 8 = 1 ∨ node (j+1) % 8 = 7 := by
    have htwo : 2 ∣ node (j+1) - 1 :=
      dvd_trans (Nat.dvd_mul_right 2 (node j)) (nodeEdge j).progression
    by_contra hb
    have hroot := isPrimeRoot_of_mod_eight hp (by omega)
    exact hroot.2.2 ⟨node j, (nodePrime j).1, (nodePrime j).2, rfl⟩
  unfold admissibleRow good coprimeRow
  rw [Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 9240),
      Nat.mod_mod_of_dvd _ (by decide : 3 ∣ 9240),
      Nat.mod_mod_of_dvd _ (by decide : 5 ∣ 9240),
      Nat.mod_mod_of_dvd _ (by decide : 7 ∣ 9240),
      Nat.mod_mod_of_dvd _ (by decide : 11 ∣ 9240)]
  exact ⟨⟨h8, avoid hp (by decide) (by omega)⟩, avoid hp (by decide) (by omega),
    avoid hp (by decide) (by omega), avoid hp (by decide) (by omega)⟩

private def height (i : ℕ) := label (node i % 9240)

private theorem smallEdge {i : ℕ} (hi : 2 ≤ i)
    (hs : node (i+1) < 14 * node i + 1) :
    (height (i+1) < height i ∨ 28 ≤ height i) ∧
    (28 ≤ height i → 12 ≤ height (i+1) →
      node (i+1) = 2 * node i + 1 ∧ 28 ≤ height (i+1)) := by
  obtain ⟨k, hk⟩ := (nodeEdge i).progression
  have hl := (nodeEdge i).lower_bound
  have hp := (nodePrime i).2
  have hq : node (i+1) = 2 * k * node i + 1 := by
    rw [Nat.mul_right_comm 2 k (node i), ← hk]
    omega
  have hk1 : 1 ≤ k := by
    by_contra h
    have he : k = 0 := by omega
    rw [he, mul_zero, zero_mul] at hq
    omega
  have hk6 : k ≤ 6 := by
    by_contra h
    have hle := Nat.mul_le_mul_right (node i) (show 14 ≤ 2*k by omega)
    omega
  have hres : node (i+1) % 9240 = (2*k*(node i % 9240)+1) % 9240 := by
    rw [hq, step_mod (node i) k 9240]
  have hnext := nodeRow (i+1) (by omega)
  have hn := hnext
  rw [hres] at hn
  have hcheck := edgeTest (Nat.mod_lt _ (by decide : 0 < 9240)) (nodeRow i hi) hk1 hk6 hn
  dsimp only [localTest] at hcheck
  rw [← hres] at hcheck
  have ht := hcheck hnext.2
  change (if height i < 28 then decide (height (i+1) < height i)
    else decide (height (i+1) < 12 ∨ (k = 1 ∧ 28 ≤ height (i+1)))) = true at ht
  split at ht <;> simp only [decide_eq_true_eq] at ht
  · exact ⟨Or.inl ht, fun h => False.elim (by omega)⟩
  · refine ⟨Or.inr (by omega), fun _ h => ?_⟩
    obtain ⟨he,hb⟩ := ht.resolve_left (not_lt_of_ge h)
    exact ⟨by rw [hq, he, mul_one], hb⟩

private theorem survives (d : ℕ) (hd : d ≤ 28) {i : ℕ} (hi : 2 ≤ i)
    (hs : ∀ j : ℕ, i ≤ j → j < i + d → node (j+1) < 14 * node j + 1) :
    d ≤ height i := by
  induction d generalizing i with
  | zero => simp
  | succ d ih =>
    have hnext := ih (i := i+1) (by omega) (by omega)
      (fun j hj hj' => hs j (by omega) (by omega))
    have hr := (smallEdge hi (hs i le_rfl (by omega))).1
    omega

-- After 28 small steps the starting residue is in the stable set.
-- An exit leaves at most 11 further small steps.
private theorem forced (i L : ℕ) (hi : 2 ≤ i) (hstart : 28 ≤ height i)
    (hs : ∀ j : ℕ, i ≤ j → j < i + L + 12 → node (j+1) < 14 * node j + 1) :
    node (i + L) + 1 = 2 ^ L * (node i + 1) ∧ 28 ≤ height (i+L) := by
  induction L with
  | zero => simpa using hstart
  | succ L ih =>
    obtain ⟨hprev,hprevH⟩ := ih (fun j hj hj' => hs j hj (by omega))
    have htail := survives 12 (by decide) (i := i+L+1) (by omega)
      (fun j hj hj' => hs j (by omega) (by omega))
    obtain ⟨hstep,hb⟩ := (smallEdge (i := i+L) (by omega)
      (hs (i+L) (by omega) (by omega))).2 hprevH htail
    refine ⟨?_, hb⟩
    rw [show i + L.succ = i + L + 1 by omega, hstep, pow_succ]
    calc
      _ = 2 * (node (i+L) + 1) := by omega
      _ = _ := by rw [hprev, Nat.mul_left_comm 2 (2 ^ L), Nat.mul_assoc (2 ^ L) 2]

private theorem obstruct (t : ℕ)
    (h : node (t+2 + (node t - 1)) + 1 =
       2 ^ (node t - 1) * (node (t+2) + 1)) : False := by
  let a := node t
  let r := node (t+1)
  let p := node (t+2)
  let b := node (t+2 + (a-1))
  have ha : 1 ≤ a := le_trans (by decide : 1 ≤ 3) (nodePrime t).2
  have hr : 1 < r := (nodePrime (t+1)).1.one_lt
  have hp : r < p := increasing (show t+1 < t+2 by omega)
  have hb : r < b := increasing (show t+1 < t+2+(a-1) by omega)
  have hdiv : r ∣ p - 1 :=
    dvd_trans (Nat.dvd_mul_left r 2) (nodeEdge (t+1)).progression
  obtain ⟨x,hx⟩ := hdiv
  obtain ⟨y,hy⟩ := (show r ∣ mersenne a from (nodeEdge t).divides)
  have h2 : 2 ^ (a-1) * 2 = r * y + 1 := by
    rw [← pow_succ, Nat.sub_add_cancel ha, ← hy]
    exact (succ_mersenne a).symm
  have hbad : r ∣ b := by
    refine ⟨2 ^ (a-1) * x + y, ?_⟩
    suffices he : b+1 = r*(2 ^ (a-1)*x+y)+1 from Nat.add_right_cancel he
    calc
      b+1 = 2 ^ (a-1) * (p+1) := h
      _ = 2 ^ (a-1) * (r*x+2) := by rw [show p+1 = r*x+2 by omega]
      _ = 2 ^ (a-1) * (r*x) + (r*y+1) := by rw [Nat.mul_add, h2]
      _ = _ := by
        rw [Nat.mul_add r (2 ^ (a-1) * x) y, Nat.mul_left_comm r (2 ^ (a-1)) x, Nat.add_assoc]
  have hprime : Nat.Prime b := (nodePrime _).1
  rcases (Nat.dvd_prime hprime).mp hbad with he | he <;> omega

/-- A small-edge path of length 28 must start in the stable set.
    The preceding prime obstructs a run of p_(n-2) - 1 doubling steps. -/
theorem jump14Window (n : ℕ) (hn : 2 ≤ n) :
    ∃ i : ℕ, n ≤ i ∧ i < n + max 28 (primeChain 5 (n - 2) + 11) ∧
      14 * primeChain 5 i + 1 ≤ primeChain 5 (i + 1) := by
  obtain ⟨t,rfl⟩ : ∃ t, n = t+2 := ⟨n-2, by omega⟩
  change ∃ i : ℕ, t+2 ≤ i ∧ i < t+2 + max 28 (node t + 11) ∧
    14 * node i + 1 ≤ node (i+1)
  by_contra hb
  have hs : ∀ j : ℕ, t+2 ≤ j → j < t+2 + max 28 (node t + 11) →
      node (j+1) < 14 * node j + 1 :=
    fun j hj hj' => lt_of_not_ge (fun h => hb ⟨j,hj,hj',h⟩)
  have hstart := survives 28 le_rfl hn (fun j hj hj' => hs j hj (by omega))
  have ha := (nodePrime t).2
  exact obstruct t (forced (t+2) (node t-1) hn hstart
    (fun j hj hj' => hs j hj (by omega))).1

theorem jump14Tight (n : ℕ) (hn : 2 ≤ n) :
    ∃ i : ℕ, n ≤ i ∧ i < n + primeChain 5 (n - 2) + 26 ∧
      14 * primeChain 5 i + 1 ≤ primeChain 5 (i + 1) := by
  obtain ⟨i,hi,hu,h⟩ := jump14Window n hn
  have ha : 3 ≤ primeChain 5 (n - 2) := (nodePrime _).2
  exact ⟨i,hi,by omega,h⟩

theorem jump14 : PrimeRootJump14 := by
  intro n hn
  obtain ⟨i,hi,hu,h⟩ := jump14Tight n hn
  exact ⟨i,hi,Nat.lt_succ_of_lt hu,h⟩

theorem jump14Infinite : PrimeRootJump14Infinite := by
  intro N
  obtain ⟨i,hi,_,h⟩ := jump14Window (max N 2) (le_max_right _ _)
  exact ⟨i, (le_max_left _ _).trans hi, h⟩

end QQRHPrimeRootArithmetic.PackedJump

/-! Part B. The derivative is nonnegative all the way to the lower cutoff.
Its integral is a boundary difference. No second Gaussian tail is needed. -/
namespace QQRHPrimeRootArithmetic.PartB.Compact
open MeasureTheory
noncomputable section

private theorem logFour : Real.log 4 ≤ 2 := by
  rw [show (4 : ℝ) = 2 * 2 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
  linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]

private theorem upperBoundary {m h : ℕ} {b : Bool} {N a c : ℝ}
    (p : BudgetParams m h b N a c) :
    gaussWeight m h b (Real.exp c) * (Real.log 4 * Real.exp c) ≤
      2 * Real.exp (-(N / 8)) := by
  rw [mul_left_comm]
  have hb := p.boundary_tail (v := c) (Or.inr le_rfl)
  exact (mul_le_mul_of_nonneg_left (le_abs_self _) (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 4))).trans
    (mul_le_mul logFour hb (abs_nonneg _) (by norm_num))

theorem lowTail {m h : ℕ} {b : Bool} {N a c : ℝ} (p : BudgetParams m h b N a c) :
    (∫ x in (1 : ℝ)..Real.exp a, |deriv (gaussWeight m h b) x| * (Real.log 4 * x)) ≤
      2 * Real.exp (-(N / 8)) := by
  let f := gaussWeight m h b
  let T := Real.exp a
  have ht := p.tpos
  have hT : 1 ≤ T := (le_add_of_nonneg_left p.apos.le).trans (Real.add_one_le_exp a)
  have incl : Set.uIcc 1 T ⊆ Set.Ioi (0 : ℝ) := by
    rw [Set.uIcc_of_le hT]
    exact fun _ hx => zero_lt_one.trans_le hx.1
  have hc : ContinuousOn (deriv f) (Set.uIcc 1 T) :=
    (gaussWeight_deriv_continuous m h b).mono incl
  have hd : (∫ x in (1 : ℝ)..T, deriv f x) = f T - f 1 := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := f) (f' := deriv f)
      ?_ hc.intervalIntegrable
    intro x hx
    exact ((gaussWeight_smooth m h b).differentiableOn_one.differentiableAt
      (isOpen_Ioi.mem_nhds (incl hx))).hasDerivAt

  have he : f T * T ≤ Real.exp (-(N/8)) :=
    (le_abs_self _).trans (p.boundary_tail (v := a) (Or.inl le_rfl))
  calc
    _ ≤ ∫ x in (1 : ℝ)..T, (2 * T) * deriv f x := by
      have hleft : ContinuousOn (fun x => |deriv f x| * (Real.log 4 * x)) (Set.uIcc 1 T) :=
        hc.abs.mul (continuousOn_const.mul continuousOn_id)
      have hright : ContinuousOn (fun x => (2 * T) * deriv f x) (Set.uIcc 1 T) :=
        continuousOn_const.mul hc
      refine intervalIntegral.integral_mono_on hT hleft.intervalIntegrable
        hright.intervalIntegrable ?_
      intro x hx
      have hx0 : 0 < x := zero_lt_one.trans_le hx.1
      have hl : Real.log x ≤ a := (Real.log_le_iff_le_exp hx0).mpr hx.2
      have hdrift : scoreDrift m h b (Real.log x) ≤ -(1/2) := by
        unfold scoreDrift
        rw [div_le_iff₀ (by positivity)]
        linarith only [hl, p.left, p.ylo, p.thi, p.large]
      have hpos : 0 ≤ scoreSlope m h b (Real.log x) := by
        unfold scoreSlope
        exact mul_nonneg (by linarith only [hdrift]) (by unfold scoreBell; positivity)
      have hd' := gaussWeight_deriv_exp m h b (Real.log x)
      rw [Real.exp_log hx0] at hd'
      have hn : 0 ≤ deriv f x := by
        apply le_of_mul_le_mul_left _ hx0
        rw [mul_zero]
        change 0 ≤ x * deriv (gaussWeight m h b) x
        rw [hd']
        exact mul_nonneg (Real.exp_pos _).le hpos
      change |deriv f x| * (Real.log 4 * x) ≤ (2 * T) * deriv f x
      rw [abs_of_nonneg hn, mul_comm (deriv f x)]
      exact mul_le_mul_of_nonneg_right (mul_le_mul logFour hx.2 hx0.le (by norm_num)) hn
    _ = 2 * (f T * T - f 1 * T) := by
      rw [intervalIntegral.integral_const_mul, hd, mul_assoc, mul_comm T, sub_mul]
    _ ≤ _ := by
      have hf : 0 ≤ f 1 * T := by unfold f gaussWeight T; positivity
      exact mul_le_mul_of_nonneg_left ((sub_le_self _ hf).trans he) (by norm_num)


-- Use the width inequalities already at m ≥ 64.
private theorem log_primeCut (m : ℕ) :
    Real.log (primeCut m) = 4 * (m : ℝ) ^ 2 * Real.log 2 := by
  unfold primeCut
  rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
  push_cast
  rfl

private theorem parameters_of_width {m h : ℕ} (hm : (64 : ℝ) ≤ m)
    (hh : h ∈ widths m) (b : Bool) :
    BudgetParams m h b ((m : ℝ)^2) (2 * (m : ℝ)^2 / 3) (Real.log (primeCut m)) := by
  obtain ⟨_,_,hl,hu⟩ := Finset.mem_filter.mp hh
  have hlo : (4 : ℝ) * m ≤ (h : ℝ)^2 := by exact_mod_cast hl
  have hup : (4 : ℝ) * h ≤ m := by exact_mod_cast hu
  have hm0 : (0 : ℝ) < m := by linarith
  have hm2 : (1024 : ℝ) ≤ (m : ℝ)^2 := by nlinarith
  have ht : heatTime h = (h : ℝ)^2 / 4 + 1 / 8 := by
    unfold heatTime timeParam
    push_cast
    rfl
  have hu2 := pow_le_pow_left₀ (by positivity) hup 2
  have hcen : center m h b = (m : ℝ) ^ 2 +
      (if b then (h : ℝ) / (2 * (m : ℝ)) else 0) := by
    cases b <;> simp [center, centerParam]
  have hrat : (h : ℝ) / (2 * (m : ℝ)) ≤ 1 / 8 := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  refine ⟨hm2, by linarith, by linarith, ?_, ?_, rfl, ?_, ?_⟩
  · rw [hcen]
    apply le_add_of_nonneg_right
    split <;> positivity
  · rw [hcen]
    apply add_le_add le_rfl
    split
    · exact hrat
    · norm_num
  · rw [log_primeCut]
    have hlog : (1 : ℝ) / 2 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    linarith only [mul_le_mul_of_nonneg_left hlog (sq_nonneg (m : ℝ))]
  · rw [log_primeCut]
    have hlog : Real.log 2 ≤ (3 : ℝ) / 4 := by linarith [Real.log_two_lt_d9]
    linarith only [mul_le_mul_of_nonneg_left hlog (sq_nonneg (m : ℝ))]

/-- A logarithmic size condition absorbs both powers of N = m². -/
private theorem poly_exp_bound {A S m : ℝ} (hA : 0 < A) (hm : 64 ≤ m)
    (hsize : 16 * Real.log (8 + A * (72 + 2 * |S|)) ≤ m ^ 2) :
    (8 + A * (64 * (m ^ 2) ^ 2 + 8 * m ^ 2 + 2 * |S|)) *
      Real.exp (-(m ^ 2 / 8)) ≤ 1 := by
  let C := 8 + A * (72 + 2 * |S|)
  have hm0 : 0 < m := by linarith
  have hn : 1 ≤ m ^ 2 := by nlinarith
  have hsq : m ^ 2 ≤ (m ^ 2) ^ 2 := by nlinarith only [hn]
  have he : C * (m ^ 2) ^ 2 ≤ Real.exp (m ^ 2 / 8) := by
    have hc : 0 < C := by unfold C; positivity
    apply (Real.log_le_iff_le_exp (by positivity)).mp
    rw [Real.log_mul hc.ne' (by positivity), Real.log_pow, Real.log_pow]
    push_cast
    unfold C
    linarith only [hsize, Real.log_le_sub_one_of_pos hm0, mul_le_mul_of_nonneg_right hm hm0.le]
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _), one_mul]
  have hs := mul_le_mul_of_nonneg_left (hn.trans hsq) (abs_nonneg S)
  unfold C at he
  linarith only [he, hn.trans hsq, mul_le_mul_of_nonneg_left hsq hA.le,
    mul_le_mul_of_nonneg_left hs hA.le]

/-- Every m beyond this explicit threshold works for every allowed width and shift. -/
theorem budgetAt {A S : ℝ} (hA : 0 < A) {m : ℕ}
    (hm : max 64 (Real.sqrt (16 * Real.log (8 + A * (72 + 2 * |S|)))) ≤ (m : ℝ))
    {h : ℕ} (hh : h ∈ widths m) (b : Bool) :
    ∃ T : ℝ, (40 : ℝ) ^ 8 ≤ T ∧ T ≤ primeCut m ∧ gaussianBudget A S T m h b ≤ 3 := by
  let N := (m : ℝ)^2
  let a := 2 * N / 3
  let c := Real.log (primeCut m)
  have hm' : (64 : ℝ) ≤ m := (le_max_left _ _).trans hm
  have hL := (Real.sqrt_le_iff.mp ((le_max_right _ _).trans hm)).2
  have p : BudgetParams m h b N a c := parameters_of_width hm' hh b
  have hp : (0 : ℝ) < primeCut m := by unfold primeCut; positivity
  have hX : Real.exp c = primeCut m := Real.exp_log hp
  have hT : (40 : ℝ)^8 ≤ Real.exp a := by
    apply (Real.log_le_iff_le_exp (by positivity)).mp
    rw [Real.log_pow]
    push_cast
    linarith only [p.left, p.large, Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 40)]
  have hTX : Real.exp a ≤ primeCut m := (Real.exp_le_exp.mpr p.ac).trans hX.le
  refine ⟨Real.exp a, hT, hTX, ?_⟩
  have he := poly_exp_bound (A := A) (S := S) hA hm' hL
  change (8 + A * (64 * N ^ 2 + 8 * N + 2 * |S|)) * Real.exp (-(N / 8)) ≤ 1 at he
  have h₁ := budget_main p
  have h₂ := upperBoundary p
  have h₃ := lowTail p
  have h₄ := budget_high (A := A) (S := S) p hA
  rw [hX] at h₁ h₂ h₄
  simp only [gaussianBudget]
  linarith only [he, h₁, h₂, h₃, h₄]

theorem budget : GaussianBudget := by
  intro A S hA
  obtain ⟨k, hk⟩ := exists_nat_ge (max 64 (Real.sqrt (16 * Real.log (8 + A * (72 + 2 * |S|)))))
  exact ⟨k, fun m hm _ hh b => budgetAt (S := S) hA (hk.trans (Nat.cast_le.mpr hm)) hh b⟩

/-- Apply the interval certificates at the actual score parameters. -/
theorem rounding : TermRounding := by
  intro m _ h _ b
  have ht : 0 < timeParam h := by unfold timeParam; positivity
  refine ⟨(Enclosure.mainTracks (timeParam h) (centerParam m h b)).accurate (scale_pos m), ?_⟩
  intro p hp
  have hp' : Nat.Prime p := (Finset.mem_filter.mp hp).2
  exact (Enclosure.primeTracks _ (centerParam m h b) ht p hp'.two_le).accurate (scale_pos m)

end
end QQRHPrimeRootArithmetic.PartB.Compact

namespace QQRHPrimeRootArithmetic.Compact

/-- Only right-strip points need a witness slope. The first premise is
    redundant in this direction, just as in the original Part A. -/
theorem partA (K : ℕ → ℕ) :
    CX_this K → (RHMaster.CofinalSlopeQQRH → _root_.RiemannHypothesis) := by
  intro _ slopes
  apply RHNative.riemannHypothesis_of_zeroFreeRightStrip
  intro s hs h₁
  have hd : 0 < |s.re - 1 / 2| := abs_pos.mpr (sub_ne_zero.mpr hs.ne')
  obtain ⟨m, hm, hw⟩ := slopes ((|s.im| + 1) / |s.re - 1 / 2|)
    (div_pos (add_pos_of_nonneg_of_pos (abs_nonneg _) one_pos) hd)
  have h₀ : 0 < s.re := (half_pos (show (0 : ℝ) < 1 from one_pos)).trans hs
  exact hw s h₀ h₁ ((lt_add_of_pos_right _ one_pos).trans_le ((div_le_iff₀ hd).mp hm))

/-- At the scale exp(2 / (Re z - 1/2)) a right-hand zero would give exp 2 ≤ 2. -/
theorem reflectCap : _root_.RiemannHypothesis := by
  apply RHNative.riemannHypothesis_of_zeroFreeRightStrip
  intro z hhalf hone hzeta
  have hz : z ∈ RHRed.Box.zeros (|z.im| + 1) := by
    refine ⟨(half_pos (show (0 : ℝ) < 1 from one_pos)).trans hhalf, hone,
      lt_add_of_pos_right _ one_pos, ?_⟩
    simpa only [DirichletCharacter.LFunction_modOne_eq] using hzeta
  have hd : 0 < z.re - 1/2 := sub_pos.mpr hhalf
  let y : ℝ := 2 / (z.re - 1/2)
  have hy : 4 ≤ y := (le_div_iff₀ hd).mpr (by linarith only [hone])
  have he : 4 ≤ Real.exp y := by linarith only [hy, Real.add_one_le_exp y]
  have hc := RHRed.Box.cap he hz
  rw [Real.sqrt_eq_rpow, ← Real.exp_mul, ← Real.exp_mul] at hc
  have h₂ := (div_le_iff₀ (Real.exp_pos _)).mpr hc
  have hprod : y * (z.re - 1/2) = 2 := div_mul_cancel₀ _ hd.ne'
  rw [← Real.exp_sub, ← mul_sub, hprod] at h₂
  linarith only [h₂, Real.add_one_le_exp 2]

theorem cofinal : RHMaster.CofinalSlopeQQRH :=
  RHMaster.cofinalSlopeQQRH_of_all (RHMaster.allSlopeQQRH_of_rh reflectCap)

/-- Reassemble the same score, jumps, equivalence and arithmetic witness. -/
theorem partB : CX_this PartB.score :=
  let hf := PartB.factor16_of_eventual PartB.Compact.rounding
    (PartB.eventualRaw_of_budget PartB.Compact.budget)
  ⟨⟨PackedJump.jump14, PackedJump.jump14Infinite,
    ⟨fun _ => reflectCap, fun _ => hf⟩⟩, hf⟩

theorem partAB : _root_.RiemannHypothesis :=
  partA PartB.score partB cofinal

theorem unified :
    (∀ K : ℕ → ℕ, CX_this K → (RHMaster.CofinalSlopeQQRH → _root_.RiemannHypothesis)) ∧
    CX_this PartB.score ∧
    RHMaster.CofinalSlopeQQRH ∧
    _root_.RiemannHypothesis :=
  ⟨partA, partB, cofinal, partAB⟩

end QQRHPrimeRootArithmetic.Compact

#check QQRHPrimeRootArithmetic.PackedJump.jump14Window
#check QQRHPrimeRootArithmetic.PackedJump.jump14Tight
#check QQRHPrimeRootArithmetic.PackedJump.jump14
#check QQRHPrimeRootArithmetic.PackedJump.jump14Infinite
#check QQRHPrimeRootArithmetic.PartB.Compact.lowTail
#check QQRHPrimeRootArithmetic.PartB.Compact.budgetAt
#check QQRHPrimeRootArithmetic.Compact.reflectCap
#check QQRHPrimeRootArithmetic.Compact.partA
#check QQRHPrimeRootArithmetic.Compact.partB
#check QQRHPrimeRootArithmetic.Compact.partAB
#check QQRHPrimeRootArithmetic.Compact.unified
#print axioms QQRHPrimeRootArithmetic.Compact.unified
