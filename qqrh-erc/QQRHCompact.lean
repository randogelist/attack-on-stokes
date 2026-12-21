import QQRH_PartB.main
import RHMaster.QQRHClosure
import PrimeRootInfinitude

set_option autoImplicit false
set_option maxHeartbeats 4000000

/-!
Quantitative prime-root jumps. The finite certificate stores the number
of rounds (capped at 28) for which each residue survives. Only the local
inequalities proved by the checker are used. No assumption on primality
of any fixed record seed is needed.
-/

namespace QQRHPrimeRootArithmetic.PackedJump
open PrimeSeedAdmissibility

private def admissibleRow (a : ℕ) : Prop :=
  (a % 8 = 1 ∨ a % 8 = 7) ∧
  a % 3 ≠ 0 ∧ a % 5 ≠ 0 ∧ a % 7 ≠ 0 ∧ a % 11 ≠ 0

private instance decAdm (a : ℕ) : Decidable (admissibleRow a) := by
  unfold admissibleRow
  infer_instance

-- The possible offsets mod 24 are 1, 7, 17, 23. Each aligned block of six
-- therefore needs only one 5-bit label. The kernel checks the transitions.
-- Start with S₀ the admissible residues. Keep a in Sᵢ₊₁ iff it is
-- admissible and some (2*k*a+1) mod 9240, 1 ≤ k ≤ 6, belongs to Sᵢ.
-- The label is the count of memberships in S₁ through S₂₈.
private def table : ℕ :=
  0xe0073030b20000000400b3700006400140010000a9000054e1d2c0800220a0000b00000804728cb004e6020000995e000404cbc00000370800002940980102804000024000000006000ca3000010081850000105c01b0001000b02c9a0000001800566a0b0443014001000061080001c1a0c0f00000b80009340000060210a00056118000d4860206c2e2c000006f88000038e08a80c0126000140680000000005099000e10001468000100001940008063040a00000025c0005000c04a40140010000490a000001a800b0370000000760000806a29004054e120000dea20404c490000000474000005a60b080088de0000043000000020010b4001410001008000104200540020060004a3000001bc0035840e05c4014001000000c8004ee101800066a080000850000806209083001c12000088000601248a00000060280000296004c08d4860002c2500000006000016000e10080c00000105400b00000006050990000041c0094b20900040100008000010a0069e0bdc0803000100003440008073290b20000120000b9b0000640a60000006aa8000034e0d2c08dea20000c49000000040010b0002600080090000104001bc0040037000b400000380003384088424014001000068ca006c01cbc180244070000ab0000800b0009a046e100000766a008443850000006260000001c0b8c0f30000001243000000060010a00016100808d0000086c01ac001806f00016000006280004260a8540004000000029080044e1e1c1404720900000140008063010a0069e020000b5000284a4cc0000007348000000007880bb8f0000240480000006002004000e10080808000104c01800028047010b00000058800099e0104040140010000290a005d419001002440080000540008060288a306c01180007d840485c4ab0000000b0000004ae001800366a000043300000006001c83001c10080f88000001201b4000006000ca00000084c0075460d06c2000001000088000038e18a80c04260c00006b0000000629099014e120000ac32068004b00000006300000069e00dc089d000000a43000000060030b2000010080b50000006401e0003006a02004000001ac0036a20984c4000001000040ca005a60b0800005e008000cbc0008037290b405d412000001840884240200000060680000040073c1835840001c4700000000002c9a002e1008007000010440050003806201c8300000a0c0048000b81240140000000290a003d6184c08054607800062c000806f28016010e11800001a60a8540c20000000620000044e069c14ac32000004b000000060040a0001e000408b0000104a01c400

private def label (a : ℕ) : ℕ := Nat.shiftRight table (5 * (a / 6)) % 32

private def localTest (a k : ℕ) : Prop :=
  let b := (2 * k * a + 1) % 9240
  admissibleRow b →
    (label b < label a ∨ 28 ≤ label a) ∧ (28 ≤ label b → k = 1)

private instance decLocal (a k : ℕ) : Decidable (localTest a k) := by
  unfold localTest
  infer_instance

private def rowTest (a : ℕ) : Prop :=
  a < 9240 → admissibleRow a →
    localTest a 1 ∧ localTest a 2 ∧ localTest a 3 ∧
    localTest a 4 ∧ localTest a 5 ∧ localTest a 6

private instance decRow (a : ℕ) : Decidable (rowTest a) := by
  unfold rowTest
  infer_instance

private def blockTest (q : ℕ) : Prop :=
  rowTest (24*q + 1) ∧ rowTest (24*q + 7) ∧
  rowTest (24*q + 17) ∧ rowTest (24*q + 23)

private instance decBlock (q : ℕ) : Decidable (blockTest q) := by
  unfold blockTest
  infer_instance

private def inspect : ℕ → ℕ → Bool
  | 0, a => decide (blockTest a)
  | d + 1, a => inspect d a && inspect d (a + 2 ^ d)

private theorem sound (d a : ℕ) (h : inspect d a = true) :
    ∀ x : ℕ, a ≤ x → x < a + 2 ^ d → blockTest x := by
  induction d generalizing a with
  | zero =>
    intro x hx hxa
    have he : x = a := by rw [pow_zero] at hxa; omega
    subst x
    exact of_decide_eq_true (show decide (blockTest a) = true from h)
  | succ d ih =>
    intro x hx hxa
    rw [inspect, Bool.and_eq_true] at h
    rw [pow_succ] at hxa
    by_cases hlt : x < a + 2 ^ d
    · exact ih a h.1 x hx hlt
    · exact ih (a + 2 ^ d) h.2 x (by omega) (by omega)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem checked : inspect 9 0 = true := by
  decide +kernel

private theorem offsets : ∀ r : Fin 24,
    (r.val % 8 = 1 ∨ r.val % 8 = 7) → r.val % 3 ≠ 0 →
    r.val = 1 ∨ r.val = 7 ∨ r.val = 17 ∨ r.val = 23 := by
  decide +kernel

private theorem edgeTest {a k : ℕ} (ha : a < 9240) (hrow : admissibleRow a)
    (hk : 1 ≤ k) (hk' : k ≤ 6) : localTest a k := by
  have hb := sound 9 0 checked (a / 24) (Nat.zero_le _) (by norm_num; omega)
  have ht : rowTest a := by
    have hc := offsets ⟨a % 24, Nat.mod_lt _ (by decide)⟩
    simp only [Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 24),
      Nat.mod_mod_of_dvd _ (by decide : 3 ∣ 24)] at hc
    rw [← Nat.div_add_mod a 24]
    rcases hc hrow.1 hrow.2.1 with h | h | h | h
    · rw [h]; exact hb.1
    · rw [h]; exact hb.2.1
    · rw [h]; exact hb.2.2.1
    · rw [h]; exact hb.2.2.2
  obtain ⟨h1,h2,h3,h4,h5,h6⟩ := ht ha hrow
  interval_cases k <;> assumption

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
  unfold admissibleRow
  rw [Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 9240),
      Nat.mod_mod_of_dvd _ (by decide : 3 ∣ 9240),
      Nat.mod_mod_of_dvd _ (by decide : 5 ∣ 9240),
      Nat.mod_mod_of_dvd _ (by decide : 7 ∣ 9240),
      Nat.mod_mod_of_dvd _ (by decide : 11 ∣ 9240)]
  exact ⟨h8, avoid hp (by decide) (by omega), avoid hp (by decide) (by omega),
    avoid hp (by decide) (by omega), avoid hp (by decide) (by omega)⟩

private def height (i : ℕ) := label (node i % 9240)

private theorem smallEdge {i : ℕ} (hi : 2 ≤ i)
    (hs : node (i+1) < 14 * node i + 1) :
    (height (i+1) < height i ∨ 28 ≤ height i) ∧
    (28 ≤ height (i+1) → node (i+1) = 2 * node i + 1) := by
  obtain ⟨k, hk⟩ := (nodeEdge i).progression
  have hl := (nodeEdge i).lower_bound
  have hp := (nodePrime i).2
  have hq : node (i+1) = 2 * k * node i + 1 := by
    rw [show 2 * k * node i = 2 * node i * k by ring, ← hk]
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
    rw [hq, Nat.add_mod (2*k*node i) 1, Nat.add_mod (2*k*(node i % 9240)) 1,
      Nat.mul_mod (2*k) (node i), Nat.mul_mod (2*k) (node i % 9240), Nat.mod_mod]
  have hcheck := edgeTest (Nat.mod_lt _ (by decide : 0 < 9240)) (nodeRow i hi) hk1 hk6
  dsimp only [localTest] at hcheck
  rw [← hres] at hcheck
  obtain ⟨hr, hu⟩ := hcheck (nodeRow (i+1) (by omega))
  refine ⟨hr, fun h => ?_⟩
  have he : k = 1 := hu h
  rw [hq, he, mul_one]

private theorem survives (d : ℕ) {i : ℕ} (hi : 2 ≤ i)
    (hs : ∀ j : ℕ, i ≤ j → j < i + d → node (j+1) < 14 * node j + 1) :
    min d 28 ≤ height i := by
  induction d generalizing i with
  | zero => simp
  | succ d ih =>
    have hnext := ih (i := i+1) (by omega)
      (fun j hj hj' => hs j (by omega) (by omega))
    have hr := (smallEdge hi (hs i le_rfl (by omega))).1
    by_cases hd : d < 28
    · rw [min_eq_left hd.le] at hnext
      rw [min_eq_left (show d.succ ≤ 28 by omega)]
      omega
    · rw [min_eq_right (le_of_not_gt hd)] at hnext
      rw [min_eq_right (show 28 ≤ d.succ by omega)]
      omega

private theorem forced (i L : ℕ) (hi : 2 ≤ i)
    (hs : ∀ j : ℕ, i ≤ j → j < i + L + 28 → node (j+1) < 14 * node j + 1) :
    node (i + L) + 1 = 2 ^ L * (node i + 1) := by
  induction L with
  | zero => simp
  | succ L ih =>
    have htail := survives 28 (i := i+L+1) (by omega)
      (fun j hj hj' => hs j (by omega) (by omega))
    have hstep := (smallEdge (i := i+L) (by omega)
      (hs (i+L) (by omega) (by omega))).2 htail
    have hprev := ih (fun j hj hj' => hs j hj (by omega))
    rw [show i + L.succ = i + L + 1 by omega, hstep, pow_succ]
    calc
      _ = 2 * (node (i+L) + 1) := by omega
      _ = _ := by rw [hprev]; ring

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
      _ = _ := by ring
  have hprime : Nat.Prime b := (nodePrime _).1
  rcases (Nat.dvd_prime hprime).mp hbad with he | he <;> omega

/-- Some edge in the specified finite interval expands by at least 14. -/
theorem jump14 : PrimeRootJump14 := by
  intro n hn
  obtain ⟨t,rfl⟩ : ∃ t, n = t+2 := ⟨n-2, by omega⟩
  change ∃ i : ℕ, t+2 ≤ i ∧ i < t+2 + node t + 27 ∧
    14 * node i + 1 ≤ node (i+1)
  by_contra hb
  apply obstruct t
  apply forced (t+2) (node t - 1) hn
  intro j hj hj'
  have ha := (nodePrime t).2
  exact lt_of_not_ge (fun h => hb ⟨j,hj,by omega,h⟩)

theorem jump14Infinite : PrimeRootJump14Infinite := by
  intro N
  obtain ⟨i,hi,_,h⟩ := jump14 (N+2) (by omega)
  exact ⟨i, by omega, h⟩

end QQRHPrimeRootArithmetic.PackedJump

/-! Part B. The derivative is nonnegative all the way to the lower cutoff.
Its integral is a boundary difference. No second Gaussian tail is needed. -/
namespace QQRHPrimeRootArithmetic.PartB.Compact
open MeasureTheory
noncomputable section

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

  have h4 : Real.log 4 ≤ 2 := by
    rw [show (4 : ℝ) = 2 * 2 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
    linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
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
      exact mul_le_mul_of_nonneg_right (mul_le_mul h4 hx.2 hx0.le (by norm_num)) hn
    _ = 2 * (f T * T - f 1 * T) := by
      rw [intervalIntegral.integral_const_mul, hd]
      ring
    _ ≤ _ := by
      have hf : 0 ≤ f 1 * T := by unfold f gaussWeight T; positivity
      exact mul_le_mul_of_nonneg_left ((sub_le_self _ hf).trans he) (by norm_num)


-- Use the width inequalities already at m ≥ 64.
private theorem log_primeCut (m : ℕ) :
    Real.log (primeCut m) = 4 * (m : ℝ) ^ 2 * Real.log 2 := by
  unfold primeCut
  rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
  push_cast
  ring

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
  have h₂ := budget_boundary p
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
