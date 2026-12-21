import QQRH_PartB.Spine.AbelReduction
import QQRH_PartB.Spine.BudgetMain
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
  have hc := offsets ⟨a % 24, Nat.mod_lt _ (by decide)⟩ ⟨k, Nat.lt_succ_of_le hk'⟩ hk
    (good_of_row hrow) hs
  change (a%24 = 1 ∧ k = 3) ∨ (a%24 = 7 ∧ k = 5) ∨
    (a%24 = 17 ∧ k = 3) ∨ (a%24 = 17 ∧ k = 4) ∨
    (a%24 = 23 ∧ k = 1) ∨ (a%24 = 23 ∧ k = 4) at hc
  have hb : blockTest (a / 24) := checked ⟨a / 24, (Nat.div_lt_iff_lt_mul (by decide : 0 < 24)).mpr ha⟩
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

theorem chainLower (n : ℕ) : n ≤ primeChain 5 n := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih => exact Nat.succ_le_of_lt (ih.trans_lt (increasing (Nat.lt_succ_self n)))

private theorem avoid {p d : ℕ} (hp : Nat.Prime p) (h1 : 1 < d) (hd : d < p) :
    p % d ≠ 0 := by
  intro h
  exact ((Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero h)).elim h1.ne' hd.ne

private theorem nodeRow (i : ℕ) (hi : 2 ≤ i) : admissibleRow (node i % 9240) := by
  obtain ⟨j,rfl⟩ : ∃ j, i = j + 1 :=
    ⟨i - 1, (Nat.sub_add_cancel ((by decide : 1 ≤ 2).trans hi)).symm⟩
  have hle : 11 ≤ node 1 := (nodeEdge 0).lower_bound
  have hgt : 11 < node (j+1) := hle.trans_lt (increasing (show 1 < j+1 from hi))
  have hp := (nodePrime (j+1)).1
  have h8 : node (j+1) % 8 = 1 ∨ node (j+1) % 8 = 7 := by
    let : Fact (Nat.Prime (node (j+1))) := ⟨hp⟩
    have hne : node (j+1) ≠ 2 := ((by decide : 2 ≤ 11).trans_lt hgt).ne'
    exact (ZMod.exists_sq_eq_two_iff (p := node (j+1)) hne).mp
      (prime_factor_two_isSquare (nodePrime j).1 (nodePrime j).2 hp (nodeEdge j).divides)
  unfold admissibleRow good coprimeRow
  rw [Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 9240),
      Nat.mod_mod_of_dvd _ (by decide : 3 ∣ 9240),
      Nat.mod_mod_of_dvd _ (by decide : 5 ∣ 9240),
      Nat.mod_mod_of_dvd _ (by decide : 7 ∣ 9240),
      Nat.mod_mod_of_dvd _ (by decide : 11 ∣ 9240)]
  exact ⟨⟨h8, avoid hp (by decide) ((by decide : 3 ≤ 11).trans_lt hgt)⟩,
    avoid hp (by decide) ((by decide : 5 ≤ 11).trans_lt hgt),
    avoid hp (by decide) ((by decide : 7 ≤ 11).trans_lt hgt), avoid hp (by decide) hgt⟩

private def height (i : ℕ) := label (node i % 9240)

private theorem smallEdge {i : ℕ} (hi : 2 ≤ i)
    (hs : node (i+1) < 14 * node i + 1) :
    (height (i+1) < height i ∨ 28 ≤ height i) ∧
    (28 ≤ height i → 12 ≤ height (i+1) →
      node (i+1) = 2 * node i + 1 ∧ 28 ≤ height (i+1)) := by
  obtain ⟨k, hk⟩ := (nodeEdge i).progression
  have hp := (nodePrime (i+1)).1
  have hq : node (i+1) = 2 * k * node i + 1 := by
    rw [Nat.mul_right_comm 2 k (node i), ← hk, Nat.sub_add_cancel hp.one_lt.le]
  have hk1 : 1 ≤ k := by
    apply Nat.pos_of_ne_zero
    intro he
    rw [he, mul_zero, zero_mul, zero_add] at hq
    exact hp.ne_one hq
  have hk6 : k ≤ 6 := by
    by_contra h
    have hm : 14 ≤ 2*k := Nat.mul_le_mul_left 2 (show 7 ≤ k from lt_of_not_ge h)
    rw [hq] at hs
    exact (not_le_of_gt hs) (Nat.succ_le_succ (Nat.mul_le_mul_right (node i) hm))
  have hres : node (i+1) % 9240 = (2*k*(node i % 9240)+1) % 9240 := by
    rw [hq, step_mod (node i) k 9240]
  have hnext := nodeRow (i+1) (hi.trans (Nat.le_succ i))
  have hn := hnext
  rw [hres] at hn
  have hcheck := edgeTest (Nat.mod_lt _ (by decide : 0 < 9240)) (nodeRow i hi) hk1 hk6 hn
  dsimp only [localTest] at hcheck
  rw [← hres] at hcheck
  have ht := hcheck hnext.2
  change (if height i < 28 then decide (height (i+1) < height i)
    else decide (height (i+1) < 12 ∨ (k = 1 ∧ 28 ≤ height (i+1)))) = true at ht
  split at ht <;> simp only [decide_eq_true_eq] at ht
  · rename_i hlt
    exact ⟨Or.inl ht, fun h => False.elim ((not_le_of_gt hlt) h)⟩
  · rename_i hge
    refine ⟨Or.inr (le_of_not_gt hge), fun _ h => ?_⟩
    obtain ⟨he,hb⟩ := ht.resolve_left (not_lt_of_ge h)
    exact ⟨by rw [hq, he, mul_one], hb⟩

private theorem survives (d : ℕ) (hd : d ≤ 28) {i : ℕ} (hi : 2 ≤ i)
    (hs : ∀ j : ℕ, i ≤ j → j < i + d → node (j+1) < 14 * node j + 1) :
    d ≤ height i := by
  induction d generalizing i with
  | zero => simp
  | succ d ih =>
    have hnext := ih (i := i+1) ((Nat.le_succ d).trans hd) (hi.trans (Nat.le_succ i))
      (fun j hj hj' => hs j ((Nat.le_succ i).trans hj)
        (lt_of_lt_of_eq hj' (Nat.succ_add i d)))
    have hr := (smallEdge hi (hs i le_rfl (Nat.lt_succ_of_le (Nat.le_add_right i d)))).1
    exact hr.elim (fun h => hnext.trans_lt h) (fun h => hd.trans h)

-- After 28 small steps the starting residue is in the stable set.
-- An exit leaves at most 11 further small steps.
private theorem forced (i L : ℕ) (hi : 2 ≤ i) (hstart : 28 ≤ height i)
    (hs : ∀ j : ℕ, i ≤ j → j < i + L + 12 → node (j+1) < 14 * node j + 1) :
    node (i + L) + 1 = 2 ^ L * (node i + 1) ∧ 28 ≤ height (i+L) := by
  induction L with
  | zero => simpa using hstart
  | succ L ih =>
    have hL := Nat.le_add_right i L
    have hL' := hL.trans (Nat.le_succ _)
    obtain ⟨hprev,hprevH⟩ := ih (fun j hj hj' =>
      hs j hj (hj'.trans_le (Nat.add_le_add (Nat.le_succ (i+L)) (le_refl 12))))
    have htail := survives 12 (by decide) (i := i+L+1) (hi.trans hL')
      (fun j hj hj' => hs j (hL'.trans hj) hj')
    obtain ⟨hstep,hb⟩ := (smallEdge (i := i+L) (hi.trans hL)
      (hs (i+L) hL ((Nat.lt_succ_self (i+L)).trans_le (Nat.le_add_right _ 12)))).2 hprevH htail
    refine ⟨?_, hb⟩
    rw [show i + L.succ = i + L + 1 from rfl, hstep, pow_succ]
    calc
      _ = 2 * (node (i+L) + 1) := by rw [Nat.mul_add, mul_one]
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
  have hp : 1 ≤ p := (nodePrime (t+2)).1.one_lt.le
  have hb : r < b := increasing ((Nat.lt_succ_self (t+1)).trans_le (Nat.le_add_right _ (a-1)))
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
      _ = 2 ^ (a-1) * (r*x+2) := by
        rw [← hx, show p-1+2 = p+1 from congrArg Nat.succ (Nat.sub_add_cancel hp)]
      _ = 2 ^ (a-1) * (r*x) + (r*y+1) := by rw [Nat.mul_add, h2]
      _ = _ := by
        rw [Nat.mul_add r (2 ^ (a-1) * x) y, Nat.mul_left_comm r (2 ^ (a-1)) x, Nat.add_assoc]
  have hprime : Nat.Prime b := (nodePrime _).1
  exact ((Nat.dvd_prime hprime).mp hbad).elim hr.ne' hb.ne

/-- A small-edge path of length 28 must start in the stable set.
    The preceding prime obstructs a run of p_(n-2) - 1 doubling steps. -/
theorem jump14Window (n : ℕ) (hn : 2 ≤ n) :
    ∃ i : ℕ, n ≤ i ∧ i < n + max 28 (primeChain 5 (n - 2) + 11) ∧
      14 * primeChain 5 i + 1 ≤ primeChain 5 (i + 1) := by
  obtain ⟨t,rfl⟩ : ∃ t, n = t+2 := ⟨n-2, (Nat.sub_add_cancel hn).symm⟩
  change ∃ i : ℕ, t+2 ≤ i ∧ i < t+2 + max 28 (node t + 11) ∧
    14 * node i + 1 ≤ node (i+1)
  by_contra hb
  have hs : ∀ j : ℕ, t+2 ≤ j → j < t+2 + max 28 (node t + 11) →
      node (j+1) < 14 * node j + 1 :=
    fun j hj hj' => lt_of_not_ge (fun h => hb ⟨j,hj,hj',h⟩)
  have hstart := survives 28 le_rfl hn
    (fun j hj hj' => hs j hj (hj'.trans_le (Nat.add_le_add (le_refl _) (le_max_left _ _))))
  have ha : 1 ≤ node t := (nodePrime t).1.one_lt.le
  have hlen : node t - 1 + 12 ≤ max 28 (node t + 11) :=
    (show node t - 1 + 12 = node t + 11 from
      congrArg (fun q : ℕ => q + 11) (Nat.sub_add_cancel ha)).le.trans (le_max_right _ _)
  have hw : t+2 + (node t-1) + 12 ≤ t+2 + max 28 (node t + 11) :=
    (Nat.add_assoc _ _ _).le.trans (Nat.add_le_add (le_refl (t+2)) hlen)
  exact obstruct t (forced (t+2) (node t-1) hn hstart
    (fun j hj hj' => hs j hj (hj'.trans_le hw))).1

theorem jump14Tight (n : ℕ) (hn : 2 ≤ n) :
    ∃ i : ℕ, n ≤ i ∧ i < n + primeChain 5 (n - 2) + 26 ∧
      14 * primeChain 5 i + 1 ≤ primeChain 5 (i + 1) := by
  obtain ⟨i,hi,hu,h⟩ := jump14Window n hn
  have ha : 3 ≤ primeChain 5 (n - 2) := (nodePrime _).2
  have hw : max 28 (primeChain 5 (n - 2) + 11) ≤ primeChain 5 (n - 2) + 26 :=
    max_le ((by decide : 28 ≤ 3+26).trans (Nat.add_le_add ha (le_refl 26)))
      (Nat.add_le_add (le_refl _) (by decide : 11 ≤ 26))
  exact ⟨i,hi,hu.trans_le ((Nat.add_le_add (le_refl n) hw).trans
    (Nat.add_assoc n (primeChain 5 (n - 2)) 26).symm.le),h⟩

theorem jump14 : PrimeRootJump14 := by
  intro n hn
  obtain ⟨i,hi,hu,h⟩ := jump14Tight n hn
  exact ⟨i,hi,Nat.lt_succ_of_lt hu,h⟩

theorem jump14Infinite : PrimeRootJump14Infinite := by
  intro N
  obtain ⟨i,hi,_,h⟩ := jump14Window (max N 2) (le_max_right _ _)
  exact ⟨i, (le_max_left _ _).trans hi, h⟩

end QQRHPrimeRootArithmetic.PackedJump

/- A single unshifted Gaussian controls all three upper-window errors.
   Half the spare quadratic exponent absorbs the derivative factor,
   the other half absorbs the exponential tilt. -/
namespace QQRHPrimeRootArithmetic.PartB.Compact
open MeasureTheory
noncomputable section

private def highIntegrand (m h : ℕ) (b : Bool) (A S a x : ℝ) : ℝ :=
  |deriv (gaussWeight m h b) x| * sourceMajorant A S (Real.exp a) x

private def highLogIntegrand (m h : ℕ) (b : Bool) (A S a v : ℝ) : ℝ :=
  |scoreSlope m h b v| *
    (A * ((v+a)^2 * Real.exp (v/2-a) + (v+S) * Real.exp (-(v/2))) + 2)

private theorem high_change_point (m h : ℕ) (b : Bool) (A S a v : ℝ) :
    (highIntegrand m h b A S a ∘ Real.exp) v * Real.exp v =
      highLogIntegrand m h b A S a v := by
  have hd := congrArg (fun z : ℝ => |z|) (gaussWeight_deriv_exp m h b v)
  simp only [abs_mul, abs_of_pos (Real.exp_pos _)] at hd
  have hx : Real.exp (-(v/2)) * Real.exp v / Real.exp a = Real.exp (v/2-a) := by
    rw [← Real.exp_add, ← Real.exp_sub]
    congr 1
    ring
  have hs : Real.exp (-(v/2)) * Real.sqrt (Real.exp v) = 1 := by
    rw [Real.sqrt_eq_rpow, ← Real.exp_mul, ← Real.exp_add,
      show -(v/2) + v * (1/2) = 0 by ring, Real.exp_zero]
  calc
    _ = |scoreSlope m h b v| *
        (Real.exp (-(v/2)) * sourceMajorant A S (Real.exp a) (Real.exp v)) := by
      simp only [Function.comp_apply, highIntegrand]
      rw [mul_right_comm, mul_comm |deriv (gaussWeight m h b) (Real.exp v)|, hd]
      ring
    _ = _ := by
      unfold highLogIntegrand sourceMajorant
      rw [Real.log_mul (Real.exp_pos _).ne' (Real.exp_pos _).ne',
        Real.log_exp, Real.log_exp, ← hx]
      linear_combination 2 * |scoreSlope m h b v| * hs

private theorem high_change (m h : ℕ) (b : Bool) (A S a c : ℝ) :
    (∫ x in Real.exp a..Real.exp c, highIntegrand m h b A S a x) =
      ∫ v in a..c, highLogIntegrand m h b A S a v := by
  have hc : ContinuousOn (highIntegrand m h b A S a) (Real.exp '' Set.uIcc a c) := by
    have hc' : ContinuousOn (sourceMajorant A S (Real.exp a)) (Set.Ioi 0) := by
      intro x hx
      have hx' : 0 < x := hx
      apply ContinuousAt.continuousWithinAt
      unfold sourceMajorant
      fun_prop (disch := positivity)
    refine ((gaussWeight_deriv_continuous m h b).abs.mul hc').mono ?_
    rintro _ ⟨v, _, rfl⟩
    exact Real.exp_pos v
  have he := intervalIntegral.integral_comp_mul_deriv'
    (fun x _ => Real.hasDerivAt_exp x) Real.continuous_exp.continuousOn hc
  rw [← he]
  simp_rw [high_change_point]

private theorem high_wide_integral {t a c : ℝ} (ht : 0 < t) (hac : a ≤ c) (y : ℝ) :
    (∫ v in a..c, wide t y v) ≤ 3 / 2 := by
  have hn : ∀ v, 0 ≤ wide t y v := by intro v; unfold wide; positivity
  obtain ⟨hw, hw'⟩ := wide_integral ht y
  rw [intervalIntegral.integral_of_le hac]
  calc
    _ ≤ ∫ v, wide t y v := setIntegral_le_integral hw (Filter.Eventually.of_forall hn)
    _ = Real.sqrt 2 := hw'
    _ ≤ _ := by nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]

private theorem slope_pair {m h : ℕ} {b : Bool} {N a c : ℝ}
    (p : BudgetParams m h b N a c) (v : ℝ) :
    |scoreSlope m h b v| ≤ (5 / 8) * wide (heatTime h) (center m h b) v ∧
    |scoreSlope m h b v| * Real.exp (v/2-a) ≤
      5 / 8 * (Real.exp (-(3*N/20)) * wide (heatTime h) (center m h b) v) := by
  let d := scoreDrift m h b v
  let k := heatTime h * d ^ 2 / 4
  have ht := p.tpos
  have hH : 0 ≤ scoreBell m h b v := by unfold scoreBell; positivity
  have hw : Real.exp (k+k) * scoreBell m h b v = wide (heatTime h) (center m h b) v := by
    have hex : k+k + -((v - center m h b) ^ 2) / (4 * heatTime h) =
        -(1 / (8 * heatTime h)) * (v - center m h b) ^ 2 := by
      unfold k d scoreDrift
      field_simp
      ring
    unfold scoreBell wide
    rw [← mul_div_assoc, ← Real.exp_add, hex]
  have hk : 16 * d ^ 2 ≤ k := by
    unfold k
    linarith only [mul_le_mul_of_nonneg_right p.tlo (sq_nonneg d)]
  have hs : |scoreSlope m h b v| ≤ 5 / 8 * (Real.exp k * scoreBell m h b v) := by
    have hcoef : |1 / 2 + d| ≤ 5 / 8 * Real.exp k := by
      apply abs_le.mpr
      constructor
      · linarith only [hk, Real.add_one_le_exp k, sq_nonneg (4*d+1), sq_nonneg d]
      · linarith only [hk, Real.add_one_le_exp k, sq_nonneg (4*d-1), sq_nonneg d]
    unfold scoreSlope
    rw [abs_mul, abs_neg, abs_of_nonneg hH, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hcoef hH
  rw [← hw]
  constructor
  · have hk0 : 0 ≤ k := (by positivity : 0 ≤ 16*d^2).trans hk
    exact hs.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr (le_add_of_nonneg_right hk0)) hH) (by norm_num))
  · have hd : 2 * heatTime h * d = v - center m h b := by
      rw [mul_comm]
      exact div_mul_cancel₀ _ (by positivity : 2 * heatTime h ≠ 0)
    have he : k + (v/2-a) ≤ -(3*N/20) + (k+k) := by
      unfold k
      linarith only [hd, mul_nonneg ht.le (sq_nonneg (d-2)), p.large, p.yhi, p.left, p.thi]
    refine (mul_le_mul_of_nonneg_right hs (Real.exp_pos _).le).trans ?_
    rw [mul_assoc (5/8 : ℝ)]
    apply mul_le_mul_of_nonneg_left _ (by norm_num : (0 : ℝ) ≤ 5/8)
    rw [mul_right_comm, ← Real.exp_add, ← mul_assoc, ← Real.exp_add]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr he) hH

private theorem high_point {m h : ℕ} {b : Bool} {N a c A S v : ℝ}
    (p : BudgetParams m h b N a c) (hA : 0 < A) (hv : v ∈ Set.Icc a c) :
    highLogIntegrand m h b A S a v ≤
      (5/8 * (A * (16 * N^2 + (3*N + |S|)) * Real.exp (-(3*N/20)) + 2)) *
        wide (heatTime h) (center m h b) v := by
  have hN := p.npos
  obtain ⟨hs,he₁⟩ := slope_pair p v
  have he₂ : |scoreSlope m h b v| * Real.exp (-(v/2)) ≤
      5 / 8 * (Real.exp (-(3*N/20)) * wide (heatTime h) (center m h b) v) := by
    have hex : Real.exp (-(v/2)) ≤ Real.exp (-(3*N/20)) :=
      Real.exp_le_exp.mpr (by linarith only [hv.1, p.left, p.large])
    calc
      _ ≤ (5 / 8 * wide (heatTime h) (center m h b) v) * Real.exp (-(3*N/20)) :=
        mul_le_mul hs hex (Real.exp_pos _).le (by unfold wide; positivity)
      _ = _ := by rw [mul_right_comm, mul_assoc]
  have hsq : (v+a)^2 ≤ 16 * N^2 := by
    have hu : v+a ≤ 4*N := by linarith only [p.left, hv.2, p.chi, hN]
    have hl : 0 ≤ v+a := by linarith only [p.apos, hv.1]
    exact (pow_le_pow_left₀ hl hu 2).trans (le_of_eq (by ring))
  have hl : v+S ≤ 3*N + |S| := add_le_add (hv.2.trans p.chi) (le_abs_self S)
  have h₁ := mul_le_mul hsq he₁ (by positivity) (by positivity)
  have h₂ := mul_le_mul hl he₂ (by positivity) (by positivity)
  have htot := mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) hA.le
  unfold highLogIntegrand
  linarith only [htot, hs]

-- The additional N/40 pays for the entire polynomial on the upper interval.
private theorem absorb {N S : ℝ} (hN : 1024 ≤ N) :
    (16 * N^2 + (3*N + |S|)) * Real.exp (-(3*N/20)) ≤
      (1 + |S|) * Real.exp (-(N/8)) := by
  have hn : 0 < N := by linarith
  have hl := Real.log_le_sub_one_of_pos (by positivity : 0 < N / (2:ℝ)^8)
  rw [Real.log_div hn.ne' (by positivity), Real.log_pow] at hl
  have h : (2:ℝ)^5 * N^2 ≤ Real.exp (N/40) := by
    apply (Real.log_le_iff_le_exp (by positivity)).mp
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
    push_cast at hl ⊢
    linarith only [hl, hN, Real.log_two_lt_d9]
  have h1 : 1 ≤ Real.exp (N/40) :=
    (le_add_of_nonneg_left (by positivity : 0 ≤ N/40)).trans (Real.add_one_le_exp _)
  have he : 16 * N^2 + (3*N + |S|) ≤ (1 + |S|) * Real.exp (N/40) := by
    linarith only [h, mul_le_mul_of_nonneg_right hN hn.le, hn,
      mul_le_mul_of_nonneg_left h1 (abs_nonneg S)]
  apply (mul_le_mul_of_nonneg_right he (Real.exp_pos _).le).trans
  rw [mul_assoc, ← Real.exp_add, show N/40 + -(3*N/20) = -(N/8) by ring]

theorem budget_high {m h : ℕ} {b : Bool} {N a c A S : ℝ}
    (p : BudgetParams m h b N a c) (hA : 0 < A) :
    (∫ x in Real.exp a..Real.exp c,
      |deriv (gaussWeight m h b) x| * sourceMajorant A S (Real.exp a) x) ≤
      2 + A * (1 + |S|) * Real.exp (-(N / 8)) := by
  let W := wide (heatTime h) (center m h b)
  let B := 5/8 * (A * (16*N^2 + (3*N + |S|)) * Real.exp (-(3*N/20)) + 2)
  have hN := p.npos
  have hb : 0 ≤ B := by unfold B; positivity
  have hw : Continuous W := by unfold W wide; fun_prop
  have hbw : Continuous (fun v => B * W v) := continuous_const.mul hw
  have hcont : Continuous (highLogIntegrand m h b A S a) := by
    unfold highLogIntegrand scoreSlope scoreDrift scoreBell
    fun_prop
  change (∫ x in Real.exp a..Real.exp c, highIntegrand m h b A S a x) ≤ _
  rw [high_change]
  calc
    _ ≤ ∫ v in a..c, B * W v :=
      intervalIntegral.integral_mono_on p.ac (hcont.intervalIntegrable a c)
        (hbw.intervalIntegrable a c) (fun _ hx => high_point (S := S) p hA hx)
    _ ≤ B * (3/2) := by
      rw [intervalIntegral.integral_const_mul]
      exact mul_le_mul_of_nonneg_left (high_wide_integral p.tpos p.ac (center m h b)) hb
    _ ≤ _ := by
      have hb' : 0 ≤ A * (1 + |S|) * Real.exp (-(N/8)) := by positivity
      unfold B
      linarith only [hb', mul_le_mul_of_nonneg_left (absorb (S := S) p.large) hA.le]

end
end QQRHPrimeRootArithmetic.PartB.Compact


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
  have hm2 : (1024 : ℝ) ≤ (m : ℝ)^2 :=
    (by norm_num : (1024 : ℝ) ≤ 64^2).trans (pow_le_pow_left₀ (by norm_num) hm 2)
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

/-- Every m beyond this explicit threshold works for every allowed width and shift. -/
theorem budgetAt {A S : ℝ} (hA : 0 < A) {m : ℕ}
    (hm : max 64 (Real.sqrt (8 * Real.log (8 + A * (1 + |S|)))) ≤ (m : ℝ))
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
  have he : (8 + A * (1 + |S|)) * Real.exp (-(N / 8)) ≤ 1 := by
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _), one_mul]
    apply (Real.log_le_iff_le_exp (by positivity)).mp
    unfold N
    linarith only [hL]
  have h₁ := budget_main p
  have h₂ := upperBoundary p
  have h₃ := lowTail p
  have h₄ := budget_high (A := A) (S := S) p hA
  rw [hX] at h₁ h₂ h₄
  simp only [gaussianBudget]
  linarith only [he, h₁, h₂, h₃, h₄]

theorem budget : GaussianBudget := by
  intro A S hA
  obtain ⟨k, hk⟩ := exists_nat_ge (max 64 (Real.sqrt (8 * Real.log (8 + A * (1 + |S|)))))
  exact ⟨k, fun m hm _ hh b => budgetAt (S := S) hA (hk.trans (Nat.cast_le.mpr hm)) hh b⟩

/-- Apply the interval certificates at the actual score parameters. -/
theorem rounding : TermRounding := by
  intro m _ h _ b
  have ht : 0 < timeParam h := by unfold timeParam; positivity
  refine ⟨(Enclosure.mainTracks (timeParam h) (centerParam m h b)).accurate (scale_pos m), ?_⟩
  intro p hp
  have hp' : Nat.Prime p := (Finset.mem_filter.mp hp).2
  exact (Enclosure.primeTracks _ (centerParam m h b) ht p hp'.two_le).accurate (scale_pos m)

-- Each summand costs one unit. Reserve the unused index 1 for the main term.
private theorem sampleCount (m : ℕ) :
    1 + (fullPrimes m).card ≤ 2 ^ (4 * m ^ 2) := by
  let X : ℕ := 2 ^ (4 * m ^ 2)
  have sub : fullPrimes m ⊂ Finset.Icc 1 X := by
    refine ⟨?_, ?_⟩
    · intro p hp
      obtain ⟨hr, hprime⟩ := Finset.mem_filter.mp hp
      exact Finset.mem_Icc.mpr ⟨hprime.pos, Nat.le_of_lt_succ (Finset.mem_range.mp hr)⟩
    · intro hs
      have h1 : 1 ∈ Finset.Icc 1 X :=
        Finset.mem_Icc.mpr ⟨le_rfl, (by unfold X; positivity : 0 < X)⟩
      exact Nat.not_prime_one (Finset.mem_filter.mp (hs h1)).2
  have hc := Finset.card_lt_card sub
  rw [Nat.card_Icc, Nat.add_sub_cancel] at hc
  rw [Nat.add_comm]
  exact hc

private theorem scaleHalf (m : ℕ) :
    (((scale m : ℤ) / 2 : ℤ) : ℝ) = (scale m : ℝ) / 2 := by
  have hd : (2 : ℤ) ∣ (scale m : ℤ) := by
    rw [scale, Nat.cast_pow, Nat.cast_ofNat]
    exact dvd_pow_self _ (Nat.succ_ne_zero (4 * m ^ 2 + 5))
  apply (eq_div_iff (by norm_num : (2:ℝ) ≠ 0)).2
  exact_mod_cast Int.ediv_mul_cancel hd

open Enclosure in
theorem roundingError {m h : ℕ} (hm : 1024 ≤ m) (hh : h ∈ widths m) (b : Bool) :
    |(sample m h b : ℝ) - (scale m : ℝ) * raw m h b| ≤ (scale m : ℝ) / 64 := by
  let a := (rounded (scale m) (mainTerm (timeParam h) (centerParam m h b)) : ℝ) -
    (scale m : ℝ) * exactMain m h b
  let f := fun p : ℕ =>
    (rounded (scale m) (primeTerm (timeParam h) (centerParam m h b) p) : ℝ) -
      (scale m : ℝ) * exactPrime m h b p
  obtain ⟨ha,hp⟩ := rounding m hm h hh b
  have hf : |∑ p ∈ fullPrimes m, f p| ≤ ((fullPrimes m).card : ℝ) := calc
    _ ≤ ∑ p ∈ fullPrimes m, |f p| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _p ∈ fullPrimes m, (1 : ℝ) := Finset.sum_le_sum fun p h => (hp p h).2
    _ = _ := by simp
  have eq : (sample m h b : ℝ) - (scale m : ℝ) * raw m h b =
      a - ∑ p ∈ fullPrimes m, f p := by
    simp only [sample, sampleOn, raw, a, f, Int.cast_sub, Int.cast_sum, scaleHalf,
      Finset.sum_sub_distrib, ← Finset.mul_sum]
    ring
  rw [eq]
  calc
    _ ≤ |a| + |∑ p ∈ fullPrimes m, f p| := by
      simpa only [sub_eq_add_neg, abs_neg] using
        abs_add_le a (-(∑ p ∈ fullPrimes m, f p))
    _ ≤ 1 + ((fullPrimes m).card : ℝ) := add_le_add ha.2 hf
    _ ≤ (↑(2 ^ (4 * m ^ 2) : ℕ) : ℝ) := by exact_mod_cast sampleCount m
    _ = _ := by
      rw [show scale m = 2 ^ (4 * m ^ 2) * 64 from pow_add (2:ℕ) (4 * m ^ 2) 6, Nat.cast_mul,
        Nat.cast_ofNat, mul_div_cancel_right₀ _ (by norm_num : (64:ℝ) ≠ 0)]

-- Bernoulli with denominators cleared, using only natural arithmetic.
private theorem bern (k n : ℕ) : (k + n) * k ^ n ≤ k * (k + 1) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h : (k + n + 1) * k ≤ (k + n) * (k + 1) := by
      rw [Nat.add_mul, Nat.mul_add (k + n) k 1, Nat.one_mul, Nat.mul_one]
      exact Nat.add_le_add le_rfl (Nat.le_add_right k n)
    calc
      _ = ((k + n + 1) * k) * k ^ n := by
        rw [pow_succ, ← Nat.mul_assoc, Nat.mul_right_comm (k + n.succ) (k ^ n) k,
          Nat.add_succ k n, Nat.succ_eq_add_one]
      _ ≤ ((k + n) * (k + 1)) * k ^ n := Nat.mul_le_mul_right _ h
      _ = ((k + n) * k ^ n) * (k + 1) := Nat.mul_right_comm _ _ _
      _ ≤ (k * (k + 1) ^ n) * (k + 1) := Nat.mul_le_mul_right _ ih
      _ = _ := by rw [pow_succ, Nat.mul_assoc]

-- At the actual exponent k(k+1), Bernoulli already gives the factor
-- k+2. Only k=1 needs a separate check, where the factor is exactly 4.
private theorem belowThreshold {s u : ℕ} (hu : u < 4 * s) :
    thresholdIndex s u = 0 := by
  apply Nat.eq_zero_of_le_zero
  unfold thresholdIndex
  apply Finset.sup_le
  intro k hk
  obtain ⟨_, hp, hbad⟩ := Finset.mem_filter.mp hk
  have hfour : 4 * k ^ (k * (k + 1)) ≤ (k + 1) ^ (k * (k + 1)) := by
    by_cases h : k = 1
    · subst k
      decide
    have h2 : 2 ≤ k := lt_of_le_of_ne (show 1 ≤ k from hp) (Ne.symm h)
    have h4 : k * 4 ≤ k + k * (k + 1) := calc
      k * 4 = k * 3 + k := Nat.mul_succ k 3
      _ = k + k * 3 := Nat.add_comm _ _
      _ ≤ _ := Nat.add_le_add le_rfl (Nat.mul_le_mul_left k (Nat.succ_le_succ h2))
    apply le_of_mul_le_mul_left _ hp
    rw [← Nat.mul_assoc]
    exact (Nat.mul_le_mul_right _ h4).trans (bern k (k * (k + 1)))
  apply False.elim
  apply not_lt_of_ge hbad
  calc
    _ < (4 * s) * k ^ (k * (k + 1)) := Nat.mul_lt_mul_of_pos_right hu (by positivity)
    _ = s * (4 * k ^ (k * (k + 1))) := by rw [Nat.mul_comm 4 s, Nat.mul_assoc]
    _ ≤ _ := Nat.mul_le_mul_left s hfour

-- Both the slope proof and the box proof start with a zero in the open strip.
theorem stripZero {s : ℂ} (h0 : 0 < s.re) (h1 : s.re < 1)
    (hz : riemannZeta s = 0) : AWPIRH.NontrivialZero s := by
  refine ⟨hz, ?_, ?_⟩
  · rintro ⟨n, hn⟩
    have hre := congrArg Complex.re hn
    simp [Complex.mul_re] at hre
    linarith only [h0, hre, (Nat.cast_nonneg n : (0:ℝ) ≤ n)]
  · intro hs
    rw [hs, Complex.one_re] at h1
    exact (lt_irrefl _ h1)

theorem heightFromStrip : LowHeightExclusion := by
  intro T s hs
  obtain ⟨h0,h1,_,hz⟩ := hs
  have hζ : riemannZeta s = 0 := by
    simpa only [DirichletCharacter.LFunction_modOne_eq] using hz
  exact lt_of_not_ge fun hsmall =>
    AngularMaster.actual_xi_ne_zero_of_low_height h0.le h1.le hsmall
      (AWPIRH.xi_zero_of_nontrivialZero (stripZero h0 h1 hζ))

-- At unit or greater heat time the same Gaussian also bounds the
-- first derivative with coefficient 1. Its integrated mass is ≤ 3/2.
open RHRed.Box

private theorem profile {r d : ℝ} (hr : 1 ≤ r) :
    |1 / 2 + d| ≤ Real.exp ((r*d)^2 / 2) ∧
    r * |d ^ 2 + d / 2 - 1 / (2 * r ^ 2)| ≤ 3 * Real.exp ((r*d)^2 / 2) := by
  have hr0 := zero_lt_one.trans_le hr
  have hsq : r ≤ r^2 := by rw [sq]; exact le_mul_of_one_le_right hr0.le hr
  have hd : r * d^2 ≤ (r*d)^2 := by
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right hsq (sq_nonneg d)
  have he := Real.add_one_le_exp ((r*d)^2 / 2)
  constructor
  · have hd' := (le_mul_of_one_le_left (sq_nonneg d) hr).trans hd
    exact abs_le.mpr ⟨by linarith only [he, hd', sq_nonneg (d+1)],
      by linarith only [he, hd', sq_nonneg (d-1)]⟩
  · have hm : r * (1 / (2 * r^2)) ≤ 1 / 2 := by
      rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
      linarith only [hsq]
    have pull (x : ℝ) : r * |x| = |r * x| := by rw [abs_mul, abs_of_pos hr0]
    rw [pull]
    exact abs_le.mpr ⟨by linarith only [he, hm, mul_nonneg hr0.le (sq_nonneg d),
        sq_nonneg (r*d+1), sq_nonneg (r*d)],
      by linarith only [he, hd, sq_nonneg (r*d-1),
        (by positivity : 0 ≤ r * (1 / (2*r^2)))]⟩

private theorem waveControl {m h : ℕ} (ht : 1 ≤ heatTime h) (b : Bool) (x : ℝ) :
    Real.sqrt (heatTime h) * |scoreSlope m h b x| ≤ 1 ∧
    Real.sqrt (heatTime h) * |scoreBend m h b x| ≤
      3 * wide (heatTime h) (center m h b) x := by
  let r := Real.sqrt (heatTime h)
  let d := scoreDrift m h b x
  let H := scoreBell m h b x
  let W := wide (heatTime h) (center m h b) x
  have ht0 : 0 < heatTime h := by linarith
  have hr : 1 ≤ r := by simpa [r] using Real.sqrt_le_sqrt ht
  have hr2 : r ^ 2 = heatTime h := Real.sq_sqrt ht0.le
  have hH : 0 ≤ H := by unfold H scoreBell; positivity
  have hW : Real.exp ((r*d)^2 / 2) * H = W := by
    have hex : (r*d)^2 / 2 + -((x - center m h b)^2) / (4 * heatTime h) =
        -(1 / (8 * heatTime h)) * (x - center m h b)^2 := by
      rw [mul_pow, hr2]
      unfold d scoreDrift
      field_simp
      ring
    unfold H W scoreBell wide
    rw [← mul_div_assoc, ← Real.exp_add, hex]
  have hn : r * W ≤ 1 := by
    unfold W wide
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    have he : Real.exp (-(1 / (8 * heatTime h)) * (x - center m h b) ^ 2) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
        (neg_nonpos.mpr (by positivity)) (sq_nonneg _))
    have hrle : r ≤ Real.sqrt (4 * Real.pi * heatTime h) :=
      Real.sqrt_le_sqrt (le_mul_of_one_le_left ht0.le (by linarith [Real.pi_gt_three]))
    exact (mul_le_of_le_one_right (zero_le_one.trans hr) he).trans (by simpa using hrle)
  obtain ⟨h₁,h₂⟩ := profile (d := d) hr
  rw [hr2] at h₂
  constructor
  · unfold scoreSlope
    rw [abs_mul, abs_neg, abs_of_nonneg hH]
    have h := mul_le_mul_of_nonneg_right h₁ hH
    rw [hW] at h
    exact (mul_le_mul_of_nonneg_left h (zero_le_one.trans hr)).trans hn
  · unfold scoreBend
    rw [abs_mul, abs_of_nonneg hH, ← mul_assoc]
    have h := mul_le_mul_of_nonneg_right h₂ hH
    rw [mul_assoc (3 : ℝ), hW] at h
    exact h

theorem variation {m h : ℕ} (ht : 1 ≤ heatTime h) (b : Bool)
    {a c : ℝ} (hac : a ≤ c) :
    Real.sqrt (heatTime h) * (|scoreSlope m h b a| + |scoreSlope m h b c| +
      ∫ x in a..c, |scoreBend m h b x|) ≤ 13 / 2 := by
  let W := wide (heatTime h) (center m h b)
  have ht0 : 0 < heatTime h := by linarith
  have hwc : Continuous W := by unfold W wide; fun_prop
  have hbc : Continuous (scoreBend m h b) := by
    unfold scoreBend scoreDrift scoreBell
    fun_prop
  have hi : Real.sqrt (heatTime h) * (∫ x in a..c, |scoreBend m h b x|) ≤ 3 * (3 / 2) := by
    rw [← intervalIntegral.integral_const_mul]
    calc
      _ ≤ ∫ x in a..c, 3 * W x :=
        intervalIntegral.integral_mono_on hac
          ((continuous_const.mul hbc.abs).intervalIntegrable a c)
          ((continuous_const.mul hwc).intervalIntegrable a c)
          (fun x _ => (waveControl (m := m) ht b x).2)
      _ ≤ _ := by
        rw [intervalIntegral.integral_const_mul]
        exact mul_le_mul_of_nonneg_left (high_wide_integral ht0 hac (center m h b)) (by norm_num)
  linarith only [hi, (waveControl (m := m) ht b a).1, (waveControl (m := m) ht b c).1]

/-- One rate constant works for every box, shift and admissible width. -/
theorem waveUniform :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (T : ℝ) (hT : 2 ≤ T) (a c : ℝ),
      4 ≤ Real.exp a → a ≤ c → ∀ (m h : ℕ) (b : Bool), 1 ≤ heatTime h →
        Real.sqrt (heatTime h) * |∫ v in a..c, Real.exp v *
          deriv (gaussWeight m h b) (Real.exp v) * boxSum hT (Real.exp v)| ≤ C := by
  obtain ⟨M, hM, h⟩ := gaussWave_ibp heightFromStrip
  refine ⟨5 * M * (13 / 2), by positivity, ?_⟩
  intro T hT a c ha hac m k b ht
  have hw := mul_le_mul_of_nonneg_left (h T hT a c ha hac m k b)
    (Real.sqrt_nonneg (heatTime k))
  rw [mul_left_comm (Real.sqrt (heatTime k)) (5 * M)] at hw
  exact hw.trans (mul_le_mul_of_nonneg_left
    (variation (m := m) ht b hac) (by positivity))

-- Specialize just the two cached proof terms between the wave
-- estimate and EventualRaw. Every new declaration keeps its original
-- type and is submitted to the kernel with the replacement proof.
open Lean in
set_option Elab.async false in
run_cmd Lean.Elab.Command.liftCoreM do
  let mut old := ``QQRHPrimeRootArithmetic.PartB.wave_uniform
  let mut fresh := ``QQRHPrimeRootArithmetic.PartB.Compact.waveUniform
  for (src, dst) in #[
      (``QQRHPrimeRootArithmetic.PartB.wave_x_bound,
        `QQRHPrimeRootArithmetic.PartB.Compact.waveBound),
      (``QQRHPrimeRootArithmetic.PartB.eventualRaw_of_budget,
        `QQRHPrimeRootArithmetic.PartB.Compact.rawFromBudget)] do
    let some (.thmInfo th) := (← getEnv).find? src | throwError "Expected theorem {src}"
    let body := th.value.replace fun e => match e with
      | .const n us => if n == old then some (.const fresh us) else none
      | _ => none
    unless body.getUsedConstants.contains fresh && !body.getUsedConstants.contains old do
      throwError "Could not specialize {src} at {old}"
    addDecl (.thmDecl { th with name := dst, value := body, all := [dst] })
    old := src
    fresh := dst

/-- The score on just the successor suffices for the cofinal comparison. -/
theorem factor16 : PrimeRootFactor16 score := by
  obtain ⟨N, hN⟩ := rawFromBudget budget
  intro L
  let n := max L (max N 1024)
  let m := PrimeSeedAdmissibility.primeChain 5 (n + 1)
  have hn : max N 1024 ≤ n := le_max_right _ _
  have hp := hn.trans (PackedJump.chainLower n)
  have hq : max N 1024 ≤ m := (hn.trans (Nat.le_succ n)).trans (PackedJump.chainLower (n + 1))
  have hm : 1024 ≤ m := (le_max_right _ _).trans hq
  refine ⟨n, le_max_left _ _, (le_max_right _ _).trans hp, ?_⟩
  change score m ≤ _
  conv_lhs => unfold score
  rw [if_neg (not_lt_of_ge hm)]
  apply Finset.sup_le
  intro h hh
  have hs : (0 : ℝ) < scale m := by exact_mod_cast scale_pos m
  have sample_lt (b : Bool) : (sample m h b).natAbs < 4 * scale m := by
    have hd := roundingError hm hh b
    have he := mul_le_mul_of_nonneg_left (hN m ((le_max_left _ _).trans hq) h hh b) hs.le
    have ha := abs_add_le ((sample m h b : ℝ) - (scale m : ℝ) * raw m h b)
      ((scale m : ℝ) * raw m h b)
    rw [sub_add_cancel, abs_mul (scale m : ℝ), abs_of_nonneg hs.le] at ha
    have hf : |(sample m h b : ℝ)| < 4 * (scale m : ℝ) := by linarith only [hs, ha, hd, he]
    have hi : |sample m h b| < 4 * (scale m : ℤ) := by exact_mod_cast hf
    rw [← Int.natCast_natAbs] at hi
    exact_mod_cast hi
  have hs4 : scale m < 4 * scale m := by
    simpa only [Nat.one_mul] using Nat.mul_lt_mul_of_pos_right (by decide : 1 < 4) (scale_pos m)
  have hu : amplitude m h < 4 * scale m :=
    max_lt hs4 (max_lt (sample_lt false) (sample_lt true))
  rw [belowThreshold hu, Nat.mul_zero]
  exact Nat.zero_le _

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

theorem cofinal : RHMaster.CofinalSlopeQQRH := by
  intro M _
  refine ⟨M, le_rfl, ?_⟩
  intro s h0 h1 hw hz
  have h := PartB.Compact.stripZero h0 h1 hz
  rw [reflectCap s hz h.2.1 h.2.2, sub_self, abs_zero, mul_zero] at hw
  exact (not_lt_of_ge (abs_nonneg s.im)) hw

/-- Reassemble the same score, jumps, equivalence and arithmetic witness. -/
theorem partB : CX_this PartB.score :=
  let hf := PartB.Compact.factor16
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
#check QQRHPrimeRootArithmetic.PartB.Compact.budget_high
#check QQRHPrimeRootArithmetic.PartB.Compact.budgetAt
#check QQRHPrimeRootArithmetic.PartB.Compact.variation
#check QQRHPrimeRootArithmetic.PartB.Compact.roundingError
#check QQRHPrimeRootArithmetic.PartB.Compact.factor16
#check QQRHPrimeRootArithmetic.Compact.reflectCap
#check QQRHPrimeRootArithmetic.Compact.partA
#check QQRHPrimeRootArithmetic.Compact.partB
#check QQRHPrimeRootArithmetic.Compact.partAB
#print axioms QQRHPrimeRootArithmetic.Compact.partAB
