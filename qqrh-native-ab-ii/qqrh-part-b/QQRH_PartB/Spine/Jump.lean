import CX_this
import PrimeRootInfinitude

/-!
Quantitative prime-root jumps. The finite certificate stores the number
of rounds (capped at 28) for which each residue survives. Only the local
inequalities proved by the checker are used. No assumption on primality
of any fixed record seed is needed.
-/

open PrimeSeedAdmissibility

namespace QQRHPrimeRootArithmetic.PartB

set_option autoImplicit false

private def admissibleRow (a : ℕ) : Prop :=
  (a % 8 = 1 ∨ a % 8 = 7) ∧
  a % 3 ≠ 0 ∧ a % 5 ≠ 0 ∧ a % 7 ≠ 0 ∧ a % 11 ≠ 0

private instance decAdm (a : ℕ) : Decidable (admissibleRow a) := by
  unfold admissibleRow
  infer_instance

-- The admissible residues have 2, 2, 4, 6, 10 choices modulo 8, 3, 5, 7, 11.
-- CRT gives 960 distinct slots. The checker below still tests the original rows.
private def slot (a : ℕ) : ℕ :=
  let j := (a % 8 / 4) * 2 + (a % 3 - 1)
  let k := j * 4 + (a % 5 - 1)
  (k * 6 + (a % 7 - 1)) * 10 + (a % 11 - 1)

-- Each five-bit label counts survival over the original 28 rounds.
private def table : ℕ :=
  0xe1066100a70a3959da42be23ae5a97942b98e8a4294a5014a1e52b8942d98e766ac4d32eae6084210802108535405a0616246dae1981ee8e800000000000018c611806318cca9052033ac6000000000000042108420084142e843c00360ca54b6350150c63aadb401991b6eace3606aef1084210042089d8a4241b882f2108420c83190254b6350110c525cd91ac63182e6ca360e94a10f029c6b9780e7b9e6e7a96010c6118c63181250da4e51840000000000000084290a5294a010f029c6b9780e7b9e6e7a96010c6118c63181250da4e51840000000000000084290a5294a010f029c6b9780e7b9e6e7a96010c6118c63181250da4e51840000000000000084290a5294a010f029c6b9780e7b9e6e7a96010c6118c63181250da4e51840000000000000084290a5294a0000000000000042108420084142e843c003604a4294a5014a1626ad4c01988764ac4b306ae10802108421086607a96638877200832108420a807a2085e188a0243b135980c0000000000000802108421086627a9663887742e843c08460e857b6355e18ca3aadb435991b6eace3606aef0802108421086617a9663887720c832108420e857b6355e18ca1a46b1b598142e6ca360694a0000000000000000000000000000000000000000000000000000000000000000000000000000802108421086607a96638877200832108420a807a2085e188a0243b135980c0000000000000802108421086607a96638877200832108420a807a2085e188a0243b135980c0000000000000802108421086607a96638877200832108420a807a2085e188a0243b135980c000000000000

private def label (a : ℕ) : ℕ :=
  if a < 9240 ∧ admissibleRow a then Nat.shiftRight table (5 * slot a) % 32 else 0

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

private def inspect : ℕ → ℕ → Bool
  | 0, a => decide (rowTest a)
  | d + 1, a => inspect d a && inspect d (a + 2 ^ d)

private theorem sound (d a : ℕ) (h : inspect d a = true) :
    ∀ x : ℕ, a ≤ x → x < a + 2 ^ d → rowTest x := by
  induction d generalizing a with
  | zero =>
    intro x hx hxa
    have he : x = a := by rw [pow_zero] at hxa; omega
    subst x
    exact of_decide_eq_true (show decide (rowTest a) = true from h)
  | succ d ih =>
    intro x hx hxa
    rw [inspect, Bool.and_eq_true] at h
    rw [pow_succ] at hxa
    by_cases hlt : x < a + 2 ^ d
    · exact ih a h.1 x hx hlt
    · exact ih (a + 2 ^ d) h.2 x (by omega) (by omega)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem checked : inspect 14 0 = true := by
  decide +kernel

private theorem edgeTest {a k : ℕ} (ha : a < 9240) (hrow : admissibleRow a)
    (hk : 1 ≤ k) (hk' : k ≤ 6) : localTest a k := by
  have ht := sound 14 0 checked a (Nat.zero_le _) (by norm_num <;> omega)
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

end QQRHPrimeRootArithmetic.PartB
