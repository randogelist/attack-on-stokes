import Zeta7Spine.L1RNG.ConcreteRegistry_uncompiled

/-!
E07. Exact rational upper envelopes for the finite rank-rule grammar.
For positive-left windows use K <= q*p. A rule with positive prime
exponent is then bounded independently of K. Else use a linear
majorant. Multiply and sum to obtain a quadratic upper polynomial.
Finite tests reject nonzero quadratic coefficients and certify the
remaining affine envelope on the whole tail, not merely one scale.
Prepared source only; no accepted seed or numerical search.
-/

set_option autoImplicit false
noncomputable section
open scoped BigOperators

namespace Zeta7Spine.L1RNG.ConcreteRegistry.HeightTemplate

structure AffineCap where
  constant : ℚ
  slope : ℚ

def AffineCap.eval (c : AffineCap) (x : ℚ) : ℚ :=
  c.constant + c.slope * x

private theorem ceil_div_le (n d : ℕ) (hd : 0 < d) :
    (((n + d - 1) / d : ℕ) : ℚ) ≤ (n : ℚ) / (d : ℚ) + 1 := by
  have hN : ((n + d - 1) / d) * d ≤ n + d :=
    (Nat.div_mul_le_self (n + d - 1) d).trans (Nat.sub_le _ _)
  have hdQ : (0 : ℚ) < (d : ℚ) := by exact_mod_cast hd
  calc
    _ ≤ ((n + d : ℕ) : ℚ) / (d : ℚ) :=
      (le_div_iff₀ hdQ).mpr (by exact_mod_cast hN)
    _ = _ := by
      push_cast
      field_simp

def baseDivisor (r : GrowthRule) : ℕ := r.divisorMinusOne + 1

def fullDivisor (r : GrowthRule) (p : ℕ) : ℕ :=
  baseDivisor r * (max p 1) ^ r.primeExponent

private theorem baseDivisor_pos (r : GrowthRule) : 0 < baseDivisor r := by
  simp [baseDivisor]

private theorem fullDivisor_pos (r : GrowthRule) (p : ℕ) :
    0 < fullDivisor r p := by
  exact Nat.mul_pos (baseDivisor_pos r) (pow_pos (by omega : 0 < max p 1) _)

private theorem base_le_full (r : GrowthRule) (p : ℕ) :
    baseDivisor r ≤ fullDivisor r p := by
  have h : 1 ≤ (max p 1) ^ r.primeExponent :=
    Nat.succ_le_iff.mpr (pow_pos (by omega : 0 < max p 1) _)
  simpa [fullDivisor] using Nat.mul_le_mul_left (baseDivisor r) h

private theorem p_le_power (p e : ℕ) (he : 0 < e) :
    p ≤ (max p 1)^e := by
  cases e with
  | zero => omega
  | succ e =>
    rw [pow_succ]
    have h : 1 ≤ (max p 1)^e :=
      Nat.succ_le_iff.mpr (pow_pos (by omega : 0 < max p 1) _)
    exact (le_max_left p 1).trans
      (by simpa using Nat.mul_le_mul_right (max p 1) h)

private theorem value_le_quotient (r : GrowthRule) (k p : ℕ) :
    (r.value k p : ℚ) ≤
      (r.constant : ℚ) + (r.linear : ℚ) * (k : ℚ) /
        (fullDivisor r p : ℚ) + 1 := by
  have h := ceil_div_le (r.linear * k) (fullDivisor r p) (fullDivisor_pos r p)
  change ((r.constant +
    (r.linear * k + fullDivisor r p - 1) / fullDivisor r p : ℕ) : ℚ) ≤ _
  push_cast at h ⊢
  linarith

private theorem value_zero_linear (r : GrowthRule) (k p : ℕ)
    (h : r.linear = 0) : r.value k p = r.constant := by
  change r.constant + (r.linear * k + fullDivisor r p - 1) /
    fullDivisor r p = r.constant
  rw [h, zero_mul, zero_add]
  have hd := fullDivisor_pos r p
  have ht : fullDivisor r p - 1 < fullDivisor r p := by omega
  rw [Nat.div_eq_of_lt ht, add_zero]

/-- q=0 is the unrestricted-window sentinel. Positive q permits the
constant cap for a rule with nonzero prime exponent. -/
def growthCap (r : GrowthRule) (q : ℕ) : AffineCap :=
  if r.linear = 0 then ⟨r.constant, 0⟩
  else if 0 < q ∧ 0 < r.primeExponent then
    ⟨(r.constant : ℚ) + 1 + (r.linear : ℚ) * (q : ℚ) /
      (baseDivisor r : ℚ), 0⟩
  else
    ⟨(r.constant : ℚ) + 1, (r.linear : ℚ) / (baseDivisor r : ℚ)⟩

theorem growthCap_nonneg (r : GrowthRule) (q : ℕ) :
    0 ≤ (growthCap r q).constant ∧ 0 ≤ (growthCap r q).slope := by
  have hb : (0 : ℚ) < (baseDivisor r : ℚ) := by
    exact_mod_cast baseDivisor_pos r
  unfold growthCap
  split
  · constructor <;> positivity
  · split <;> constructor <;> positivity

theorem growthCap_sound (r : GrowthRule) (q k p : ℕ)
    (hq : q = 0 ∨ k ≤ q * p) :
    (r.value k p : ℚ) ≤ (growthCap r q).eval (k : ℚ) := by
  by_cases hz : r.linear = 0
  · simp [growthCap, hz, AffineCap.eval, value_zero_linear r k p hz]
  · have hb : (0 : ℚ) < (baseDivisor r : ℚ) := by
      exact_mod_cast baseDivisor_pos r
    have hd : (0 : ℚ) < (fullDivisor r p : ℚ) := by
      exact_mod_cast fullDivisor_pos r p
    have hbase : (baseDivisor r : ℚ) ≤ (fullDivisor r p : ℚ) := by
      exact_mod_cast base_le_full r p
    by_cases hm : 0 < q ∧ 0 < r.primeExponent
    · have hk : k ≤ q * p := hq.resolve_left hm.1.ne'
      have hkd : k * baseDivisor r ≤ q * fullDivisor r p := by
        calc
          _ ≤ (q * p) * baseDivisor r := Nat.mul_le_mul_right _ hk
          _ = q * (baseDivisor r * p) := by ring
          _ ≤ _ := Nat.mul_le_mul_left q
            (Nat.mul_le_mul_left (baseDivisor r) (p_le_power p _ hm.2))
      have hc : (k : ℚ) * (baseDivisor r : ℚ) ≤
          (q : ℚ) * (fullDivisor r p : ℚ) := by exact_mod_cast hkd
      have hdiv : (r.linear : ℚ) * (k : ℚ) / (fullDivisor r p : ℚ) ≤
          (r.linear : ℚ) * (q : ℚ) / (baseDivisor r : ℚ) := by
        apply (div_le_div_iff₀ hd hb).2
        nlinarith only [mul_le_mul_of_nonneg_left hc
          (show (0 : ℚ) ≤ (r.linear : ℚ) by positivity)]
      simp only [growthCap, if_neg hz, if_pos hm, AffineCap.eval, zero_mul, add_zero]
      linarith only [value_le_quotient r k p, hdiv]
    · have hdiv : (r.linear : ℚ) * (k : ℚ) / (fullDivisor r p : ℚ) ≤
          (r.linear : ℚ) * (k : ℚ) / (baseDivisor r : ℚ) :=
        div_le_div_of_nonneg_left (by positivity) hb hbase
      simp only [growthCap, if_neg hz, if_neg hm, AffineCap.eval]
      have heq : (r.linear : ℚ) * (k : ℚ) / (baseDivisor r : ℚ) =
          ((r.linear : ℚ) / (baseDivisor r : ℚ)) * (k : ℚ) := by ring
      linarith only [value_le_quotient r k p, hdiv, heq]

structure QuadraticCap where
  constant : ℚ
  linear : ℚ
  quadratic : ℚ

def QuadraticCap.eval (c : QuadraticCap) (x : ℚ) : ℚ :=
  c.constant + c.linear * x + c.quadratic * x^2

def QuadraticCap.add (a b : QuadraticCap) : QuadraticCap :=
  ⟨a.constant + b.constant, a.linear + b.linear, a.quadratic + b.quadratic⟩

def ruleCap (r : RankRule) (q : ℕ) : QuadraticCap :=
  let a := growthCap r.depth q
  let b := growthCap r.rank q
  ⟨a.constant * b.constant,
    a.constant * b.slope + a.slope * b.constant,
    a.slope * b.slope⟩

theorem ruleCap_nonneg (r : RankRule) (q : ℕ) :
    0 ≤ (ruleCap r q).constant ∧
    0 ≤ (ruleCap r q).linear ∧
    0 ≤ (ruleCap r q).quadratic := by
  obtain ⟨ha, ha'⟩ := growthCap_nonneg r.depth q
  obtain ⟨hb, hb'⟩ := growthCap_nonneg r.rank q
  exact ⟨mul_nonneg ha hb,
    add_nonneg (mul_nonneg ha hb') (mul_nonneg ha' hb),
    mul_nonneg ha' hb'⟩

theorem ruleCap_sound (r : RankRule) (q k p : ℕ)
    (hq : q = 0 ∨ k ≤ q * p) :
    ((r.depth.value k p * r.rank.value k p : ℕ) : ℚ) ≤
      (ruleCap r q).eval (k : ℚ) := by
  have h1 := growthCap_sound r.depth q k p hq
  have h2 := growthCap_sound r.rank q k p hq
  have hn : (0 : ℚ) ≤ (growthCap r.depth q).eval (k : ℚ) :=
    (Nat.cast_nonneg _).trans h1
  rw [Nat.cast_mul]
  calc
    _ ≤ (growthCap r.depth q).eval (k : ℚ) *
        (growthCap r.rank q).eval (k : ℚ) :=
      mul_le_mul h1 h2 (Nat.cast_nonneg _) hn
    _ = _ := by unfold ruleCap QuadraticCap.eval AffineCap.eval; ring

def sumCap (q : ℕ) : List RankRule → QuadraticCap
  | [] => ⟨0, 0, 0⟩
  | r :: rs => (ruleCap r q).add (sumCap q rs)

theorem sumCap_nonneg (q : ℕ) (rs : List RankRule) :
    0 ≤ (sumCap q rs).constant ∧ 0 ≤ (sumCap q rs).linear ∧
      0 ≤ (sumCap q rs).quadratic := by
  induction rs with
  | nil => simp [sumCap]
  | cons r rs ih =>
    obtain ⟨ha, hb, hc⟩ := ruleCap_nonneg r q
    exact ⟨add_nonneg ha ih.1, add_nonneg hb ih.2.1, add_nonneg hc ih.2.2⟩

theorem sumCap_sound (q k p : ℕ) (rs : List RankRule)
    (hq : q = 0 ∨ k ≤ q * p) :
    (((rs.map (fun r => r.depth.value k p * r.rank.value k p)).sum : ℕ) : ℚ)
      ≤ (sumCap q rs).eval (k : ℚ) := by
  induction rs with
  | nil => simp [sumCap, QuadraticCap.eval]
  | cons r rs ih =>
    simp only [List.map_cons, List.sum_cons, Nat.cast_add]
    calc
      _ ≤ (ruleCap r q).eval (k : ℚ) + (sumCap q rs).eval (k : ℚ) :=
        add_le_add (ruleCap_sound r q k p hq) ih
      _ = _ := by simp only [sumCap, QuadraticCap.add, QuadraticCap.eval]; ring

/-- All rank rules for one regular bucket. -/
def cellRules (P : Program) (s : Seed) (i : s.profile.Index) : List RankRule :=
  P.rules.filter (fun r => r.tag == i.val + 1)

def cellCap (P : Program) (s : Seed) (i : s.profile.Index) (q : ℕ) : QuadraticCap :=
  sumCap q (cellRules P s i)

/-- A finite, sufficient exact test for an entire positive-scale tail.
Quadratic=0 rejects rules whose chosen majorants retain quadratic growth.
The remaining intercept is amortized at cutoff N. -/
def HeightChecks (s : Seed) (P : Program) (N : ℕ)
    (q : s.profile.Index → ℕ) : Prop :=
  0 < N ∧ ∀ i : s.profile.Index,
    (q i = 0 ∨ 1 ≤ (q i : ℚ) * (s.profile.cell i).left) ∧
    (cellCap P s i (q i)).quadratic = 0 ∧
    (cellCap P s i (q i)).constant +
      (cellCap P s i (q i)).linear * (N : ℚ) ≤ s.profile.height i * (N : ℚ)

instance (s : Seed) (P : Program) (N : ℕ) (q : s.profile.Index → ℕ) :
    Decidable (HeightChecks s P N q) := by
  unfold HeightChecks
  infer_instance

def heightGate (s : Seed) (P : Program) (N : ℕ)
    (q : s.profile.Index → ℕ) : Bool :=
  decide (HeightChecks s P N q)

private theorem affine_tail (c H N k : ℚ)
    (hc : 0 ≤ c) (hN : 0 < N) (hk : N ≤ k)
    (a : ℚ) (h : c + a * N ≤ H * N) :
    c + a * k ≤ H * k := by
  have hdiff : 0 ≤ H - a := by
    by_contra! hneg
    have hh := mul_neg_of_neg_of_pos hneg hN
    nlinarith only [hh, h, hc]
  have hh := mul_le_mul_of_nonneg_left hk hdiff
  nlinarith only [hh, h]

theorem heightGate_sound (s : Seed) (P : Program) (N : ℕ)
    (q : s.profile.Index → ℕ) (h : heightGate s P N q = true) :
    ∀ k : ℕ, N ≤ k → ∀ i : s.profile.Index,
      ∀ p ∈ (P.interpret s).bucketPrimes k (some i),
        ((P.interpret s).bound k p : ℝ) ≤
          (k : ℝ) * (s.profile.height i : ℝ) := by
  have hh : HeightChecks s P N q := of_decide_eq_true h
  intro k hk i p hp
  have hkpos : 0 < k := hh.1.trans_le hk
  have hkQ : (0 : ℚ) < (k : ℚ) := by exact_mod_cast hkpos
  have hq : q i = 0 ∨ k ≤ q i * p := by
    rcases (hh.2 i).1 with hzero | hleft
    · exact Or.inl hzero
    · right
      have hinside := routed_inside P s k i p hp
      have hpQ : (s.profile.cell i).left * (k : ℚ) < (p : ℚ) :=
        (lt_div_iff₀ hkQ).mp hinside.1
      by_cases hzero : q i = 0
      · norm_num [hzero] at hleft
      have hqQ : (0 : ℚ) < (q i : ℚ) := by
        exact_mod_cast Nat.pos_of_ne_zero hzero
      have h1 := mul_le_mul_of_nonneg_right hleft hkQ.le
      have h2 := mul_lt_mul_of_pos_left hpQ hqQ
      have hlt : (k : ℚ) < (q i : ℚ) * (p : ℚ) := by
        nlinarith only [h1, h2]
      exact_mod_cast hlt.le
  let c := cellCap P s i (q i)
  have hb : bucket s k p = some i := (Finset.mem_filter.mp hp).2
  have hval : ((P.interpret s).bound k p : ℚ) ≤ c.eval (k : ℚ) := by
    have ht := sumCap_sound (q i) k p (cellRules P s i) hq
    simpa [c, cellCap, cellRules, DecodedSeed.bound, Program.interpret,
      rankBudget, hb, tagNumber, List.map_map, Function.comp_def] using ht
  have hzero : c.quadratic = 0 := (hh.2 i).2.1
  have hbudget : c.constant + c.linear * (N : ℚ) ≤
      s.profile.height i * (N : ℚ) := (hh.2 i).2.2
  have hconst : 0 ≤ c.constant :=
    (sumCap_nonneg (q i) (cellRules P s i)).1
  have htail := affine_tail c.constant (s.profile.height i) (N : ℚ) (k : ℚ)
    hconst (by exact_mod_cast hh.1) (by exact_mod_cast hk) c.linear hbudget
  have hfinal : ((P.interpret s).bound k p : ℚ) ≤
      (k : ℚ) * s.profile.height i := by
    have hv : c.eval (k : ℚ) = c.constant + c.linear * (k : ℚ) := by
      simp [QuadraticCap.eval, hzero]
    rw [hv] at hval
    exact hval.trans (by simpa only [mul_comm (s.profile.height i) (k : ℚ)] using htail)
  exact_mod_cast hfinal

end Zeta7Spine.L1RNG.ConcreteRegistry.HeightTemplate
