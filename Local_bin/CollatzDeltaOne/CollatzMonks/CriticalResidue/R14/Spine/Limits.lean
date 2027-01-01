import CollatzMonks.CriticalResidue.Spine.Native

namespace CollatzMonks.CriticalResidue.R14
noncomputable section
open Finset Filter Topology
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 100000

/-- At precision 1/m find one prefix of the 3i+2 progression, with
length at least m, and a finite time witnessing enough successes. -/
def LaneTest (p q : ℕ) : Prop :=
  ∀ m : ℕ, 1 ≤ m → ∃ n T : ℕ, m ≤ n ∧ p*m*n ≤ q*(m*apHits T n + n)

theorem ap_attained (n : ℕ) : ∃ T : ℕ, apHits T n = apCount 3 2 n := by
  obtain ⟨T, he⟩ := (minimum_attained n).1
  unfold J leastMiss at he
  have ha := ap_le n
  have hb := hits_le n T
  exact ⟨T, by omega⟩

private theorem scaled_iff {p q m n a : ℕ} (hq : 0 < q) (hm : 0 < m) (hn : 0 < n) :
    p*m*n ≤ q*(m*a+n) ↔ (p:ℝ)/q ≤ (a:ℝ)/n + 1/(m:ℝ) := by
  have hq' : 0 < (q:ℝ) := Nat.cast_pos.mpr hq
  have hm' : 0 < (m:ℝ) := Nat.cast_pos.mpr hm
  have hn' : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  have he : (a:ℝ)/n + 1/(m:ℝ) = ((m:ℝ)*a+n)/((m:ℝ)*(n:ℝ)) := by
    field_simp [hn'.ne', hm'.ne'] <;> ring
  rw [he, div_le_div_iff₀ hq' (mul_pos hm' hn'), ← mul_assoc (p:ℝ) (m:ℝ) (n:ℝ),
    mul_comm _ (q:ℝ)]
  constructor <;> intro hx <;> exact_mod_cast hx

/-- This asks for a lower bound on the limit, without any uniform
finite cutoff statement. Equality with the limit is allowed. -/
theorem lane_iff {p q : ℕ} (hq : 0 < q) {δ : ℝ} (hd : HasDensity δ) :
    LaneTest p q ↔ (p:ℝ)/q ≤ δ := by
  have hl := lane32 hd
  constructor
  · intro h
    by_contra hf
    obtain ⟨b, hb, hb'⟩ := exists_between (lt_of_not_ge hf)
    obtain ⟨M, hM⟩ := eventually_atTop.1 ((tendsto_order.mp hl).2 b hb)
    have he : Tendsto (fun m : ℕ => (1:ℝ)/m) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have hs := (tendsto_order.mp he).2 ((p:ℝ)/q - b) (sub_pos.mpr hb')
    obtain ⟨m, hm, hmM, hε⟩ := ((eventually_ge_atTop (1:ℕ)).and
      ((eventually_ge_atTop M).and hs)).exists
    obtain ⟨n, T, hn, ha⟩ := h m hm
    have hu : p*m*n ≤ q*(m*apCount 3 2 n+n) :=
      ha.trans (Nat.mul_le_mul_left q (Nat.add_le_add
        (Nat.mul_le_mul_left m (hits_le n T)) le_rfl))
    have hlow := (scaled_iff hq hm (hm.trans hn)).mp hu
    have hhigh : (apCount 3 2 n:ℝ)/n + 1/(m:ℝ) < (p:ℝ)/q := by
      calc
        _ < b + ((p:ℝ)/q - b) := add_lt_add (hM n (hmM.trans hn)) hε
        _ = _ := by ring
    exact (not_lt_of_ge hlow) hhigh
  · intro h m hm
    have hp : (0:ℝ) < 1/(m:ℝ) := one_div_pos.mpr (Nat.cast_pos.mpr hm)
    have he := (tendsto_order.mp hl).1 ((p:ℝ)/q - 1/(m:ℝ))
      ((sub_lt_self _ hp).trans_le h)
    obtain ⟨n, hs, hn⟩ := (he.and (eventually_ge_atTop m)).exists
    obtain ⟨T, ht⟩ := ap_attained n
    refine ⟨n, T, hn, ?_⟩
    rw [ht]
    exact (scaled_iff hq hm (hm.trans hn)).mpr (sub_lt_iff_lt_add.mp hs).le

/-- Cast the power with a variable exponent before specializing to the
large denominator shared by the density and finite cutoff arguments. -/
theorem intervalFloor_eq_nat :
    intervalFloor = (3 : ℝ) / (↑((2 : ℕ)^38053) : ℝ) := by
  have hp (k : ℕ) : (↑((2 : ℕ)^k) : ℝ) = (2 : ℝ)^k := by
    rw [Nat.cast_pow, Nat.cast_ofNat]
  exact congrArg (fun d : ℝ => (3 : ℝ) / d) (hp 38053).symm

theorem sharp_iff {δ : ℝ} (hd : HasDensity δ) :
    LaneTest 3 (2^38053) ↔ intervalFloor ≤ δ := by
  have h3 : ((3 : ℕ) : ℝ) = (3 : ℝ) := by norm_num
  rw [intervalFloor_eq_nat, ← h3]
  exact lane_iff (p := 3) (q := 2^38053) (by decide +kernel) hd

/-- The endpoint at 1 is an equivalence with the open problem. -/
theorem one_iff_collatz : LaneTest 1 1 ↔ CollatzDensity.OrdinaryCollatz := by
  obtain ⟨δ, h⟩ := native_result
  rw [lane_iff (by decide : 0 < (1:ℕ)) h.density, Nat.cast_one, div_one,
    ← vanishing_iff_collatz, h.vanishing]
  exact ⟨fun hl => le_antisymm h.upper hl, fun he => he.ge⟩

/-- Arbitrarily long finite prefixes with at most a 1/m fraction of
misses. This uses exactly the miss function of r13. -/
def SparseMiss : Prop :=
  ∀ m : ℕ, 1 ≤ m → ∃ n T : ℕ, m ≤ n ∧ m * J n T ≤ n

theorem sparse_iff_one : SparseMiss ↔ LaneTest 1 1 := by
  unfold SparseMiss LaneTest
  have he (m n T : ℕ) :
      m * J n T ≤ n ↔ 1*m*n ≤ 1*(m*apHits T n+n) := by
    rw [J, Nat.mul_sub, one_mul, one_mul]
    omega
  simp only [he]

theorem sparse_iff_collatz : SparseMiss ↔ CollatzDensity.OrdinaryCollatz :=
  sparse_iff_one.trans one_iff_collatz

end
end CollatzMonks.CriticalResidue.R14
