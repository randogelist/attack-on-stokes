import CollatzDeltaOne.ShortRank.Prefix.Spine.Split
import CollatzDeltaOne.Spine.Witness
import CollatzDeltaOne.FixedNaturalDensity.Spine.Criterion

/-!
Only the first X members of 3j+2 are tested. The time T bounds the
ordinary, unaccelerated orbit. It can vary between dyadic cutoffs.
-/
namespace CollatzDeltaOne.ShortRank.Prefix
open Filter Topology
set_option autoImplicit false
set_option maxHeartbeats 600000

def captured (X T : ℕ) : Finset ℕ :=
  (Finset.range X).filter fun j =>
    0 < ((Finset.range (T+1)).filter fun k =>
      CollatzDensity.ordinaryOrbit k (3*j+2) = 1).card

private theorem point_le {j X : ℕ} (hj : j < X) : 3*j+2 ≤ 3*X := by
  calc
    _ ≤ 3*j+3 := Nat.add_le_add_left (by decide : 2 ≤ 3) _
    _ = 3*j.succ := (Nat.mul_succ 3 j).symm
    _ ≤ _ := Nat.mul_le_mul_left 3 hj

theorem mem_captured (X T j : ℕ) :
    j ∈ captured X T ↔ j < X ∧ 3*j+2 ∈ witnessed (3*X) T := by
  rw [captured, Finset.mem_filter, Finset.mem_range, Finset.card_pos,
    mem_witnessed, Finset.mem_Icc]
  constructor
  · rintro ⟨hl,k,hk⟩
    exact ⟨hl,⟨Nat.succ_pos (3*j+1),point_le hl⟩,k,Finset.mem_filter.mp hk⟩
  · rintro ⟨hl,_,k,hk,he⟩
    exact ⟨hl,k,Finset.mem_filter.mpr ⟨hk,he⟩⟩

theorem captured_le (X T : ℕ) : (captured X T).card ≤ (indices X).card := by
  apply Finset.card_le_card
  intro j hj
  obtain ⟨hl,hw⟩ := (mem_captured X T j).mp hj
  obtain ⟨hi,k,_,hk⟩ := (mem_witnessed (3*X) T (3*j+2)).mp hw
  exact (mem_indices X j).mpr ⟨hl,(Finset.mem_Icc.mp hi).1,k,hk⟩

theorem captured_eq (X : ℕ) : ∃ T : ℕ, captured X T = indices X := by
  obtain ⟨T,ht⟩ := witnessed_eq (3*X)
  refine ⟨T, ?_⟩
  ext j
  rw [mem_captured, ht, mem_hits, mem_indices]
  constructor
  · exact fun h => ⟨h.1,h.2.2⟩
  · rintro ⟨hj,hh⟩
    exact ⟨hj,point_le hj,hh⟩

private theorem quota (d X c : ℕ) (hx : 0 < X) :
    1 / ((d : ℝ)+1) < (c : ℝ) / X ↔ X < (d+1) * c := by
  have hd : (0 : ℝ) < ((d+1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos d)
  have hx' : (0 : ℝ) < X := Nat.cast_pos.mpr hx
  rw [← Nat.cast_succ, div_lt_div_iff₀ hd hx', one_mul,
    mul_comm (c : ℝ), ← Nat.cast_mul, Nat.cast_lt]

private theorem finite_test (d X : ℕ) (hx : 0 < X) :
    1 / ((d : ℝ)+1) < portion X ↔
      ∃ T : ℕ, X < (d+1) * (captured X T).card := by
  rw [portion, quota d X _ hx]
  constructor
  · intro h
    obtain ⟨T,hT⟩ := captured_eq X
    exact ⟨T, by rw [hT]; exact h⟩
  · rintro ⟨T,hT⟩
    exact hT.trans_le (Nat.mul_le_mul_left _ (captured_le X T))

theorem dyadic_limit {δ : ℝ} (ht : Tendsto share atTop (𝓝 δ)) :
    Tendsto (fun n : ℕ => portion (2^n)) atTop (𝓝 δ) := by
  have hd : Tendsto (fun n : ℕ => (2 : ℕ)^n) atTop atTop := by
    refine tendsto_atTop.2 fun N => ?_
    filter_upwards [eventually_ge_atTop N] with n hn
    exact hn.trans (Nat.lt_two_pow_self (n := n)).le
  exact (portion_limit ht).comp hd

def PositiveTest : Prop :=
  ∃ d : ℕ, ∀ N : ℕ, ∃ n ≥ N, ∃ T : ℕ,
    2^n < (d+1) * (captured (2^n) T).card

theorem positive_iff :
    CollatzDensity.COLLATZ_POSITIVE_NATURAL_DENSITY ↔ PositiveTest := by
  obtain ⟨A,_,_,hu,ht⟩ := density_limit
  rw [FixedNaturalDensity.positive_iff_limit ht hu,
    FixedNaturalDensity.positive_iff_frequent (dyadic_limit ht)]
  constructor
  · rintro ⟨d,h⟩
    refine ⟨d,fun N => ?_⟩
    obtain ⟨n,hn,hp⟩ := h N
    exact ⟨n,hn,(finite_test d (2^n) (Nat.two_pow_pos n)).mp hp⟩
  · rintro ⟨d,h⟩
    refine ⟨d,fun N => ?_⟩
    obtain ⟨n,hn,hp⟩ := h N
    exact ⟨n,hn,(finite_test d (2^n) (Nat.two_pow_pos n)).mpr hp⟩

/-- The factor 2^k is cancelled before the count is substituted. -/
private theorem quota_shift (k n c : ℕ) :
    2^(n+k) < 2^k * c ↔ 2^n < c := by
  rw [Nat.add_comm n k, Nat.pow_add, Nat.mul_lt_mul_left (Nat.two_pow_pos k)]

/-- For a multiplier d times a power of two, only the quotient by d
remains. Both the strict comparison and the rounding are exact. -/
theorem divided_quota (d k n c : ℕ) (hd : 0 < d) :
    2^(n+k) < (d * 2^k) * c ↔ 2^n / d < c := by
  rw [Nat.div_lt_iff_lt_mul hd, Nat.mul_comm c d, Nat.mul_comm d (2^k),
    Nat.mul_assoc (2^k) d c, quota_shift]

theorem third_quota (k n T : ℕ) :
    2^(n+k) < (3 * 2^k) * (captured (2^(n+k)) T).card ↔
      2^n / 3 < (captured (2^(n+k)) T).card :=
  divided_quota 3 k n _ (by decide)

/-- A fixed bit shift replaces the arbitrary positive multiplier. -/
def ShiftTest : Prop :=
  ∃ k : ℕ, ∀ N : ℕ, ∃ n ≥ N, ∃ T : ℕ,
    2^n < (captured (2^(n+k)) T).card

theorem shift_iff : PositiveTest ↔ ShiftTest := by
  constructor
  · rintro ⟨d,h⟩
    let k := Nat.clog 2 (d+1)
    have hc : d+1 ≤ 2^k := Nat.le_pow_clog (by decide : 1 < 2) (d+1)
    refine ⟨k,fun N => ?_⟩
    obtain ⟨m,hm,T,ht⟩ := h (N+k)
    have hmk := (Nat.le_add_left k N).trans hm
    have hs := ht.trans_le (Nat.mul_le_mul_right _ hc)
    have he : m = m-k+k := (Nat.sub_add_cancel hmk).symm
    rw [he] at hm hs
    exact ⟨m-k,Nat.le_of_add_le_add_right hm,T,(quota_shift k (m-k) _).mp hs⟩
  · rintro ⟨k,h⟩
    refine ⟨2^k-1,fun N => ?_⟩
    obtain ⟨n,hn,T,ht⟩ := h N
    refine ⟨n+k,hn.trans (Nat.le_add_right n k),T,?_⟩
    rw [Nat.sub_add_cancel (show 1 ≤ 2^k from Nat.two_pow_pos k)]
    exact (quota_shift k n _).mpr ht

theorem positive_iff_shift :
    CollatzDensity.COLLATZ_POSITIVE_NATURAL_DENSITY ↔ ShiftTest :=
  positive_iff.trans shift_iff

end CollatzDeltaOne.ShortRank.Prefix
