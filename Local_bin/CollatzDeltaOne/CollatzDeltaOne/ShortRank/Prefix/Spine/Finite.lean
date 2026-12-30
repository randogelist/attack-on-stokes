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

theorem mem_captured (X T j : ℕ) :
    j ∈ captured X T ↔ j < X ∧ 3*j+2 ∈ witnessed (3*X) T := by
  rw [captured, Finset.mem_filter, Finset.mem_range, Finset.card_pos,
    mem_witnessed, Finset.mem_Icc]
  constructor
  · rintro ⟨hl,k,hk⟩
    exact ⟨hl,⟨by omega,by omega⟩,k,Finset.mem_filter.mp hk⟩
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
    exact ⟨hj,by omega,hh⟩

private theorem finite_test (d X : ℕ) (hx : 0 < X) :
    1 / ((d : ℝ)+1) < portion X ↔
      ∃ T : ℕ, X < (d+1) * (captured X T).card := by
  have hd : 0 < (d : ℝ)+1 := by positivity
  have hx' : (0 : ℝ) < X := Nat.cast_pos.mpr hx
  have he : 1 / ((d : ℝ)+1) < portion X ↔ X < (d+1) * (indices X).card := by
    rw [portion, div_lt_div_iff₀ hd hx', one_mul, mul_comm _ ((d : ℝ)+1)]
    constructor <;> intro h <;> exact_mod_cast h
  rw [he]
  constructor
  · intro h
    obtain ⟨T,hT⟩ := captured_eq X
    exact ⟨T, by rw [hT]; exact h⟩
  · rintro ⟨T,hT⟩
    exact hT.trans_le (Nat.mul_le_mul_left _ (captured_le X T))

theorem dyadic_limit {δ : ℝ} (ht : Tendsto share atTop (𝓝 δ)) :
    Tendsto (fun n : ℕ => portion (2^n)) atTop (𝓝 δ) := by
  have hpow (n : ℕ) : n < (2 : ℕ)^n := by
    induction n with
    | zero => decide
    | succ n ih => rw [pow_succ]; omega
  have hd : Tendsto (fun n : ℕ => (2 : ℕ)^n) atTop atTop := by
    refine tendsto_atTop.2 fun N => ?_
    filter_upwards [eventually_ge_atTop N] with n hn
    exact hn.trans (hpow n).le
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
    exact ⟨n,hn,(finite_test d (2^n) (by positivity)).mp hp⟩
  · rintro ⟨d,h⟩
    refine ⟨d,fun N => ?_⟩
    obtain ⟨n,hn,hp⟩ := h N
    exact ⟨n,hn,(finite_test d (2^n) (by positivity)).mpr hp⟩

end CollatzDeltaOne.ShortRank.Prefix
