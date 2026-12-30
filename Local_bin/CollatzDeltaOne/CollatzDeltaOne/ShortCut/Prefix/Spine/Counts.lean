import CollatzDeltaOne.ShortCut.Prefix.Spine.Certificate
import CollatzDeltaOne.ShortCut.Prefix.Spine.Dyadic

/-! Two ordinary-orbit counters and the qualitative positivity test.
Both counters keep a single common time horizon for the entire prefix. -/
namespace CollatzDeltaOne.ShortCut.Prefix
open Filter Topology
set_option autoImplicit false
set_option maxHeartbeats 900000

def allStarts (X T : ℕ) : ℕ := (witnessed X T).card

def oddStarts (X T : ℕ) : ℕ :=
  ((witnessed (2*X) T).filter (fun n => n%2=1)).card

theorem all_represents : Represents allStarts share :=
  ⟨bounded_le, full_window⟩

theorem odd_represents :
    Represents oddStarts (fun X => (oddCount X : ℝ) / X) := by
  constructor
  · intro X T
    have hs : oddStarts X T ≤ oddCount X := by
      unfold oddStarts oddCount
      refine Finset.card_le_card ?_
      intro n hn
      obtain ⟨hn',ho⟩ := Finset.mem_filter.mp hn
      exact Finset.mem_filter.mpr ⟨bounded_subset (2*X) T hn', ho⟩
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr hs) (Nat.cast_nonneg X)
  · intro X
    obtain ⟨T,ht⟩ := witnessed_eq (2*X)
    refine ⟨T,?_⟩
    unfold oddStarts oddCount
    rw [ht]

/-- One fixed multiplier must work at unbounded dyadic indices. -/
def Many (c : Counter) : Prop :=
  ∃ m : ℕ, 0 < m ∧ ∀ d : ℕ, ∃ j T : ℕ, d ≤ j ∧ 2^j ≤ m * c (2^j) T

theorem scale_iff {m X : ℕ} (hm : 0 < m) (hx : 0 < X) (y : ℕ) :
    X ≤ m*y ↔ (1:ℝ)/m ≤ (y:ℝ)/X := by
  have hm' : (0:ℝ) < m := Nat.cast_pos.mpr hm
  have hx' : (0:ℝ) < X := Nat.cast_pos.mpr hx
  rw [div_le_div_iff₀ hm' hx', one_mul, mul_comm (y:ℝ)]
  constructor <;> intro h <;> exact_mod_cast h

theorem positive_iff_many {f : ℕ → ℝ} {c : Counter} (hc : Represents c f)
    {δ : ℝ} (hf : Tendsto f atTop (𝓝 δ)) : 0 < δ ↔ Many c := by
  have hd : Tendsto (fun j : ℕ => f (2^j)) atTop (𝓝 δ) := hf.comp dyadic_cofinal
  constructor
  · intro hp
    obtain ⟨m,hm⟩ := exists_nat_gt (1/δ)
    have hm' : (0:ℝ) < m := (div_pos (by norm_num : (0:ℝ) < 1) hp).trans hm
    have hm₀ : 0 < m := Nat.cast_pos.mp hm'
    have hcut : (1:ℝ)/m < δ := by
      apply (div_lt_iff₀ hm').mpr
      rw [mul_comm δ]
      exact (div_lt_iff₀ hp).mp hm
    refine ⟨m,hm₀,?_⟩
    intro d
    obtain ⟨j,hj,hf'⟩ := ((eventually_ge_atTop d).and (hd.eventually (lt_mem_nhds hcut))).exists
    obtain ⟨T,he⟩ := hc.2 (2^j)
    refine ⟨j,T,hj,(scale_iff hm₀ (pow_pos (by decide : 0 < (2:ℕ)) j) _).mpr ?_⟩
    rw [he]
    have hstrict : (1:ℝ)/m < f (2^j) := hf'
    exact hstrict.le
  · rintro ⟨m,hm,hw⟩
    have hp : (0:ℝ) < 1 / (m:ℝ) := by positivity
    suffices hz : (1:ℝ) / m ≤ δ from hp.trans_le hz
    by_contra! hlt
    obtain ⟨d,hsmall⟩ := eventually_atTop.1 (hd.eventually (gt_mem_nhds hlt))
    obtain ⟨j,T,hj,hs⟩ := hw d
    have hfrac := (scale_iff hm (pow_pos (by decide : 0 < (2:ℕ)) j) _).mp hs
    exact (not_lt_of_ge (hfrac.trans (hc.1 (2^j) T))) (hsmall j hj)

end CollatzDeltaOne.ShortCut.Prefix
