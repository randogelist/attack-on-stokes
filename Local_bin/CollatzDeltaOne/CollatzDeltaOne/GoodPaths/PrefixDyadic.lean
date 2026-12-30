import CollatzDeltaOne.GoodPaths.PrefixArithmetic

/-!
Only powers of two are needed as cutoffs. The test for positivity
uses a fixed shift d. The test for a specified lower bound uses one
strict numerator per scale and an independently chosen shift j.
-/
namespace CollatzDeltaOne.GoodPaths
open Filter Topology
noncomputable section
set_option autoImplicit false

private theorem past_cutoff (d N : ℕ) : N < (2:ℕ)^(d+(Nat.log 2 N+1)) :=
  (Nat.lt_pow_succ_log_self (by decide : 1 < 2) N).trans_le
    (pow_le_pow_right₀ (by decide : 1 ≤ (2:ℕ)) (Nat.le_add_left _ _))

/-- A fixed binary shift suffices for positivity. -/
theorem positive_iff_dyadic :
    CollatzDensity.COLLATZ_POSITIVE_NATURAL_DENSITY ↔
      ∃ d : ℕ, ∀ n : ℕ, ∃ T : ℕ, 2^n ≤ (witnessed (2^(d+n)) T).card := by
  constructor
  · intro hp
    obtain ⟨B,hB,h⟩ := positive_iff_all.mp hp
    let d := Nat.log 2 B + 1
    have hu : B ≤ (2:ℕ)^d := (Nat.lt_pow_succ_log_self (by decide : 1 < 2) B).le
    have hb : 0 < (2:ℕ)^d := hB.trans_le hu
    refine ⟨d,?_⟩
    intro n
    obtain ⟨T,hw⟩ := h (2^(d+n)) (by positivity)
    have hprod : 2^d * 2^n ≤ 2^d * (witnessed (2^(d+n)) T).card :=
      (pow_add (2:ℕ) d n).symm.trans_le (hw.trans (Nat.mul_le_mul_right _ hu))
    refine ⟨T,le_of_not_gt ?_⟩
    intro hlt
    exact (not_lt_of_ge hprod) (Nat.mul_lt_mul_of_pos_left hlt hb)
  · rintro ⟨d,h⟩
    apply positive_iff_cofinal.mpr
    refine ⟨2^d,by positivity,?_⟩
    intro N
    let n := Nat.log 2 N + 1
    obtain ⟨T,hT⟩ := h n
    exact ⟨2^(d+n),past_cutoff d N,T,
      (pow_add (2:ℕ) d n).trans_le (Nat.mul_le_mul_left _ hT)⟩

/-- For r*b > 0, the largest natural a with a < r*b. At exact
integer thresholds the subtraction by one is essential. -/
def strictNumerator (r : ℝ) (b : ℕ) : ℕ := ⌈r * (b:ℝ)⌉₊ - 1

private theorem below_ceil (x : ℝ) (a : ℕ) :
    a < ⌈x⌉₊ ↔ (a:ℝ) < x := by
  rw [← not_le, Nat.ceil_le, not_le]

theorem le_strictNumerator_iff {r : ℝ} {b : ℕ} (hr : 0 < r) (hb : 0 < b) (a : ℕ) :
    a ≤ strictNumerator r b ↔ (a:ℝ) < r * b := by
  have hp : 0 < ⌈r * (b:ℝ)⌉₊ :=
    (below_ceil _ 0).mpr (by rw [Nat.cast_zero]; exact mul_pos hr (Nat.cast_pos.mpr hb))
  unfold strictNumerator
  rw [← below_ceil]
  constructor
  · intro ha
    exact ha.trans_lt (Nat.sub_lt hp (Nat.succ_pos 0))
  · intro ha
    exact Nat.sub_le_sub_right (Nat.succ_le_of_lt ha) 1

/-- Cancel the dyadic denominator. The remaining scale factor becomes
a natural number division, which preserves equality at the boundary. -/
theorem ratio_dyadic (a n j : ℕ) :
    RatioTest a (2^n) (2^(n+j)) ↔
      ∃ T : ℕ, a ≤ (witnessed (2^(n+j)) T).card / 2^j := by
  have hn : 0 < (2:ℕ)^n := by positivity
  have hj : 0 < (2:ℕ)^j := by positivity
  simp only [pow_add (2:ℕ) n j, ratio_at_multiple hn, Nat.le_div_iff_mul_le hj]

def DyadicFloor (r : ℝ) : Prop :=
  ∀ n : ℕ, ∃ j T : ℕ,
    strictNumerator r (2^n) ≤ (witnessed (2^(n+j)) T).card / 2^j

theorem dyadic_iff_of_limit {δ r : ℝ} (hδ : 0 ≤ δ) (hr : 0 < r)
    (ht : Tendsto share atTop (𝓝 δ)) : r ≤ δ ↔ DyadicFloor r := by
  constructor
  · intro h n
    let b := (2:ℕ)^n
    let a := strictNumerator r b
    have hb : 0 < b := pow_pos (by decide : 0 < (2:ℕ)) n
    have ha : (a:ℝ) < r * b := (le_strictNumerator_iff hr hb a).mp le_rfl
    have hs : (a:ℝ) / b < δ :=
      ((div_lt_iff₀ (Nat.cast_pos.mpr hb : 0 < (b:ℝ))).mpr ha).trans_le h
    obtain ⟨N,hN⟩ := eventually_atTop.1 (ht.eventually (lt_mem_nhds hs))
    let j := Nat.log 2 N + 1
    have hx : N < (2:ℕ)^(n+j) := past_cutoff n N
    have hh : (a:ℝ) / b < share (2^(n+j)) := hN _ hx.le
    exact ⟨j,(ratio_dyadic a n j).mp
      ((ratio_iff_share a hb ((Nat.zero_le N).trans_lt hx)).mpr hh.le)⟩
  · intro h
    apply le_of_dyadic_tests hδ ht
    intro n a ha
    have hb : 0 < (2:ℕ)^n := by positivity
    have hu : a ≤ strictNumerator r (2^n) :=
      (le_strictNumerator_iff hr hb a).mpr
        ((div_lt_iff₀ (Nat.cast_pos.mpr hb : 0 < ((2^n:ℕ):ℝ))).mp ha)
    obtain ⟨j,T,hT⟩ := h n
    have hx : (2:ℕ)^n ≤ 2^(n+j) :=
      pow_le_pow_right₀ (by decide : 1 ≤ (2:ℕ)) (Nat.le_add_right _ _)
    exact ⟨2^(n+j),hx,(ratio_dyadic a n j).mpr ⟨T,hu.trans hT⟩⟩

/-- The arithmetic criterion leaves the existence of the witnesses open. -/
theorem explicit_iff_dyadic :
    CollatzDensity.COLLATZ_EXPLICIT_NATURAL_DENSITY ↔ DyadicFloor lower := by
  obtain ⟨δ,hδ,_,hlim⟩ := CollatzDeltaOne.prefix_limit
  have ht : Tendsto share atTop (𝓝 δ) := hlim
  exact explicit_iff_prefix_floor.trans
    ((floor_iff_of_limit (r := lower) hδ ht).symm.trans (dyadic_iff_of_limit hδ lower_pos ht))

#print axioms CollatzDeltaOne.GoodPaths.positive_iff_dyadic
#print axioms CollatzDeltaOne.GoodPaths.explicit_iff_dyadic

end
end CollatzDeltaOne.GoodPaths
