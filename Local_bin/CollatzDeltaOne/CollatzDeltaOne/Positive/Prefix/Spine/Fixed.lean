import CollatzDeltaOne.Positive.Prefix.Spine.Reduced
import CollatzDeltaOne.FixedNaturalDensity.main

/-!
The density is determined by finite ordinary-orbit tests at unbounded
powers of two. At the boundary, test all rational numbers strictly below
the proposed bound. Convergence alone need not put any term above its limit.
-/
namespace CollatzDeltaOne.Positive.Prefix
open Filter Topology
set_option autoImplicit false
set_option maxHeartbeats 800000

def RationalTests (a : ℝ) : Prop :=
  ∀ p q : ℕ, 0 < q → (p : ℝ) / q < a → CofinalRatio p q

/-- Only powers of two occur as denominators. -/
def ReducedTests (a : ℝ) : Prop :=
  ∀ p k : ℕ, (p : ℝ) / ((2^k : ℕ) : ℝ) < a → Reduced p k

private theorem separate {δ a : ℝ} (hd : 0 ≤ δ) (h : δ < a) :
    ∃ p k : ℕ, δ < (p : ℝ) / ((2^k : ℕ) : ℝ) ∧ (p : ℝ) / ((2^k : ℕ) : ℝ) < a := by
  have ha : 0 < a - δ := sub_pos.mpr h
  -- Round the reciprocal gap up to a power of two, using its bit length.
  let b := ⌊1 / (a - δ)⌋₊
  let k := Nat.log 2 b + 1
  let q : ℕ := 2^k
  have hb : b+1 ≤ q := Nat.lt_pow_succ_log_self (by decide : 1 < 2) b
  have hcast := (Nat.cast_le (α := ℝ)).mpr hb
  rw [Nat.cast_add, Nat.cast_one] at hcast
  have hq : 1 / (a - δ) < (q : ℝ) := (Nat.lt_floor_add_one _).trans_le hcast
  have hq' : 0 < (q : ℝ) := Nat.cast_pos.mpr (Nat.pow_pos (by decide))
  have hgap : 1 < (q : ℝ) * (a - δ) := (div_lt_iff₀ ha).mp hq
  rw [mul_comm (q : ℝ), sub_mul, lt_sub_iff_add_lt] at hgap
  let m := ⌊δ * (q : ℝ)⌋₊
  have hm : (m : ℝ) ≤ δ * (q : ℝ) := Nat.floor_le (mul_nonneg hd hq'.le)
  suffices δ < ((m+1 : ℕ) : ℝ) / q ∧ ((m+1 : ℕ) : ℝ) / q < a from ⟨m+1,k,this⟩
  rw [lt_div_iff₀ hq', div_lt_iff₀ hq', Nat.cast_add, Nat.cast_one]
  refine ⟨Nat.lt_floor_add_one _, ?_⟩
  rw [add_comm (m : ℝ)]
  exact (add_le_add (le_refl (1:ℝ)) hm).trans_lt hgap

theorem reduced_of_rational {a : ℝ} (h : RationalTests a) : ReducedTests a := by
  intro p k hp
  exact (cofinal_iff_reduced p k).mp (h p (2^k) (Nat.pow_pos (by decide)) hp)

theorem bound_iff_reduced {δ : ℝ} (hd : 0 ≤ δ) (ht : Tendsto share atTop (𝓝 δ))
    (a : ℝ) : a ≤ δ ↔ ReducedTests a := by
  constructor
  · intro ha p k hp
    exact (cofinal_iff_reduced p k).mp
      (cofinal_of_ratio_lt ht (Nat.pow_pos (by decide)) (hp.trans_le ha))
  · intro h
    by_contra! hlt
    obtain ⟨p,k,hp,ha⟩ := separate hd hlt
    have hc := (cofinal_iff_reduced p k).mpr (h p k ha)
    exact (not_le_of_gt hp) (ratio_le_of_cofinal ht (Nat.pow_pos (by decide)) hc)

theorem bound_iff_tests {δ : ℝ} (hd : 0 ≤ δ) (ht : Tendsto share atTop (𝓝 δ))
    (a : ℝ) : a ≤ δ ↔ RationalTests a := by
  constructor
  · intro ha p q hq hp
    exact cofinal_of_ratio_lt ht hq (hp.trans_le ha)
  · intro h
    exact (bound_iff_reduced hd ht a).mpr (reduced_of_rational h)

theorem rational_iff_reduced (a : ℝ) : RationalTests a ↔ ReducedTests a := by
  obtain ⟨δ,hd,_,ht⟩ := prefix_limit
  have ht' : Tendsto share atTop (𝓝 δ) := ht
  exact (bound_iff_tests hd ht' a).symm.trans (bound_iff_reduced hd ht' a)

theorem fixed_limit :
    ∃! δ : ℝ, FixedNaturalDensity.LimitAt δ ∧
      ∀ a : ℝ, a ≤ δ ↔ RationalTests a := by
  obtain ⟨δ,hd,hu⟩ := FixedNaturalDensity.unique_limit
  refine ⟨δ,⟨hd,bound_iff_tests hd.1 hd.2.2.1⟩,?_⟩
  intro b hb
  exact hu b hb.1

theorem layer_iff_cofinal :
    FixedNaturalDensity.LayerFloor ↔
      ∃ K : ℕ, 0 < K ∧ ∀ J : ℕ, ∃ j ≥ J, ∃ T : ℕ, checkAt K j T = true :=
  FixedNaturalDensity.positive_iff_layer.symm.trans positive_iff_cofinal

/-- This characterizes the exact r7 constant. It does not assert the tests. -/
theorem explicit_iff_tests :
    CollatzDensity.COLLATZ_EXPLICIT_NATURAL_DENSITY ↔ RationalTests lower := by
  constructor
  · rintro ⟨hl,δ,hb,_,ht⟩
    exact (bound_iff_tests (hl.le.trans hb) ht lower).mp hb
  · intro h
    obtain ⟨δ,⟨hd,hb⟩,_⟩ := fixed_limit
    exact ⟨lower_pos,δ,(hb lower).mpr h,hd.2.1,hd.2.2.1⟩

/-- Specialize only after the arbitrary real threshold has been handled. -/
theorem explicit_iff_reduced :
    CollatzDensity.COLLATZ_EXPLICIT_NATURAL_DENSITY ↔ ReducedTests lower :=
  explicit_iff_tests.trans (rational_iff_reduced lower)

#print axioms CollatzDeltaOne.Positive.Prefix.explicit_iff_reduced
#print axioms CollatzDeltaOne.Positive.Prefix.fixed_limit
#print axioms CollatzDeltaOne.Positive.Prefix.layer_iff_cofinal
#print axioms CollatzDeltaOne.Positive.Prefix.explicit_iff_tests

end CollatzDeltaOne.Positive.Prefix
