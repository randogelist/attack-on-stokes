import CollatzUniformPrefixBound.main

/-! A threshold may depend on the individual starting value.
It may even fail to grow on a set of natural density zero. -/
namespace CollatzUniformPrefixBound.Moving
open Filter Topology ConditionalClosure ConditionalClosure.Reciprocal20
set_option autoImplicit false
set_option maxHeartbeats 800000

/-- Natural density zero on the positive integers with an inclusive cutoff. -/
def DensityZero (p : ℕ → Prop) : Prop :=
  Tendsto (fun X : ℕ => (prefixCount p X : ℝ) / (X : ℝ)) atTop (𝓝 0)

private theorem cover {p q r : ℕ → Prop} (X : ℕ)
    (h : ∀ n : ℕ, p n → q n ∨ r n) :
    prefixCount p X ≤ prefixCount q X + prefixCount r X := by
  classical
  let A := (Finset.Icc 1 X).filter p
  let B := (Finset.Icc 1 X).filter q
  let D := (Finset.Icc 1 X).filter r
  have hs : A ⊆ B ∪ D := by
    intro n hn
    obtain ⟨hnX,ht⟩ := Finset.mem_filter.mp hn
    apply Finset.mem_union.mpr
    rcases h n ht with hq | hr
    · exact Or.inl (Finset.mem_filter.mpr ⟨hnX,hq⟩)
    · exact Or.inr (Finset.mem_filter.mpr ⟨hnX,hr⟩)
  change A.card ≤ B.card + D.card
  exact (Finset.card_le_card hs).trans (Finset.card_union_le B D)

/-- At each cutoff X the exceptional set is covered by a fixed-threshold
orbit tail and the starts on which the proposed threshold is small. -/
theorem split_count (f : ℕ → ℕ) (Y X : ℕ) :
    prefixCount (fun n => OrbitTail (f n) n) X ≤
      prefixCount (OrbitTail Y) X + prefixCount (fun n => f n < Y) X := by
  apply cover X
  intro n ht
  by_cases h : f n < Y
  · exact Or.inr h
  · exact Or.inl ⟨ht.1,fun k => lt_of_le_of_lt (le_of_not_gt h) (ht.2 k)⟩

/-- The only condition on f is that each fixed lower level has density zero. -/
theorem density_zero_of_small_levels (f : ℕ → ℕ)
    (hf : ∀ Y : ℕ, DensityZero (fun n => f n < Y)) :
    DensityZero (fun n => OrbitTail (f n) n) := by
  obtain ⟨C,hC,h⟩ := CollatzUniformPrefixBound.main
  unfold DensityZero at hf ⊢
  apply tendsto_order.mpr
  constructor
  · intro a ha
    exact Eventually.of_forall fun X => ha.trans_le (by positivity)
  intro ε hε
  have hh : 0 < ε/2 := half_pos hε
  obtain ⟨Y,hY,he⟩ := tao_error_small
    (toTaoTailInput hC (by norm_num : (0 : ℝ) < 5001/100000) h) hh
  change C * (Y : ℝ) ^ (-(5001/100000 : ℝ)) < ε/2 at he
  filter_upwards [(tendsto_order.mp (hf Y)).2 (ε/2) hh,
    eventually_gt_atTop (0 : ℕ)] with X hx hX
  have hp : (0 : ℝ) < X := by exact_mod_cast hX
  have hc : (prefixCount (fun n => OrbitTail (f n) n) X : ℝ) ≤
      (prefixCount (OrbitTail Y) X : ℝ) +
      (prefixCount (fun n => f n < Y) X : ℝ) := by
    exact_mod_cast split_count f Y X
  have hl := (div_lt_iff₀ hp).mp hx
  have hu := (h Y X (by omega)).trans_lt (mul_lt_mul_of_pos_right he hp)
  apply (div_lt_iff₀ hp).mpr
  linarith only [hc,hl,hu]

private theorem bounded_support {p : ℕ → Prop} (N : ℕ) (hp : ∀ n : ℕ, p n → n ≤ N) :
    DensityZero p := by
  classical
  have hc (X : ℕ) : prefixCount p X ≤ N := by
    have hs : (Finset.Icc 1 X).filter p ⊆ Finset.Icc 1 N := by
      intro n hn
      obtain ⟨hx,hp'⟩ := Finset.mem_filter.mp hn
      exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hx).1,hp n hp'⟩
    exact (Finset.card_le_card hs).trans (by simp [Nat.card_Icc])
  unfold DensityZero
  apply tendsto_order.mpr
  constructor
  · intro a ha
    exact Eventually.of_forall fun X => ha.trans_le (by positivity)
  intro ε hε
  obtain ⟨M,hM⟩ := exists_nat_gt ((N : ℝ) / ε)
  filter_upwards [eventually_gt_atTop M] with X hX
  have hx : (0 : ℝ) < X := by exact_mod_cast (show 0 < X by omega)
  have hmx : (M : ℝ) < X := by exact_mod_cast hX
  have hn := (div_lt_iff₀ hε).mp (hM.trans hmx)
  apply (div_lt_iff₀ hx).mpr
  rw [mul_comm ε]
  exact (Nat.cast_le.mpr (hc X)).trans_lt hn

/-- No monotonicity of the threshold is required. -/
theorem density_zero (f : ℕ → ℕ) (hf : Tendsto f atTop atTop) :
    DensityZero (fun n => OrbitTail (f n) n) := by
  apply density_zero_of_small_levels
  intro Y
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hf.eventually (eventually_ge_atTop Y))
  apply bounded_support N
  intro n hn
  change f n < Y at hn
  exact le_of_not_gt (fun h => (not_lt_of_ge (hN n h.le)) hn)

#print axioms CollatzUniformPrefixBound.Moving.density_zero_of_small_levels
#print axioms CollatzUniformPrefixBound.Moving.density_zero

end CollatzUniformPrefixBound.Moving
