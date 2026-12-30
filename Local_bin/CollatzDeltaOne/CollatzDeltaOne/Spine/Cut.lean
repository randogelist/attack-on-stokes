import CollatzDeltaOne.Spine.Inverse

/-! Composition of the exact inverse weights at any intermediate layer. -/

namespace CollatzDeltaOne.Inverse

open CollatzAP
set_option autoImplicit false
set_option maxHeartbeats 800000

noncomputable def factor (t n : ℕ) : ℝ :=
  (3 : ℝ) ^ odds t n / (2 : ℝ) ^ t

noncomputable def atNode (t y : ℕ) : ℝ :=
  ∑ n ∈ (Finset.Icc 1 (y * 2 ^ t)).filter (fun n => orbit t n = y), factor t n

theorem factor_nonneg (t n : ℕ) : 0 ≤ factor t n := by
  unfold factor
  positivity

theorem odds_cut (s t n : ℕ) :
    odds (s+t) n = odds s (orbit t n) + odds t n := by
  induction s with
  | zero => simp [odds]
  | succ s ih =>
    rw [Nat.succ_add]
    change odds (s+t) n + orbit (s+t) n % 2 =
      (odds s (orbit t n) + orbit s (orbit t n) % 2) + odds t n
    rw [ih, orbit_add]
    omega

theorem factor_cut (s t n : ℕ) :
    factor (s+t) n = factor s (orbit t n) * factor t n := by
  unfold factor
  rw [odds_cut, pow_add, pow_add, div_mul_div_comm]

private def fiber (t y : ℕ) : Finset ℕ :=
  (Finset.Icc 1 (y * 2 ^ t)).filter (fun n => orbit t n = y)

private theorem fiber_eq {t y n : ℕ} (h : n ∈ fiber t y) : orbit t n = y := by
  simp only [fiber, Finset.mem_filter] at h
  exact h.2

private theorem layer_cut (s t : ℕ) :
    layer (s+t) = (layer s).biUnion (fiber t) := by
  ext n
  rw [Finset.mem_biUnion]
  constructor
  · intro hn
    have hu := (mem_layer_iff _ _).mp hn
    rw [orbit_add] at hu
    refine ⟨orbit t n, (mem_layer_iff _ _).mpr hu, ?_⟩
    rw [fiber, Finset.mem_filter, Finset.mem_Icc]
    refine ⟨⟨layer_positive hn, ?_⟩, rfl⟩
    have hpow : 0 < 3 ^ odds t n := by positivity
    calc
      n = 1 * n := (one_mul n).symm
      _ ≤ 3 ^ odds t n * n := Nat.mul_le_mul_right _ hpow
      _ ≤ 2 ^ t * orbit t n := affine_le t n
      _ = orbit t n * 2 ^ t := Nat.mul_comm _ _
  · rintro ⟨y,hy,hn⟩
    apply (mem_layer_iff _ _).mpr
    rw [orbit_add, fiber_eq hn]
    exact (mem_layer_iff _ _).mp hy

theorem cut (s t : ℕ) :
    weight (s+t) = ∑ n ∈ layer s, factor s n * atNode t n := by
  have hd : Set.PairwiseDisjoint (↑(layer s) : Set ℕ) (fiber t) := by
    intro x _ y _ hxy
    apply Finset.disjoint_left.mpr
    intro n hx hy
    exact hxy ((fiber_eq hx).symm.trans (fiber_eq hy))
  change (∑ n ∈ layer (s+t), factor (s+t) n) = _
  rw [layer_cut, Finset.sum_biUnion hd]
  refine Finset.sum_congr rfl ?_
  intro y _
  change (∑ n ∈ fiber t y, factor (s+t) n) =
    factor s y * ∑ n ∈ fiber t y, factor t n
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro n hn
  rw [factor_cut, fiber_eq hn]

end CollatzDeltaOne.Inverse
