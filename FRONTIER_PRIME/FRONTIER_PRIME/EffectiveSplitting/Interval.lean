import FRONTIER_PRIME.EffectiveSplitting.Inputs

/-! From a single-height prime count to the interval on which the sieve runs.
Both errors are charged at the right endpoint. -/

namespace FrontierPrime.ES
open scoped Classical
set_option autoImplicit false

theorem window_subtract (P : ℕ → ℕ → ℕ → Prop) (m n : ℕ) {u v : ℕ}
    (hu : 1 ≤ u) (huv : u ≤ v) :
    windowCount P m n u v = windowCount P m n 1 v - windowCount P m n 1 u := by
  let S := fun a b => (Finset.Ioc a b).filter (P m n)
  have he : S u v ∪ S 1 u = S 1 v := by
    ext q
    simp only [S, Finset.mem_union, Finset.mem_filter, Finset.mem_Ioc]
    constructor
    · rintro (⟨⟨h₁,h₂⟩,hp⟩ | ⟨⟨h₁,h₂⟩,hp⟩)
      · exact ⟨⟨hu.trans_lt h₁,h₂⟩, hp⟩
      · exact ⟨⟨h₁,h₂.trans huv⟩, hp⟩
    · rintro ⟨⟨h₁,h₂⟩,hp⟩
      rcases le_or_gt q u with h | h
      · exact Or.inr ⟨⟨h₁,h⟩,hp⟩
      · exact Or.inl ⟨⟨h,h₂⟩,hp⟩
  have hd : Disjoint (S u v) (S 1 u) := by
    apply Finset.disjoint_left.mpr
    intro q h k
    exact (Finset.mem_Ioc.mp (Finset.mem_filter.mp h).1).1.not_ge
      (Finset.mem_Ioc.mp (Finset.mem_filter.mp k).1).2
  have hc : (S u v).card + (S 1 u).card = (S 1 v).card := by
    rw [← Finset.card_union_of_disjoint hd, he]
  apply eq_sub_iff_add_eq.mpr
  change ((S u v).card : ℝ) + ((S 1 u).card : ℝ) = ((S 1 v).card : ℝ)
  rw [← Nat.cast_add, hc]

private theorem invlog_integrable {u v : ℕ} (hu : 2 ≤ u) (huv : u ≤ v) :
    IntervalIntegrable (fun t : ℝ => (Real.log t)⁻¹) MeasureTheory.volume
      (u : ℝ) (v : ℝ) := by
  refine ContinuousOn.intervalIntegrable_of_Icc ?_ ?_
  · exact_mod_cast huv
  intro x hx
  have h2 : (2 : ℝ) ≤ (u : ℝ) := by exact_mod_cast hu
  have h1 : 1 < x := lt_of_lt_of_le (by norm_num : (1 : ℝ) < 2) (h2.trans hx.1)
  exact ((Real.continuousAt_log (by linarith : x ≠ 0)).inv₀
    (Real.log_pos h1).ne').continuousWithinAt

theorem li_subtract {u v : ℕ} (hu : 2 ≤ u) (huv : u ≤ v) :
    liPart u v = liPart 2 v - liPart 2 u := by
  apply eq_sub_iff_add_eq.mpr
  rw [add_comm]
  exact intervalIntegral.integral_add_adjacent_intervals
    (invlog_integrable (le_refl 2) hu) (invlog_integrable hu huv)

theorem log_height_nonneg {v : ℕ} (hv : 1 ≤ v) : 0 ≤ Real.log (2 * (v : ℝ)) := by
  have hv' : (1 : ℝ) ≤ (v : ℝ) := by exact_mod_cast hv
  exact Real.log_nonneg (by linarith)

theorem errorSize_mono (m n : ℕ) {u v : ℕ} (hu : 1 ≤ u) (huv : u ≤ v) :
    errorSize m n u ≤ errorSize m n v := by
  have h := log_height_nonneg hu
  have h' := log_height_nonneg (hu.trans huv)
  have hdisc := logDisc_nonneg m n
  have huv' : (u : ℝ) ≤ (v : ℝ) := by exact_mod_cast huv
  have hu' : 0 < (u : ℝ) := Nat.cast_pos.mpr hu
  have hlog := Real.log_le_log (show 0 < 2 * (u : ℝ) by positivity)
    (mul_le_mul_of_nonneg_left huv' (by norm_num : (0 : ℝ) ≤ 2))
  unfold errorSize
  exact mul_le_mul
    (mul_le_mul (Real.sqrt_le_sqrt huv') hlog h (Real.sqrt_nonneg _))
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg _)))
    (by positivity) (by positivity)

/-- The arithmetic criterion is applied only inside the interval. Any small
or ramified primes in the two initial segments cancel by subtraction. -/
theorem binomial_count_of_chebotarev (red : SplittingCriterion)
    (count : UniformChebotarev) : EffectiveBinomialCount := by
  obtain ⟨C,hC,h⟩ := count
  refine ⟨2 * C, by positivity, ?_⟩
  intro m n hm he hn hs hc hRH u v hmu hnu huv
  have hu := hm.trans hmu
  have hu1 : 1 ≤ u := by omega
  have heq : windowCount splitTest m n u v = windowCount fullySplit m n u v := by
    have hf : (Finset.Ioc u v).filter (splitTest m n) =
        (Finset.Ioc u v).filter (fullySplit m n) := by
      ext q
      simp only [Finset.mem_filter]
      refine and_congr_right fun hq => ?_
      have hqu := (Finset.mem_Ioc.mp hq).1
      by_cases hp : Nat.Prime q
      · exact red m n hm he hn hs hc q (hmu.trans_lt hqu) (hnu.trans_lt hqu) hp
      · simp [splitTest, fullySplit, hp]
    unfold windowCount
    rw [hf]
  let E := fun y => windowCount fullySplit m n 1 y - liPart 2 y / (degreeK m n : ℝ)
  have hv' : |E v| ≤ C * errorSize m n v := h m n hm he hn hs hc hRH v (hu.trans huv)
  have hu' : |E u| ≤ C * errorSize m n v :=
    (h m n hm he hn hs hc hRH u hu).trans
      (mul_le_mul_of_nonneg_left (errorSize_mono m n hu1 huv) hC.le)
  have hind : windowCount splitTest m n u v - liPart u v / (degreeK m n : ℝ) =
      E v - E u := by
    rw [heq, window_subtract fullySplit m n hu1 huv, li_subtract hu huv, sub_div]
    dsimp only [E]
    ring
  rw [hind]
  rw [sub_eq_add_neg]
  refine (abs_add_le _ _).trans ?_
  rw [abs_neg]
  exact (add_le_add hv' hu').trans_eq (by ring)

end FrontierPrime.ES
