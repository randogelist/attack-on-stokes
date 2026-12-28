import FractalCandidates.Spine.Digits

/-!
BX04. Keep the start index n separate from the depth d of a finite
approximation. At each split the four children are separated because
the next tail has length strictly less than the weight of the split.
-/
noncomputable section

open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology

namespace FractalCandidates

structure FatSpec : Prop where
  compact : IsCompact (sumset 3)
  perfect : Perfect (sumset 3)
  interior_empty : interior (sumset 3) = ∅
  volume_eq : volume (sumset 3) = (3 : ℝ≥0∞) / 32
  dimension : dimH (sumset 3) = 1

namespace Fat

/-- The preimage form of translation is convenient for Lebesgue measure. -/
def child (n : ℕ) (i : Fin 4) (T : Set ℝ) : Set ℝ :=
  (fun x => -(w n * num 3 i) + x) ⁻¹' T

def level : ℕ → ℕ → Set ℝ
  | 0, n => Icc 0 (S n * 3)
  | d+1, n => ⋃ i : Fin 4, child n i (level d (n+1))

private lemma inside (hs : ScaleSpec) (d n : ℕ) :
    level d n ⊆ Icc 0 (S n * 3) := by
  induction d generalizing n with
  | zero => exact fun _ hx => hx
  | succ d ih =>
    intro x hx
    rw [level] at hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp hx
    have hh : -(w n * num 3 i) + x ∈ Icc 0 (S (n+1) * 3) := ih (n+1) hi
    have hnum : num 3 i ≤ 3 := by simpa using (num_bounds 3 i).2
    have hn0 : 0 ≤ num 3 i := (num_bounds 3 i).1
    have hw := (hs.wpos n).le
    have hl := mul_nonneg hw hn0
    have hr := mul_le_mul_of_nonneg_left hnum hw
    have he : w n = S n - S (n+1) := rfl
    exact ⟨by linarith [hh.1], by linarith [hh.2]⟩

private lemma nested (hs : ScaleSpec) (d n : ℕ) :
    level (d+1) n ⊆ level d n := by
  induction d generalizing n with
  | zero => exact inside hs 1 n
  | succ d ih =>
    intro x hx
    rw [level] at hx ⊢
    obtain ⟨i, hi⟩ := mem_iUnion.mp hx
    exact mem_iUnion.mpr ⟨i, ih (n+1) hi⟩

private lemma measurable (d n : ℕ) : MeasurableSet (level d n) := by
  induction d generalizing n with
  | zero => exact measurableSet_Icc
  | succ d ih =>
    rw [level]
    refine MeasurableSet.iUnion fun i => ?_
    unfold child
    exact (measurable_const.add measurable_id) (ih (n+1))

private lemma unique_child (hs : ScaleSpec) {n d e : ℕ} {i j : Fin 4} {x : ℝ}
    (hi : x ∈ child n i (level d (n+1)))
    (hj : x ∈ child n j (level e (n+1))) : i = j := by
  have li : -(w n * num 3 i) + x ∈ Icc 0 (S (n+1) * 3) := inside hs d (n+1) hi
  have lj : -(w n * num 3 j) + x ∈ Icc 0 (S (n+1) * 3) := inside hs e (n+1) hj
  have prior {a b : Fin 4} (hab : a < b) :
      w n * num 3 a + S (n+1) * 3 < w n * num 3 b := by
    simpa using ordered_children hs (m := 3) (by decide) n hab
  rcases lt_trichotomy i j with hij | hij | hij
  · linarith [prior hij, li.2, lj.1]
  · exact hij
  · linarith [prior hij, lj.2, li.1]

private lemma level_contains (hs : ScaleSpec) (d n : ℕ) (a : ℕ → Fin 4) :
    digits 3 n a ∈ level d n := by
  induction d generalizing n a with
  | zero => simpa [level] using digit_bound hs 3 n a
  | succ d ih =>
    rw [level, digit_step hs 3 n a]
    apply mem_iUnion.mpr
    refine ⟨a 0, ?_⟩
    change -(w n * num 3 (a 0)) +
      (w n * num 3 (a 0) + digits 3 (n+1) (shift a)) ∈ level d (n+1)
    rw [show -(w n * num 3 (a 0)) +
      (w n * num 3 (a 0) + digits 3 (n+1) (shift a)) =
      digits 3 (n+1) (shift a) by ring]
    exact ih (n+1) (shift a)

/-- The first digit at depth one is forced at every depth. -/
theorem intersection (hs : ScaleSpec) (N : ℕ) :
    (⋂ d, level d N) = range (digits 3 N) := by
  refine Set.Subset.antisymm ?_ ?_
  · intro x hx
    refine realize hs (d := num 3) (N := N) (fun n => ⋂ d, level d n) 3 ?_ ?_ hx
    · intro n _ y hy
      have hy0 : y ∈ Icc 0 (S n * 3) := mem_iInter.mp hy 0
      rw [abs_of_nonneg hy0.1]
      exact hy0.2
    · intro n _ y hy
      have hy1 : y ∈ ⋃ i : Fin 4, child n i (level 0 (n+1)) := mem_iInter.mp hy 1
      obtain ⟨i, hi⟩ := mem_iUnion.mp hy1
      refine ⟨i, mem_iInter.mpr ?_⟩
      intro d
      have hyd : y ∈ ⋃ j : Fin 4, child n j (level d (n+1)) := mem_iInter.mp hy (d+1)
      obtain ⟨j, hj⟩ := mem_iUnion.mp hyd
      have hij := unique_child hs hi hj
      subst j
      change -(w n * num 3 i) + y ∈ level d (n+1) at hj
      rwa [sub_eq_add_neg, add_comm y]
  · rintro _ ⟨a, rfl⟩
    exact mem_iInter.mpr fun d => level_contains hs d N a

/-- The length of the disjoint approximation at finite depth. -/
theorem level_volume (hs : ScaleSpec) (d n : ℕ) :
    volume (level d n) = ENNReal.ofReal ((4 : ℝ)^d * S (d+n) * 3) := by
  induction d generalizing n with
  | zero => simp [level, Real.volume_Icc]
  | succ d ih =>
    let C : Fin 4 → Set ℝ := fun i => child n i (level d (n+1))
    have hm (i : Fin 4) : MeasurableSet (C i) := by
      unfold C child
      exact (measurable_const.add measurable_id) (measurable d (n+1))
    have hd : Pairwise (fun i j => Disjoint (C i) (C j)) :=
      fun _ _ hne => Set.disjoint_left.mpr fun _ hi hj => hne (unique_child hs hi hj)
    have hv (i : Fin 4) : volume (C i) = volume (level d (n+1)) :=
      measure_preimage_add volume (-(w n * num 3 i)) (level d (n+1))
    change volume (⋃ i, C i) = _
    rw [measure_iUnion hd hm, tsum_fintype]
    simp_rw [hv]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ih (n+1)]
    have he : (4 : ℝ)^(d+1) * S (d+1+n) * 3 =
        4 * (4^d * S (d+(n+1)) * 3) := by
      rw [show d+1+n = d+(n+1) by omega, pow_succ]
      ring
    rw [he, ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4)]
    norm_num

theorem length (hs : ScaleSpec) : volume (sumset 3) = (3 : ℝ≥0∞) / 32 := by
  have hm : Antitone (fun d => level d 0) :=
    antitone_nat_of_succ_le fun d => nested hs d 0
  have hf : volume (level 0 0) ≠ ∞ := by
    rw [level_volume hs]
    exact ENNReal.ofReal_ne_top
  have hm' := tendsto_measure_iInter_atTop
    (μ := (volume : Measure ℝ)) (s := fun d => level d 0)
    (fun d => (measurable d 0).nullMeasurableSet) hm ⟨0,hf⟩
  have hl := ENNReal.tendsto_ofReal (hs.asymp.mul_const 3)
  rw [sumset_eq hs 3, ← intersection hs 0]
  have he : Tendsto (volume ∘ (fun d => level d 0)) atTop
      (𝓝 (ENNReal.ofReal ((1 / 32 : ℝ) * 3))) := by
    simpa only [Function.comp_def, level_volume hs, Nat.add_zero] using hl
  have hlim := tendsto_nhds_unique hm' he
  rw [hlim, show (1 / 32 : ℝ) * 3 = 3 / 32 by norm_num,
    ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 32)]
  norm_num

private theorem perfect_range (hf : Continuous (digits 3 0))
    (hi : Function.Injective (digits 3 0)) : Perfect (range (digits 3 0)) := by
  refine ⟨(isCompact_range hf).isClosed, preperfect_iff_nhds.mpr ?_⟩
  rintro _ ⟨a, rfl⟩ U hU
  have ht : digits 3 0 ⁻¹' U ∈ 𝓝 a := hf.continuousAt hU
  rw [nhds_pi, Filter.mem_pi'] at ht
  obtain ⟨I, t, ht, hsub⟩ := ht
  obtain ⟨i, _, hiI⟩ := (Set.infinite_univ : (Set.univ : Set ℕ).Infinite).exists_notMem_finset I
  obtain ⟨b, hb⟩ := exists_ne (a i)
  let a' := Function.update a i b
  have ha' : a' ∈ (I : Set ℕ).pi t := by
    intro j hj
    have hji : j ≠ i := fun e => hiI (e ▸ hj)
    simpa [a', hji] using mem_of_mem_nhds (ht j)
  refine ⟨digits 3 0 a', ⟨hsub ha', Set.mem_range_self a'⟩, ?_⟩
  intro he
  exact hb (by simpa [a'] using congrFun (hi he) i)

private theorem empty_interior (hf : Continuous (digits 3 0))
    (hi : Function.Injective (digits 3 0)) : interior (range (digits 3 0)) = ∅ := by
  have hd : IsTotallyDisconnected (range (digits 3 0)) :=
    (hf.isClosedEmbedding hi).isEmbedding.isTotallyDisconnected_range.mpr inferInstance
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro x hx
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx)
  have he := hd _ hsub (convex_ball x r).isPreconnected
  have hy : x + r/2 ∈ Metric.ball x r := by
    rw [Metric.mem_ball, Real.dist_eq, show x+r/2-x = r/2 by ring,
      abs_of_pos (by positivity : 0 < r/2)]
    linarith
  have := he (Metric.mem_ball_self hr) hy
  linarith

end Fat

theorem fat (hs : ScaleSpec) : FatSpec := by
  have hf : Continuous (digits 3 0) := series_continuous hs (num 3) 0
  have hi := digits_inj hs (m := 3) (by decide) 0
  have hv := Fat.length hs
  refine ⟨?_, ?_, ?_, hv, ?_⟩
  · rw [sumset_eq hs 3]
    exact isCompact_range hf
  · rw [sumset_eq hs 3]
    exact Fat.perfect_range hf hi
  · rw [sumset_eq hs 3]
    exact Fat.empty_interior hf hi
  · have hh : (Measure.hausdorffMeasure (1 : ℝ)) (sumset 3) = (3 : ℝ≥0∞) / 32 := by
      rw [hausdorffMeasure_real, hv]
    have hn : (Measure.hausdorffMeasure ((1 : ℝ≥0) : ℝ)) (sumset 3) ≠ 0 := by
      rw [NNReal.coe_one, hh]
      exact ENNReal.div_ne_zero.mpr ⟨three_ne_zero, ENNReal.ofNat_ne_top⟩
    have ht : (Measure.hausdorffMeasure ((1 : ℝ≥0) : ℝ)) (sumset 3) ≠ ∞ := by
      rw [NNReal.coe_one, hh]
      finiteness
    simpa using dimH_of_hausdorffMeasure_ne_zero_ne_top (d := (1 : ℝ≥0)) hn ht

end FractalCandidates

end
