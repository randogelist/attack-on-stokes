import AttackOnTPC.RHTPC.Spine.AbelWeights
import AttackOnTPC.RHTPC.Spine.AbelCoefficient
import AttackOnTPC.RHTPC.Spine.RowLimit

/-! A one-sided recurrence absorbs the boundary term even for oscillating coefficients. -/
set_option autoImplicit false
noncomputable section
open Filter Topology

namespace AttackOnTPC.RHTPC

def coefficientAverage (s : ℝ) (K : ℕ) : ℝ :=
  ∑ k ∈ Finset.Icc 2 K, abelWeight s k * mainCoeff (k^3)

def FrequentSlope : Prop :=
  ∃ᶠ s : ℝ in 𝓝[>] (0:ℝ), ∀ᶠ K : ℕ in atTop,
    37/32 < (oddSeries K (2*s) - oddSeries K s) / s

private theorem average_step (s : ℝ) {k : ℕ} (hk : 2 ≤ k) :
    coefficientAverage s (k+1) =
      coefficientAverage s k + abelWeight s (k+1) * mainCoeff ((k+1)^3) := by
  have he : Finset.Icc 2 (k+1) = insert (k+1) (Finset.Icc 2 k) := by
    ext d
    simp only [Finset.mem_insert, Finset.mem_Icc]
    omega
  unfold coefficientAverage
  rw [he, Finset.sum_insert (by simp), add_comm]

/-- At each step compare the new main coefficient with the fixed initial one. -/
theorem average_lower {s : ℝ} (hs : 0 < s)
    (hq : ∀ᶠ K : ℕ in atTop, 37/32 < (oddSeries K (2*s) - oddSeries K s) / s) :
    ∀ᶠ K : ℕ in atTop, 73/64 ≤ coefficientAverage s K := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hq.and (eventually_ge_atTop (2:ℕ)))
  let C := mainCoeff (N^3)
  have bound (k : ℕ) (hk : N ≤ k) :
      37/32 ≤ coefficientAverage s k + abelTail s (k+1) * C := by
    induction k, hk using Nat.le_induction with
    | base =>
      obtain ⟨h, hn⟩ := hN N le_rfl
      unfold coefficientAverage C
      rw [abelCoefficient_sum hs hn, sub_add_cancel]
      exact h.le
    | succ k hk ih =>
      have hk2 := (hN k hk).2
      rcases le_total (mainCoeff ((k+1)^3)) C with hsmall | hlarge
      · obtain ⟨h, hl⟩ := hN (k+1) (by omega)
        have hmul := mul_le_mul_of_nonneg_left hsmall
          (abelTail_nonneg hs (show 2 ≤ k+1+1 by omega))
        change 37/32 ≤ coefficientAverage s (k+1) + abelTail s (k+1+1) * C
        unfold coefficientAverage
        rw [abelCoefficient_sum hs hl]
        linarith only [h, hmul]
      · have hmul := mul_le_mul_of_nonneg_left hlarge
          (abelWeight_nonneg hs (show 2 ≤ k+1 by omega))
        rw [average_step s hk2]
        unfold abelWeight at hmul ⊢
        linarith only [ih, hmul]
  have hlim : Tendsto (fun k => abelTail s k * C) atTop (𝓝 0) := by
    simpa only [zero_mul] using (abelTail_atTop s hs).mul_const C
  obtain ⟨M, hM⟩ := eventually_atTop.1 ((tendsto_order.1 hlim).2 (1/64) (by norm_num))
  filter_upwards [eventually_ge_atTop N, eventually_ge_atTop M] with K hn hm
  have hc : abelTail s (K+1) * C < 1 / 64 := hM (K+1) (by omega)
  linarith only [bound K hn, hc]

theorem abelPrefix_small (f : ℕ → ℝ) {δ : ℝ} (hd : 0 < δ) {a b : ℕ} (ha : 2 ≤ a) :
    ∀ᶠ s : ℝ in 𝓝[>] (0:ℝ), (∑ k ∈ Finset.Ico a b, abelWeight s k * f k) < δ := by
  have h : Tendsto (fun s => ∑ k ∈ Finset.Ico a b, abelWeight s k * f k)
      (𝓝[>] (0:ℝ)) (𝓝 (∑ _k ∈ Finset.Ico a b, (0:ℝ))) := by
    refine tendsto_finsetSum _ fun k hk => ?_
    have hk2 := ha.trans (Finset.mem_Ico.mp hk).1
    simpa only [abelWeight, sub_self, zero_mul] using
      ((abelTail_zero k hk2).sub (abelTail_zero (k+1) (by omega))).mul_const (f k)
  simp only [Finset.sum_const_zero] at h
  exact (tendsto_order.1 h).2 δ hd

theorem split_window (f : ℕ → ℝ) {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) :
    (∑ k ∈ Finset.Icc a c, f k) =
      (∑ k ∈ Finset.Ico a b, f k) + ∑ k ∈ Finset.Icc b c, f k := by
  have he : Finset.Icc a c = Finset.Ico a b ∪ Finset.Icc b c := by
    ext k
    simp only [Finset.mem_union, Finset.mem_Ico, Finset.mem_Icc]
    omega
  have hd : Disjoint (Finset.Ico a b) (Finset.Icc b c) := by
    exact Finset.disjoint_left.mpr fun k hi hj =>
      (Finset.mem_Ico.mp hi).2.not_ge (Finset.mem_Icc.mp hj).1
  rw [he, Finset.sum_union hd]

theorem abelWindows_of_slope (hf : FrequentSlope)
    (hr : Tendsto normalizedRow atTop (𝓝 0)) : AbelWindows := by
  intro N hN
  obtain ⟨M, hM⟩ := eventually_atTop.1
    (((tendsto_order.1 hr).2 (1/32) (by norm_num)).and (eventually_ge_atTop N))
  have hn := (hM M le_rfl).2
  have hm := hN.trans hn
  have hp : ∀ᶠ s : ℝ in 𝓝[>] (0:ℝ), 0 < s := self_mem_nhdsWithin
  have hc := abelPrefix_small (fun k => mainCoeff (k^3)) (by norm_num : (0:ℝ) < 1/64) (b := N) (le_refl 2)
  have he := abelPrefix_small normalizedRow (by norm_num : (0:ℝ) < 1/64) (b := M) hN
  unfold FrequentSlope at hf
  obtain ⟨s, hq, hs, hcp, hep⟩ := (hf.and_eventually (hp.and (hc.and he))).exists
  obtain ⟨K, hlarge, hK⟩ := ((average_lower hs hq).and (eventually_ge_atTop M)).exists
  refine ⟨s, K, hs, hn.trans hK, fun k hk =>
    abelWeight_nonneg hs (hN.trans (Finset.mem_Icc.mp hk).1),
    abelWeight_sum_le_one hs hN (hn.trans hK), ?_, ?_⟩
  · unfold coefficientAverage at hlarge
    rw [split_window _ hN (hn.trans hK)] at hlarge
    linarith only [hlarge, hcp]
  · have htail : (∑ k ∈ Finset.Icc M K, abelWeight s k * normalizedRow k) ≤ 1/32 := by
      calc
        _ ≤ ∑ k ∈ Finset.Icc M K, abelWeight s k * (1/32) := by
          refine Finset.sum_le_sum fun k hk => ?_
          have hmk := (Finset.mem_Icc.mp hk).1
          exact mul_le_mul_of_nonneg_left (hM k hmk).1.le (abelWeight_nonneg hs (hm.trans hmk))
        _ ≤ _ := by
          rw [← Finset.sum_mul]
          exact mul_le_of_le_one_left (by norm_num) (abelWeight_sum_le_one hs hm hK)
    rw [split_window _ hn hK]
    linarith only [htail, hep]

end AttackOnTPC.RHTPC
