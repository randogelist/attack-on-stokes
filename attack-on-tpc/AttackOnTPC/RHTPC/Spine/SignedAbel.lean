import AttackOnTPC.RHTPC.Spine.EventualSlope

/-!
# One-sided progression test on finite partial sums

At arbitrarily small shifts only arbitrarily late upper bounds are
required. Neither absolute distribution in progressions nor convergence
of a series of row errors is part of this test.
-/
set_option autoImplicit false
noncomputable section
open Filter Topology

namespace AttackOnTPC.RHTPC

def SignedAbelTest : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∃ᶠ s : ℝ in 𝓝[>] (0:ℝ), ∃ᶠ K : ℕ in atTop,
    (∑ k ∈ Finset.Icc 2 K, abelWeight s k * normalizedRow k) ≤ 1/16 - δ

theorem abelWindows_of_signed (hr : SignedAbelTest) : AbelWindows := by
  obtain ⟨δ, hd, he⟩ := hr
  intro N hN
  have hp : ∀ᶠ s : ℝ in 𝓝[>] (0:ℝ), 0 < s := self_mem_nhdsWithin
  have hc := abelPrefix_small (fun k => mainCoeff (k^3)) (by norm_num : (0:ℝ) < 1/64)
    (b := N) (le_refl 2)
  have hn := abelPrefix_small (fun k => -normalizedRow k) hd (b := N) (le_refl 2)
  obtain ⟨s,hrow,hs,hq,hcp,hnp⟩ :=
    (he.and_eventually (hp.and (eventualSlope.and (hc.and hn)))).exists
  obtain ⟨K,herr,hlarge,hK⟩ :=
    (hrow.and_eventually ((average_lower hs hq).and (eventually_ge_atTop N))).exists
  refine ⟨s,K,hs,hK,fun k hk =>
    abelWeight_nonneg hs (hN.trans (Finset.mem_Icc.mp hk).1),
    abelWeight_sum_le_one hs hN hK, ?_, ?_⟩
  · unfold coefficientAverage at hlarge
    rw [split_window _ hN hK] at hlarge
    linarith only [hlarge,hcp]
  · simp only [mul_neg, Finset.sum_neg_distrib] at hnp
    rw [split_window _ hN hK] at herr
    linarith only [herr,hnp]

theorem signedAbelTest_of_upper {η : ℝ} (h0 : 0 ≤ η) (h1 : η < 1 / 16)
    (hu : ∀ᶠ k : ℕ in atTop, normalizedRow k ≤ η) : SignedAbelTest := by
  let δ := (1/16 - η) / 2
  have hd : 0 < δ := by unfold δ; linarith
  obtain ⟨M,hM⟩ := eventually_atTop.1 (hu.and (eventually_ge_atTop (2:ℕ)))
  have hm := (hM M le_rfl).2
  have hp : ∀ᶠ s : ℝ in 𝓝[>] (0:ℝ), 0 < s := self_mem_nhdsWithin
  have he := abelPrefix_small normalizedRow hd (b := M) (le_refl 2)
  refine ⟨δ,hd,Eventually.frequently ?_⟩
  filter_upwards [hp,he] with s hs hpre
  refine Eventually.frequently ?_
  filter_upwards [eventually_ge_atTop M] with K hK
  have htail : (∑ k ∈ Finset.Icc M K, abelWeight s k * normalizedRow k) ≤ η := by
    calc
      _ ≤ ∑ k ∈ Finset.Icc M K, abelWeight s k * η := by
        refine Finset.sum_le_sum fun k hk => ?_
        have hmk := (Finset.mem_Icc.mp hk).1
        exact mul_le_mul_of_nonneg_left (hM k hmk).1 (abelWeight_nonneg hs (hm.trans hmk))
      _ ≤ _ := by
        rw [← Finset.sum_mul]
        exact mul_le_of_le_one_left h0 (abelWeight_sum_le_one hs hm hK)
  rw [split_window _ hm hK]
  unfold δ at hpre ⊢
  linarith only [htail,hpre]

theorem signedAbelTest_of_cubeBV (hb : CubeBV) : SignedAbelTest :=
  signedAbelTest_of_upper (by norm_num : (0:ℝ) ≤ 1/32) (by norm_num)
    (((tendsto_order.1 (normalizedRow_tendsto hb)).2 (1/32) (by norm_num)).mono
      fun _ h => h.le)

end AttackOnTPC.RHTPC
