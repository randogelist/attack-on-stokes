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

end AttackOnTPC.RHTPC
