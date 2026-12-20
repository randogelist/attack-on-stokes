import ForwardTPC.RemainderGap.Spine.Euler
import ForwardTPC.RemainderGap.Spine.Transfer

/-!
# One-sided estimates for the forward implication

The boundary term in finite Abel summation receives the same upper bound as the final window.
-/

set_option autoImplicit false
noncomputable section
open Filter Topology

namespace AttackOnTPC.RHTPC

/-- No fixed positive barrier below the twin series bounds all late
cube coefficients. This step uses no prime progression estimate. -/
theorem cofinal_coeff_above {a : ℝ} (ha : 0 ≤ a) (hlt : a < twinSeries)
    (N : ℕ) : ∃ k : ℕ, N ≤ k ∧ a < mainCoeff (k^3) := by
  obtain ⟨b,hab,hb⟩ := exists_between hlt
  let M := max N 2
  have hm : 2 ≤ M := le_max_right _ _
  have hp : ∀ᶠ s : ℝ in 𝓝[>] (0:ℝ), 0 < s := self_mem_nhdsWithin
  have hpref := abelPrefix_small (fun k => mainCoeff (k^3))
    (sub_pos.mpr hab) (b := M) (le_refl 2)
  obtain ⟨s,hq,hs,hsum⟩ := ((gap_slope hb).and_eventually (hp.and hpref)).exists
  obtain ⟨K,hsl,hK⟩ := (hq.and (eventually_ge_atTop M)).exists
  by_contra hn
  have cap (k : ℕ) (hk : M ≤ k) : mainCoeff (k^3) ≤ a := by
    exact le_of_not_gt fun h => hn ⟨k,(le_max_left N 2).trans hk,h⟩
  have hwindow : (∑ k ∈ Finset.Icc M K, abelWeight s k * mainCoeff (k^3)) ≤
      (abelTail s M - abelTail s (K+1)) * a := by
    rw [← abelWeight_sum (s := s) hm hK, Finset.sum_mul]
    refine Finset.sum_le_sum fun k hk => ?_
    have hl := (Finset.mem_Icc.mp hk).1
    exact mul_le_mul_of_nonneg_left (cap k hl) (abelWeight_nonneg hs (hm.trans hl))
  have hend := mul_le_mul_of_nonneg_left (cap K hK)
    (abelTail_nonneg hs (show 2 ≤ K+1 by omega))
  have hstart := mul_le_mul_of_nonneg_right (abelTail_le_one hs hm) ha
  have hid := abelCoefficient_sum hs (hm.trans hK)
  rw [split_window _ hm hK] at hid
  linarith only [hsum,hwindow,hend,hstart,hid,hsl]

/-- An upper bound only. The threshold for X may depend on the initial cube k³. -/
def UpperMobiusTail : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ K : ℕ, ∀ k : ℕ, K ≤ k →
    ∀ᶠ X : ℕ in atTop,
      (∑ d ∈ smallModuli X \ smallModuli (k^3),
        mob d * Real.log d / (Nat.totient d : ℝ)) ≤ ε

theorem coeff_tail_difference {Y X : ℕ} (h : Y ≤ X) :
    (∑ d ∈ smallModuli X \ smallModuli Y,
      mob d * Real.log d / (Nat.totient d : ℝ)) = mainCoeff Y - mainCoeff X := by
  have hs : smallModuli Y ⊆ smallModuli X := by
    intro d hd
    simp only [smallModuli, Finset.mem_filter, Finset.mem_Icc] at hd ⊢
    exact ⟨⟨hd.1.1,by omega⟩,by omega,hd.2.2⟩
  have he := Finset.sum_sdiff hs (f := fun d : ℕ =>
    mob d * Real.log d / (Nat.totient d : ℝ))
  unfold mainCoeff
  linarith only [he]

/-- Convergence gives the required tail estimate without identifying the limit. -/
theorem upperMobiusTail_of_convergence {L : ℝ} (h : Tendsto mainCoeff atTop (𝓝 L)) :
    UpperMobiusTail := by
  intro ε he
  obtain ⟨K,hK⟩ := eventually_atTop.1
    ((tendsto_order.1 h).2 (L + ε/2) (lt_add_of_pos_right _ (half_pos he)))
  refine ⟨max K 1,?_⟩
  intro k hk
  obtain ⟨hkK,hk1⟩ := max_le_iff.mp hk
  have hc : k ≤ k^3 := by
    simpa only [pow_one] using (pow_le_pow_right₀ hk1 (by decide : 1 ≤ (3:ℕ)))
  filter_upwards [eventually_ge_atTop (k^3),
    (tendsto_order.1 h).1 (L - ε/2) (sub_lt_self _ (half_pos he))] with X hX hl
  rw [coeff_tail_difference hX]
  linarith only [hl,hK _ (hkK.trans hc)]

theorem coeff_lower_of_tail (ht : UpperMobiusTail) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, twinSeries - ε ≤ mainCoeff X := by
  obtain ⟨K,hK⟩ := ht (ε/2) (half_pos he)
  have hpos : (0 : ℝ) < twinSeries := by linarith only [twinSeries_lower]
  have ha : max 0 (twinSeries - ε/2) < twinSeries :=
    max_lt_iff.mpr ⟨hpos,sub_lt_self _ (half_pos he)⟩
  obtain ⟨k,hk,hc⟩ := cofinal_coeff_above (le_max_left _ _) ha K
  have hl : twinSeries - ε/2 < mainCoeff (k^3) := (le_max_right _ _).trans_lt hc
  filter_upwards [hK k hk, eventually_ge_atTop (k^3)] with X hb hX
  rw [coeff_tail_difference hX] at hb
  linarith only [hl,hb]

/-- Only the upper side of the signed progression error is required. -/
def SignedRowUpper : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ X : ℕ in atTop, signedRowError X ≤ ε * (X : ℝ)

theorem signedRowUpper_of_mean (h : MeanAP) : SignedRowUpper := by
  intro ε he
  filter_upwards [bv_small h ε he] with X heX
  have hdisc := (abs_le.mp ((smallMain_discrepancy X).trans heX)).1
  linarith only [smallMain_eq_sub_signed X,hdisc]

theorem smallExcess_of_one_sided (ht : UpperMobiusTail) (hr : SignedRowUpper)
    (hg : RemainderGap) : CofinalSmallExcess := by
  obtain ⟨δ,hd,hcut⟩ := remainderGap_iff_saving.mp hg
  have he : 0 < δ/3 := by positivity
  obtain ⟨M,hM⟩ := eventually_atTop.1 ((coeff_lower_of_tail ht he).and (hr _ he))
  refine ⟨δ/3,he,?_⟩
  intro N
  obtain ⟨X,hX,hb⟩ := hcut (max N M)
  obtain ⟨hN,hm⟩ := max_le_iff.mp hX
  obtain ⟨hc,hs⟩ := hM X hm
  refine ⟨X,hN,?_⟩
  have hl := mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg (α := ℝ) X)
  linarith only [hb,hl,hs,smallMain_eq_sub_signed X]

end AttackOnTPC.RHTPC
end
