import Spine.PairAll
import Spine.ShortMass
import Spine.TracePerturb
import Spine.TailWindow

/-! A remaining instance must use a frequency at least three. Its
remainder must also cross both explicit norm and energy cutoffs. The
tests here use only finite data, independently of the exact profile. -/

namespace SteklovOdd

open Set

def CoreTrace (t : ℝ) (v : ℕ → ℝ) (N : ℕ) : Prop :=
  (∃ i ∈ Finset.range N, 2 ≤ i ∧ v i ≠ 0) ∧
  1 < 48 * (N : ℝ)^3 * t ∧
  ¬ SmallPerturbation t v N ∧
  (firstCoupling t)^2 * halfCost (afterModes v 1) N <
    3 * (1 - cosineFraction t) * halfNormSq (afterModes v 1) N ∧
  (cosineFraction t + 2 * perturbScale t) * halfCost v N < halfNormSq v N ∧
  (cosineFraction t + 2 * perturbScale t) * halfCost v N <
    halfEnvelope v N ^ 2 * (Real.pi*t)

theorem no_higher_excess {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1)
    (v : ℕ → ℝ) {N : ℕ} (hn : 2 ≤ N)
    (h : ¬ ∃ i ∈ Finset.range N, 2 ≤ i ∧ v i ≠ 0) :
    ∃ d q : ℝ, 0 ≤ q ∧ excessCost (halfSeries v N) t d q ≤ oddCosRecip t * halfCost v N := by
  have hr (i : ℕ) (hi : i ∈ Finset.range N) : afterModes v 2 i = 0 := by
    by_cases hlt : i < 2
    · exact if_pos hlt
    rw [afterModes, if_neg hlt]
    by_contra hv
    exact h ⟨i, hi, le_of_not_gt hlt, hv⟩
  have hg (x : ℝ) : halfSeries (afterModes v 2) N x = 0 :=
    by
      unfold halfSeries
      refine Finset.sum_eq_zero ?_
      intro i hi
      simp only [hr i hi, zero_mul]
  have hc : halfCost (afterModes v 2) N = 0 := by
    unfold halfCost
    refine mul_eq_zero.mpr (Or.inr ?_)
    refine Finset.sum_eq_zero ?_
    intro i hi
    simp [hr i hi]
  have he : halfSeries v N = halfSeries v 2 := by
    funext x
    rw [halfSeries_blocks v hn, hg, add_zero]
  rw [he, halfCost_blocks v hn, hc, add_zero]
  exact pair_excess_all ht v

theorem coreTrace_of_obstruction {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) (v : ℕ → ℝ)
    {N : ℕ} (hn : 2 ≤ N)
    (h : ¬ ∃ d q : ℝ, 0 ≤ q ∧
      excessCost (halfSeries v N) t d q ≤ oddCosRecip t * halfCost v N) :
    CoreTrace t v N := by
  have hn' : 1 ≤ N := by omega
  have hg : ¬ LightRemainder t v N := by
    intro hs
    exact h ⟨0, lightRemainder_excess ht v hn' hs⟩
  have hu : UnresolvedTrace t v N := by
    by_contra he
    exact h (excess_of_screened ht v N he)
  have hc : cosineFraction t + 2 * perturbScale t ≤ oddCosRecip t := by
    unfold perturbScale
    linarith only [cosineFraction_gain ht]
  have hb := mul_le_mul_of_nonneg_right hc (halfCost_nonneg v N)
  refine ⟨?_, ?_, ?_, ?_, hb.trans_lt hu.1, hb.trans_lt hu.2.1⟩
  · by_contra hh
    exact h (no_higher_excess ht v hn hh)
  · apply lt_of_not_ge
    intro hs
    exact h ⟨0, _, sq_nonneg _, short_excess ht v hn' hs⟩
  · intro hs
    exact h ⟨0, perturb_excess ht v hn' hs⟩
  · unfold LightRemainder tailAllowance at hg
    rw [div_mul_eq_mul_div, not_le, div_lt_iff₀ (sub_pos.mpr (cosineFraction_bounds ht).2)] at hg
    have hg' := mul_le_mul_of_nonneg_right (cosineFraction_gain ht)
      (halfCost_nonneg (afterModes v 1) N)
    linarith only [hg, hg']

def FiniteCoreBound : Prop :=
  ∀ r : ℚ, (r : ℝ) ∈ Ioo (0 : ℝ) 1 → ∀ N : ℕ, 3 ≤ N → ∀ u : Fin N → ℚ,
    finiteRatVec N u 0 = 1 → CoreTrace r (finiteRatVec N u) N → ∀ ε : ℚ, 0 < ε →
    ∃ (d q : ℚ) (n M : ℕ) (b : Fin M → ℚ), 0 ≤ q ∧ 0 < n ∧
      0 < matrixEnergy (fun i => (b i : ℝ)) ∧
      sampledExcess (finiteRatVec N u) N r d q n <
        matrixRatio r (fun i => (b i : ℝ)) * halfCost (finiteRatVec N u) N + ε

theorem FiniteCoreBound.full (h : FiniteCoreBound) : FiniteExcessBound := by
  intro r hr N hn u hu ε hε
  by_cases hc : CoreTrace r (finiteRatVec N u) N
  · obtain ⟨i,hi,hle,_⟩ := hc.1
    have := Finset.mem_range.mp hi
    exact h r hr N (by omega) u hu hc ε hε
  have he : ∃ d q : ℝ, 0 ≤ q ∧
      excessCost (halfSeries (finiteRatVec N u) N) r d q ≤
        oddCosRecip r * halfCost (finiteRatVec N u) N := by
    by_contra hb
    exact hc (coreTrace_of_obstruction hr _ hn hb)
  obtain ⟨d,q,hq,hd⟩ := he
  exact exists_finite_excess hr _ _ (excess_approx _ _ hq hd) ε hε

theorem finiteExcess_iff_core : FiniteExcessBound ↔ FiniteCoreBound :=
  ⟨fun h r hr N hn u hu _ => h r hr N (by omega) u hu, FiniteCoreBound.full⟩

end SteklovOdd
