import Spine.SampledExcess
import Spine.ExcessApprox
import Spine.MatrixDensity

/-! Each certificate has finite rational data and a strict inequality
between two explicit finite expressions. The universal claim is open. -/

namespace SteklovOdd

open Set

def FiniteExcessBound : Prop :=
  ∀ r : ℚ, (r : ℝ) ∈ Ioo (0 : ℝ) 1 → ∀ N : ℕ, 2 ≤ N → ∀ u : Fin N → ℚ,
    finiteRatVec N u 0 = 1 → ∀ ε : ℚ, 0 < ε →
    ∃ (d q : ℚ) (n M : ℕ) (b : Fin M → ℚ), 0 ≤ q ∧ 0 < n ∧
      0 < matrixEnergy (fun i => (b i : ℝ)) ∧
      sampledExcess (finiteRatVec N u) N r d q n <
        matrixRatio r (fun i => (b i : ℝ)) * halfCost (finiteRatVec N u) N + ε

theorem FiniteExcessBound.countable (h : FiniteExcessBound) : CountableExcessBound := by
  intro r hr N hn u hu _ ε hε
  obtain ⟨d, q, n, M, b, hq, hp, _, hs⟩ := h r hr N hn u hu ε hε
  have hb := (matrixRatio_le_matrixProfile hr (fun i => (b i : ℝ))).trans
    (matrixProfile_le_recip M hr)
  exact ⟨d, q, hq, ((sampledExcess_bounds _ _ _ _ _ hp).1.trans hs.le).trans
    (add_le_add (mul_le_mul_of_nonneg_right hb (halfCost_nonneg _ _)) le_rfl)⟩

theorem exists_matrix_budget {t E δ : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) (he : 0 ≤ E)
    (hd : 0 < δ) :
    ∃ (M : ℕ) (b : Fin M → ℚ), 0 < matrixEnergy (fun i => (b i : ℝ)) ∧
      oddCosRecip t * E < matrixRatio t (fun i => (b i : ℝ)) * E + δ := by
  have hp := add_pos_of_nonneg_of_pos he one_pos
  obtain ⟨M, b, hb⟩ := exists_rational_ratio ht
    (max_lt (oddCosRecip_bounds ht).1 (sub_lt_self _ (div_pos hd hp)))
  let z := fun i => (b i : ℝ)
  obtain ⟨hz, hq⟩ := max_lt_iff.mp hb
  have hE : 0 ≤ matrixEnergy z :=
    mul_nonneg Real.pi_pos.le (Finset.sum_nonneg fun i _ =>
      mul_nonneg (add_nonneg (mul_nonneg zero_le_two (Nat.cast_nonneg _)) zero_le_one)
        (sq_nonneg _))
  refine ⟨M, b, hE.lt_of_ne ?_, ?_⟩
  · intro hn
    change 0 < matrixRatio t z at hz
    rw [matrixRatio, ← hn, div_zero] at hz
    exact (lt_irrefl _) hz
  · have hs : oddCosRecip t - matrixRatio t z < δ / (E+1) := by
      exact sub_lt_comm.mp hq
    have hu := (lt_div_iff₀ hp).mp hs
    have hl := (matrixRatio_le_matrixProfile ht z).trans (matrixProfile_le_recip M ht)
    change oddCosRecip t * E < matrixRatio t z * E + δ
    linarith only [hu, hl]

theorem exists_finite_excess {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) (v : ℕ → ℝ) (N : ℕ)
    (h : ∀ η : ℚ, 0 < η → ∃ d q : ℚ, 0 ≤ q ∧
      excessCost (halfSeries v N) r d q ≤ oddCosRecip r * halfCost v N + η)
    (ε : ℚ) (hε : 0 < ε) :
    ∃ (d q : ℚ) (n M : ℕ) (b : Fin M → ℚ), 0 ≤ q ∧ 0 < n ∧
      0 < matrixEnergy (fun i => (b i : ℝ)) ∧
      sampledExcess v N r d q n <
        matrixRatio r (fun i => (b i : ℝ)) * halfCost v N + ε := by
  have hp : 0 < (ε : ℝ) := Rat.cast_pos.mpr hε
  have hd : 0 < (ε : ℝ)/3 := by linarith only [hp]
  obtain ⟨η, hη, hη'⟩ := exists_rat_btwn hd
  obtain ⟨d, q, hq, he⟩ := h η (Rat.cast_pos.mp hη)
  obtain ⟨n, hpos, hs⟩ := exists_sampledExcess v N r d q hd
  obtain ⟨M, b, hb, hm⟩ := exists_matrix_budget hr (halfCost_nonneg v N) hd
  refine ⟨d, q, n, M, b, hq, hpos, hb, ?_⟩
  linarith only [he, hs, hm, hη']

theorem finiteExcess_of_screened {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) (v : ℕ → ℝ) (N : ℕ)
    (hs : ¬ UnresolvedTrace r v N) (ε : ℚ) (hε : 0 < ε) :
    ∃ (d q : ℚ) (n M : ℕ) (b : Fin M → ℚ), 0 ≤ q ∧ 0 < n ∧
      0 < matrixEnergy (fun i => (b i : ℝ)) ∧
      sampledExcess v N r d q n <
        matrixRatio r (fun i => (b i : ℝ)) * halfCost v N + ε := by
  obtain ⟨d, q, hq, he⟩ := excess_of_screened hr v N hs
  exact exists_finite_excess hr v N (excess_approx v N hq he) ε hε

theorem CountableExcessBound.finite (h : CountableExcessBound) : FiniteExcessBound := by
  intro r hr N hn u hu ε hε
  exact exists_finite_excess hr _ _ (h.all hr hn u hu) ε hε

theorem finiteExcess_iff_countable : FiniteExcessBound ↔ CountableExcessBound :=
  ⟨FiniteExcessBound.countable, CountableExcessBound.finite⟩

end SteklovOdd
