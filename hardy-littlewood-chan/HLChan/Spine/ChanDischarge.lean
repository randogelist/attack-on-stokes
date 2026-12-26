import HLChan.Spine.ChanUniform

/-!
Chan's ordered mean square reduces in both directions to WX01 alone.
The approximation and overlap bounds below are independent of WX01.
-/

set_option autoImplicit false
noncomputable section

open Filter MasterPackage.ChallengerDefinitions
open scoped Classical

namespace MasterPackage.HardyLittlewood.ChanEndpoints

/-- Count all k-subsets, retaining the exact factorial in the definition.
The constant may depend on k but the threshold cannot depend on B. -/
private theorem ordered_control {f : Finset ℕ → ℕ → ℝ}
    (h : ∀ k : ℕ, 2 ≤ k → ∀ ε : ℝ, 0 < ε →
      ∃ D : ℝ, 0 < D ∧ ∀ᶠ x : ℕ in atTop,
        ∀ s : Finset ℕ, s ⊆ Finset.range x → s.card = k →
          f s x ≤ D * (x : ℝ) ^ (1 + ε)) :
    Controlled (ordered f) := by
  intro k hk ε he
  obtain ⟨D, hD, hpoint⟩ := h k hk ε he
  have hf : 0 < (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
  refine ⟨(k.factorial : ℝ) * D, mul_pos hf hD, ?_⟩
  filter_upwards [hpoint] with x hx
  intro B _ hB
  let T := (Finset.range B).powersetCard k
  have hc : T.card ≤ B ^ k := by
    unfold T
    rw [Finset.card_powersetCard, Finset.card_range]
    exact Nat.choose_le_pow B k
  have hc' : (T.card : ℝ) ≤ (B : ℝ) ^ k := by exact_mod_cast hc
  have hs : (∑ s ∈ T, f s x) ≤ (B : ℝ) ^ k * (D * (x : ℝ) ^ (1 + ε)) := by
    calc
      _ ≤ ∑ _s ∈ T, D * (x : ℝ) ^ (1 + ε) := by
        refine Finset.sum_le_sum ?_
        intro s hm
        obtain ⟨hsub, hcard⟩ := Finset.mem_powersetCard.mp hm
        exact hx s (hsub.trans (Finset.range_mono hB)) hcard
      _ ≤ _ := by
        rw [Finset.sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right hc' (by positivity)
  unfold ordered
  exact (mul_le_mul_of_nonneg_left hs hf.le).trans_eq (by ring)

theorem approximation_unconditional : ApproximationBound := by
  refine ordered_control (f := squareDefect) ?_
  intro k hk ε he
  refine ⟨36, by norm_num, ?_⟩
  filter_upwards [uniform_bounds k hk ε he] with x hx
  exact fun s hs hc => (hx s hs hc).1

theorem overlap_unconditional : OverlapBound := by
  refine ordered_control (f := absOverlap) ?_
  intro k hk ε he
  have hk0 : 0 < k := by omega
  refine ⟨49 * (k : ℝ) ^ 2, by positivity, ?_⟩
  filter_upwards [uniform_bounds k hk ε he] with x hx
  exact fun s hs hc => (hx s hs hc).2

/-- The outstanding estimate is the signed upper bound on disjoint translates. -/
theorem CX_CHAN_MS_IFF_WX01 : CX_CHAN_MS ↔ WX01 :=
  cx_chan_ms_iff_wx01 approximation_unconditional overlap_unconditional

theorem HARDY_LITTLEWOOD_OF_WX01 (hw : WX01) :
    ShiftPattern.HardyLittlewoodFixedShiftConjecture ∧ PrimeTupleAsymptotic :=
  fixed_shift_of_disjoint approximation_unconditional overlap_unconditional hw

#print axioms approximation_unconditional
#print axioms overlap_unconditional
#print axioms CX_CHAN_MS_IFF_WX01
#print axioms HARDY_LITTLEWOOD_OF_WX01

end MasterPackage.HardyLittlewood.ChanEndpoints
