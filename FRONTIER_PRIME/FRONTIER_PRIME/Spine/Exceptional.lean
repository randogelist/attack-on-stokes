import FRONTIER_PRIME.Spine.Chebotarev

/-! The second channel concerns the reciprocal of the root, never the
reciprocal of a successor. Each root is charged at most once in the series. -/
noncomputable section
namespace FrontierPrime
open scoped Classical

def recMass (r : ℕ) : ℝ := if exceptional r then 1 / (r : ℝ) else 0

def ExceptionalStatement : Prop :=
  Summable recMass ∧ ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ X : ℕ, N ≤ X →
    (∑' r : ℕ, if X < r ∧ exceptional r then 1 / (r : ℝ) else 0) ≤
      C * (Real.log (Real.log (X : ℝ)) / Real.log (X : ℝ))

theorem recMass_nonneg (r : ℕ) : 0 ≤ recMass r := by
  unfold recMass
  split <;> positivity

theorem exceptional_block (hs : SplitWeights) (hd : SplitProgressions) :
    BlockBound recMass 1 := by
  obtain ⟨A,hA,N,h⟩ := split_rows_of_progressions hs hd
  obtain ⟨K,hK,hk⟩ := price_at_cap
  obtain ⟨B,hB⟩ := large_log
  refine ⟨A * K, mul_pos hA hK, max N B, ?_⟩
  intro X hx
  obtain ⟨hn,hl⟩ := hB X ((le_max_right _ _).trans hx)
  have hx0 : (0 : ℝ) < X := Nat.cast_pos.mpr hn
  have hL : 0 < Real.log (X : ℝ) := by linarith
  let I := (Finset.Icc 2 (topM X)).filter fun m => 2 ∣ m
  have hc : (((Finset.Ioc X (2*X)).filter exceptional).card : ℝ) ≤
      ∑ m ∈ I, ((splitRow X m).card : ℝ) := by
    rw [← Nat.cast_sum]
    exact Nat.cast_le.mpr (exceptional_card_le X)
  have hc' : (((Finset.Ioc X (2*X)).filter exceptional).card : ℝ) ≤
      A * unitCost 2 X * (K * Real.log (Real.log (X : ℝ))) := by
    apply hc.trans
    calc
      _ ≤ ∑ m ∈ I, A * unitCost 2 X * price m := by
        refine Finset.sum_le_sum ?_
        intro m hm
        obtain ⟨hI,he⟩ := Finset.mem_filter.mp hm
        obtain ⟨hm1,hm2⟩ := Finset.mem_Icc.mp hI
        rw [mul_assoc]
        exact h X ((le_max_left _ _).trans hx) hl m ⟨hm1,hm2,he⟩
      _ ≤ _ := by
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left ((sum_even hn hl).trans (hk X hn hl))
          (mul_nonneg hA.le (unitCost_nonneg hl _))
  refine (window_le exceptional (fun i => 1 / (i : ℝ)) X (1 / (X : ℝ)) ?_).trans ?_
  · intro i hi _
    have hxi : (X : ℝ) ≤ i := by exact_mod_cast (Finset.mem_Ioc.mp hi).1.le
    exact div_le_div_of_nonneg_left zero_le_one hx0 hxi
  · refine (mul_le_mul_of_nonneg_right hc' (by positivity : 0 ≤ 1 / (X : ℝ))).trans_eq ?_
    unfold unitCost rate
    field_simp <;> ring

theorem exceptional_of_progressions (hs : SplitWeights) (hd : SplitProgressions) :
    ExceptionalStatement := by
  obtain ⟨hsum,C,hC,N,h⟩ :=
    tail_of_block recMass recMass_nonneg 1 (Or.inl rfl) (exceptional_block hs hd)
  refine ⟨hsum,C,hC,N,?_⟩
  intro X hx
  have heq : (fun r : ℕ => if X < r ∧ exceptional r then 1 / (r : ℝ) else 0) =
      fun r : ℕ => if X < r then recMass r else 0 := by
    funext r
    by_cases hxr : X < r <;> simp [hxr, recMass]
  rw [heq]
  simpa only [profile, pow_one] using h X hx

end FrontierPrime
end
