import CollatzFastShell.Spine.Tree
import CollatzFastShell.Spine.Lift

namespace CollatzFastShell
noncomputable section
set_option autoImplicit false

theorem basic (N : ℕ) (hN : 2 ≤ N) :
    1 ≤ (starts N).card ∧ (∀ n ∈ starts N, N ≤ 2*n ∧ n < N ∧ Safe N n) ∧
    work N + 5 ≤ 6*(starts N).card := by
  by_cases hs : N ≤ 16
  · have eq : (starts N).card = 1 := by rw [starts, if_pos hs, Finset.card_singleton]
    refine ⟨eq.ge, (small_shell hN hs).2, ?_⟩
    rw [work, if_pos hs, eq] <;> decide
  obtain ⟨hc,ok,cost⟩ := large_batch unitMass (N := N) (lt_of_not_ge hs)
  change (1 : ℝ) ≤ ((starts N).card : ℝ) at hc
  exact ⟨by exact_mod_cast hc, ok, cost⟩

theorem basic_strict (N : ℕ) (hN : 2 ≤ N) :
    1 ≤ (strictStarts N).card ∧
    ∀ n ∈ strictStarts N, N ≤ 2*n ∧ n < N ∧ Strict n := by
  by_cases h : N = 2
  · subst N
    rw [strictStarts, if_pos rfl]
    refine ⟨by simp, ?_⟩
    intro n hn
    obtain rfl := Finset.mem_singleton.mp hn
    exact ⟨by decide, by decide, lift_one⟩
  let M := (N+1)/2
  have hm : 2 ≤ M := by dsimp [M]; omega
  have hlo : N ≤ 2*M := by dsimp [M]; omega
  have hhi : 2*M ≤ N+1 := by dsimp [M]; omega
  have e : strictStarts N = (starts M).map twice := by
    rw [strictStarts, if_neg h]
  rw [e, Finset.card_map]
  obtain ⟨hc,ok,_⟩ := basic M hm
  refine ⟨hc, ?_⟩
  intro n hn
  obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hn
  obtain ⟨a,b,c⟩ := ok x hx
  change N ≤ 2*(2*x) ∧ 2*x < N ∧ Strict (2*x)
  exact ⟨by omega, by omega, lift_strict a c⟩

theorem bx41 (data : MassData) (N : ℕ) (hN : 2 ≤ N) :
    ShellSpec N (starts N) := by
  by_cases hs : N ≤ 16
  · exact small_shell hN hs
  · exact large_shell data (lt_of_not_ge hs)

/-- Decimal bounds are consequences of the exact rate, with no numerical
    rounding in the definition of a first hit. -/
theorem decimal_rates : 1 / Λ ≤ (158/100 : ℝ) ∧ rate ≤ (552/100 : ℝ) := by
  have h := Real.log_le_log (by positivity : (0 : ℝ) < 3^200)
    (show (3 : ℝ)^200 ≤ 2^317 by norm_num)
  simp only [Real.log_pow, Nat.cast_ofNat] at h
  have hl : (6931/10000 : ℝ) ≤ Real.log 2 := by
    linarith only [Real.log_two_gt_d9]
  have floorΛ : (915/1000 : ℝ) * (6931/10000) ≤ Λ := by
    unfold Λ
    linarith only [hl, h]
  constructor
  · rw [div_le_iff₀ lambda_pos]
    linarith only [floorΛ]
  · rw [rate, div_le_iff₀ lambda_pos]
    linarith only [floorΛ]

theorem clocks_decimal {n t : ℕ} (hn : 0 < n) (h : Clocks n t) :
    (odds n t : ℝ) ≤ (158/100 : ℝ) * Real.log n ∧
    (t : ℝ) ≤ (552/100 : ℝ) * Real.log n ∧
    ∀ b : ℝ, 1 ≤ b → b ≤ n → ∃ i : ℕ, i ≤ t ∧ (walk n i : ℝ) ≤ b ∧
      (i : ℝ) ≤ (552/100 : ℝ) * Real.log ((n : ℝ)/b) + 31 := by
  have hl := Real.log_nonneg (show (1:ℝ) ≤ n by exact_mod_cast (show 1 ≤ n by omega))
  refine ⟨?_, h.2.1.trans (mul_le_mul_of_nonneg_right decimal_rates.2 hl), ?_⟩
  · have e := mul_le_mul_of_nonneg_right decimal_rates.1 hl
    rw [div_mul_eq_mul_div, one_mul] at e
    exact h.1.trans e
  · intro b hb hbn
    obtain ⟨i,hi,hu,ht⟩ := h.2.2.2 b hb hbn
    have hb' : 0 < b := lt_of_lt_of_le zero_lt_one hb
    have hlb := Real.log_nonneg ((one_le_div₀ hb').mpr hbn)
    exact ⟨i,hi,hu,ht.trans (add_le_add
      (mul_le_mul_of_nonneg_right decimal_rates.2 hlb) le_rfl)⟩

end
end CollatzFastShell
