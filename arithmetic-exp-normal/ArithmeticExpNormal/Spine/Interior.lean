import ArithmeticExpNormal.Spine.Normal

/-! BX10. Isolate the finite counting input from boundary handling and limits. -/
namespace ArithmeticExpNormal.Normal
open Finset Filter Topology
set_option autoImplicit false

noncomputable def aligned (s : ℤ) {m : ℕ} (w : Fin m → Fin 2) (k r i : ℕ) : ℝ :=
  if i % 8 = r then errorAt s w (8*start k+i) else 0

/-- Finite consequence of (12) for the union of byte cylinders giving one
binary word at one alignment. The estimate concerns starts wholly inside
one stage, with an arbitrary prefix cut. The implied constant may depend
on the phase and the word. The exponent e absorbs the logarithmic loss. -/
def InteriorEstimate : Prop :=
  ∀ (s : ℤ) (m : ℕ), 0 < m → ∀ w : Fin m → Fin 2,
    ∃ (C : ℝ) (e : ℕ), 0 ≤ C ∧ ∀ k L : ℕ, 0 < k → 0 < L →
      L + m ≤ 8*3^k → ∀ r ∈ range 8,
        |∑ i ∈ range L, aligned s w k r i| ≤ C * ((k : ℝ)^e * (Real.sqrt 3)^k)

private theorem aligned_le (s : ℤ) {m : ℕ} (w : Fin m → Fin 2) (k r i : ℕ) :
    |aligned s w k r i| ≤ 1 := by
  have hp : (1/2 : ℝ)^m ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hz : (0 : ℝ) ≤ (1/2 : ℝ)^m := by positivity
  unfold aligned errorAt hit
  split_ifs <;> rw [abs_le] <;> constructor <;> linarith

private theorem segment (s : ℤ) {m : ℕ} (w : Fin m → Fin 2) (k r a L : ℕ) :
    |∑ i ∈ range L, aligned s w k r (a+i)| ≤ (L : ℝ) := by
  calc
    _ ≤ ∑ i ∈ range L, |aligned s w k r (a+i)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i ∈ range L, (1 : ℝ) := Finset.sum_le_sum fun i _ => aligned_le s w k r (a+i)
    _ = _ := by simp

private theorem absorb (e : ℕ) :
    ∃ K : ℕ, ∀ k ≥ K, (k : ℝ)^e * (Real.sqrt 3)^k ≤ (2 : ℝ)^k := by
  have hr : Real.sqrt 3 / 2 < 1 := by
    have hs := Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
    nlinarith
  have h := tendsto_pow_const_mul_const_pow_of_lt_one e (by positivity) hr
  obtain ⟨K,hK⟩ := eventually_atTop.1 (h.eventually
    (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num)))
  refine ⟨K, fun k hk => ?_⟩
  have hlt : (k : ℝ)^e * (Real.sqrt 3 / 2)^k < 1 := hK k hk
  rw [div_pow, ← mul_div_assoc, div_lt_iff₀ (by positivity), one_mul] at hlt
  exact hlt.le

/-- Up to m starts at the end of a stage are allowed to cross its
boundary. All small stages, including stage zero, use the trivial bound. -/
theorem stages (h : InteriorEstimate) : Inputs := by
  intro s m hm w
  obtain ⟨C,e,hC,hw⟩ := h s m hm w
  obtain ⟨K,hK⟩ := absorb e
  let B : ℝ := 8 * (3 : ℝ)^K
  have hB : 0 ≤ B := by unfold B; positivity
  refine ⟨C + (m : ℝ) + B, by positivity, ?_⟩
  intro k L hL r hr
  change |∑ i ∈ range L, aligned s w k r i| ≤ (C + (m : ℝ) + B) * 2^k
  have htwo : (1 : ℝ) ≤ 2^k := one_le_pow₀ (by norm_num)
  by_cases hk : k ≤ K
  · have hsize : L ≤ 8*3^K := hL.trans
      (Nat.mul_le_mul_left 8 (Nat.pow_le_pow_right (by decide : 0 < 3) hk))
    have hsize' : (L : ℝ) ≤ B := by unfold B; exact_mod_cast hsize
    have hfull : |∑ i ∈ range L, aligned s w k r i| ≤ (L : ℝ) := by
      simpa only [zero_add] using segment s w k r 0 L
    exact (hfull.trans hsize').trans
      ((show B ≤ C + (m : ℝ) + B by linarith).trans
        (le_mul_of_one_le_right (by positivity) htwo))
  let J := L - m
  have hij : J ≤ L := Nat.sub_le _ _
  have htail : L - J ≤ m := by unfold J; omega
  have hmain : |∑ i ∈ range J, aligned s w k r i| ≤ C * 2^k := by
    by_cases hj : J = 0
    · rw [hj, Finset.sum_range_zero, abs_zero]
      positivity
    have hfit : J + m ≤ 8*3^k := by
      change L - m ≠ 0 at hj
      change L - m + m ≤ 8*3^k
      omega
    exact (hw k J (by omega) (by omega) hfit r hr).trans
      (mul_le_mul_of_nonneg_left (hK k (by omega)) hC)
  have he : |∑ i ∈ range (L-J), aligned s w k r (J+i)| ≤ (m : ℝ) :=
    (segment s w k r J (L-J)).trans (by exact_mod_cast htail)
  conv_lhs => rw [← Nat.add_sub_of_le hij]
  rw [Finset.sum_range_add]
  refine (abs_add_le _ _).trans ((add_le_add hmain he).trans ?_)
  have hm' : (m : ℝ) ≤ (m : ℝ) * 2^k := le_mul_of_one_le_right (by positivity) htwo
  have hb' : (0 : ℝ) ≤ B * 2^k := by positivity
  linarith

theorem normal_of_interior (h : InteriorEstimate) (s : ℤ) :
    IsNormal (value s) :=
  BX10 (stages h) s

end ArithmeticExpNormal.Normal
