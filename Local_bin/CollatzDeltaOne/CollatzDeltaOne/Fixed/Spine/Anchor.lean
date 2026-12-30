import CollatzDeltaOne.Fixed.Spine.Cert

/-! A concrete scale for the ordinary basin. The global shell estimate
with constant 13 remains a hypothesis throughout the final step. -/
namespace CollatzDeltaOne.Fixed
open Filter Topology Inverse
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 8192

-- The shortcut orbit enters {1,2}. Transfer back to the ordinary map
-- using the existing exact simulation, including odd steps.
private theorem small_orbits :
    ∀ i : Fin 43, CollatzAP.orbit 96 (44 + i.val) ≤ 2 := by
  decide

private theorem middle_hit {n : ℕ} (hn : n ∈ Finset.Ioc 43 86) : hit n := by
  obtain ⟨hl, hu⟩ := Finset.mem_Ioc.mp hn
  have hp : 0 < n := by omega
  have he := small_orbits ⟨n-44, by omega⟩
  change CollatzAP.orbit 96 (44 + (n-44)) ≤ 2 at he
  rw [show 44 + (n-44) = n by omega] at he
  have hpos := CollatzDensity.orbit_positive 96 n hp
  refine ⟨hp, (CollatzDensity.terminates_iff_ordinary n).mp ?_⟩
  rcases (show CollatzAP.orbit 96 n = 1 ∨ CollatzAP.orbit 96 n = 2 by omega) with h | h
  · exact ⟨96, h⟩
  · exact ⟨96+1, by rw [CollatzAP.orbit_succ, h] <;> decide⟩

private def recipBand (a : ℕ) : ℕ → ℚ
  | 0 => 0
  | k+1 => recipBand a k + ((a + k + 1 : ℕ) : ℚ)⁻¹

private theorem recipBand_eq (a k : ℕ) :
    (∑ n ∈ Finset.Ioc a (a+k), (n : ℝ)⁻¹) = (recipBand a k : ℝ) := by
  induction k with
  | zero => simp [recipBand]
  | succ k ih =>
    have he : Finset.Ioc a (a+k.succ) = insert (a+k+1) (Finset.Ioc a (a+k)) := by
      ext n
      simp only [Finset.mem_Ioc, Finset.mem_insert]
      omega
    have hn : a+k+1 ∉ Finset.Ioc a (a+k) := by simp
    rw [he, Finset.sum_insert hn, ih, recipBand, add_comm ((↑(a+k+1 : ℕ) : ℝ)⁻¹)]
    push_cast
    <;> rfl

private theorem rational_gap : 17/60 + recipBand 86 43 < recipBand 43 43 := by
  norm_num [recipBand]

theorem anchor_gap : ∃ T : ℕ, 17/60 + upperMass 43 < witnessedMass 43 T := by
  obtain ⟨T, ht⟩ := witnessed_eq 86
  refine ⟨T, ?_⟩
  have hm : (witnessed 86 T).filter (fun n => 43 < n) = Finset.Ioc 43 86 := by
    rw [ht]
    ext n
    rw [Finset.mem_filter, mem_hits]
    constructor
    · rintro ⟨⟨hu, _⟩, hl⟩
      exact Finset.mem_Ioc.mpr ⟨hl, hu⟩
    · intro hn
      obtain ⟨hl, hu⟩ := Finset.mem_Ioc.mp hn
      exact ⟨⟨hu, middle_hit hn⟩, hl⟩
  unfold upperMass witnessedMass
  change 17/60 + (∑ n ∈ Finset.Ioc 86 (86+43), (n : ℝ)⁻¹) <
    ∑ n ∈ (witnessed 86 T).filter (fun n => 43 < n), (n : ℝ)⁻¹
  have hlo : (∑ n ∈ Finset.Ioc 43 86, (n : ℝ)⁻¹) = (recipBand 43 43 : ℝ) :=
    recipBand_eq 43 43
  rw [hm, recipBand_eq 86 43, hlo]
  exact_mod_cast rational_gap

theorem anchor_signed : 17/60 < 2 * signed (3*43) := by
  obtain ⟨T, ht⟩ := anchor_gap
  linarith only [ht, finite_crossing 43 T]

theorem anchor_lower {C A : ℝ} (hc : ShellBound C)
    (ha : Tendsto signed atTop (𝓝 A)) :
    17/60 - C/49 < 2*A := by
  obtain ⟨T, ht⟩ := anchor_gap
  have he := finite_bound (m := 7) (Y := 43) hc ha (by decide) (by decide) T
  norm_num at he
  linarith only [he, ht]

theorem of_shell_thirteen {C : ℝ} (hc : ShellBound C) (hC : C ≤ 13) :
    ∃ δ : ℝ, 1/20 < δ ∧ δ ≤ 1 ∧ Tendsto share atTop (𝓝 δ) := by
  obtain ⟨A, ha⟩ := signed_limit hc
  have he := anchor_lower hc ha
  have hp : 0 < A := by linarith only [he, hC]
  obtain ⟨ht, hu⟩ := basin ha hp.le
  refine ⟨A / drift, ?_, hu, ht⟩
  rw [lt_div_iff₀ drift_pos]
  unfold drift
  linarith only [he, hC, Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4/3)]

/-- Test only drops along one sequence. No bound on positive changes
or on subintervals is needed once the signed limit is known. -/
def anchorCut (k : ℕ) : ℕ := 3 * 43 * 2^k

def DropBound : Prop :=
  ∀ k : ℕ, signed (anchorCut k) - signed (anchorCut (k+1)) ≤ 13 / (((7+k : ℕ) : ℝ) + 1)^3

theorem of_drops {A : ℝ} (ha : Tendsto signed atTop (𝓝 A)) (hd : DropBound) :
    1 / 20 < A / drift := by
  have hi (k : ℕ) : signed (anchorCut 0) - tailError 13 7 ≤
      signed (anchorCut k) - tailError 13 (7+k) := by
    induction k with
    | zero => simp
    | succ k ih =>
      have h := (hd k).trans (error_step (C := 13) (m := 7+k) (by norm_num) (by omega))
      change signed (anchorCut 0) - tailError 13 7 ≤
        signed (anchorCut (k+1)) - tailError 13 (7+k+1)
      linarith only [ih, h]
  have hu : Tendsto anchorCut atTop atTop := by
    refine tendsto_atTop.2 fun b => ?_
    filter_upwards [eventually_ge_atTop b] with k hk
    have hh : k ≤ 2^k := Nat.le_of_lt Nat.lt_two_pow_self
    exact hk.trans (hh.trans (Nat.le_mul_of_pos_left _ (by decide : 0 < 3*43)))
  have ht : signed (anchorCut 0) - tailError 13 7 ≤ A := by
    apply ge_of_tendsto (ha.comp hu)
    refine Eventually.of_forall fun k => (hi k).trans (sub_le_self _ ?_)
    unfold tailError
    positivity
  change signed (3*43) - tailError 13 7 ≤ A at ht
  have herr : tailError 13 7 = 13/98 := by norm_num [tailError]
  rw [herr, show (3:ℕ)*43 = 129 by decide] at ht
  rw [lt_div_iff₀ drift_pos]
  unfold drift
  have hb : 17/60 < 2 * signed 129 := anchor_signed
  linarith only [ht, hb, Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4/3)]

end CollatzDeltaOne.Fixed
