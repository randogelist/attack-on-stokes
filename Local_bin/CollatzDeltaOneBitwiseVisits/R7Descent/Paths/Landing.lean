-- Modified for the BitwiseVisits source package. The module path and internal
-- imports use R7Descent in place of Level.Descent. Declarations are unchanged.
module

public import R7Descent.Paths.Width
public import Level.Five.KrawMoment

/-! Bounding the energy of a truncated reference law
by splitting its heads according to their counts. -/

@[expose] public section
namespace CollatzLocal.Power
open Finset CollatzLocal.Descent

open CollatzPosDens CollatzPosDens.Level.FixedTime CollatzLocal.Five

variable {n D : ℕ} {V : Finset BWord}

noncomputable def landing (n D : ℕ) (V : Finset BWord) (y : ResidueGroup n) : ℝ :=
  ∑ d ∈ range (D + 1), headDensity n D V d y

theorem landing_eq (h : n ≤ D) (hV : V ⊆ allWords D) (hs : ∀ w ∈ V, n ≤ ones w)
    (y : ResidueGroup D) :
    proj n (filled D V) y = landing n D V (residueReduction h y) := by
  rw [same_low hV hs, proj_groupMass_apply, landing]
  have hf := fixed_words_counts hV le_rfl
  have hw : ∀ w ∈ V, ones w ∈ range (D + 1) :=
    fun w hw => mem_range.mpr (Nat.lt_succ_of_le (hf w hw))
  rw [← sum_fiberwise_of_maps_to (s := V) (g := ones) (t := range (D + 1)) hw]
  refine sum_congr rfl fun d _ => ?_
  rw [headDensity, mul_comm]
  conv_rhs => rw [← nsmul_eq_mul, ← sum_const, sum_filter]
  refine sum_congr rfl fun w hw => ?_
  have hmem := (mem_filter.mp hw).1
  rw [proj_bT_low (hs w hmem) (show 0 + ones w ≤ D by simpa using hf w hmem),
    residueAvg_const, mul_one, mem_allWords.mp (hV hmem), div_eq_mul_inv]
  simp only [eq_comm (a := residueReduction h y) (b := headResidue n w)]

theorem landing_cost (h : n ≤ D) (hV : V ⊆ allWords D) (hs : ∀ w ∈ V, n ≤ ones w) :
    residueAvg n (fun y => |refDensity n y - landing n D V y|) ≤ 1 - bmass V := by
  have ha := fixed_words_counts hV le_rfl
  have hp := bPrefixFree_of_length (fun _ hw => mem_allWords.mp (hV hw))
  have he : avgDist (refDensity D) (filled D V) = 1 - bmass V := by
    have hf : ∀ y, filled D V y ≤ refDensity D y := sum_bT_refDensity_le hp ha
    unfold avgDist
    simp only [abs_of_nonneg (sub_nonneg.mpr (hf _))]
    rw [residueAvg_sub, residueAvg_refDensity]
    exact congrArg (1 - ·) (residueAvg_sum_bT_refDensity V ha)
  rw [← residueAvg_comp_residueReduction h, ← he]
  refine le_trans ?_ (avgDist_proj n (refDensity D) (filled D V))
  unfold avgDist
  exact le_of_eq (congrArg (residueAvg D) (funext fun y => by
    rw [Function.comp_apply, ref_proj h, landing_eq h hV hs]))

private theorem offset (hV : V ⊆ allWords D) :
    (∑ w ∈ V, (boff w : ℝ)) / 2 ^ D ≤ (D : ℝ) / 4 := by
  have he := Kraw.boff_sum D (z := 1) zero_le_one
  norm_num [Kraw.p] at he
  have hs : ∑ w ∈ V, (boff w : ℝ) ≤ ∑ w ∈ allWords D, (boff w : ℝ) := by
    refine sum_le_sum_of_subset_of_nonneg hV fun w _ _ => ?_
    exact_mod_cast boff_nonneg w
  rw [div_le_iff₀ (by positivity)]
  exact hs.trans_eq (by rw [he]; ring)

theorem landing_energy (hn : 1 ≤ n) (hv : V ⊆ allWords (4 * n)) :
    residueAvg n (fun y => landing n (4 * n) V y ^ 2) ≤ 15 * (n : ℝ) ^ 2 := by
  have hs : 3 ^ n ≤ 2 ^ (4 * n) := by
    rw [pow_mul]
    exact Nat.pow_le_pow_left (by decide) _
  let U := range (4 * n + 1)
  have hc := head_collision hs hv U
  calc
    _ ≤ residueAvg n (fun y => (U.card : ℝ) * ∑ d ∈ U, headDensity n (4 * n) V d y ^ 2) := by
      refine residueAvg_mono fun y => ?_
      simpa only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one, landing, U] using
        sum_mul_sq_le_sq_mul_sq U (fun _ => (1 : ℝ)) (fun d => headDensity n (4 * n) V d y)
    _ = U.card * ∑ d ∈ U, residueAvg n (fun y => headDensity n (4 * n) V d y ^ 2) := by
      rw [← residueAvg_sum U (fun d y => headDensity n (4 * n) V d y ^ 2)]
      simp only [residueAvg_def, ← mul_sum]
      ring
    _ ≤ U.card * (1 + 2 * (((4 * n : ℕ) : ℝ) / 4)) := by
      exact mul_le_mul_of_nonneg_left
        (hc.trans (add_le_add_right (mul_le_mul_of_nonneg_left (offset hv) (by norm_num)) _))
        (Nat.cast_nonneg _)
    _ ≤ _ := by
      rw [show U.card = 4 * n + 1 from card_range _]
      push_cast
      have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast hn
      nlinarith

private theorem decay (n : ℕ) (hn : 0 < n) :
    2 * (2 * Real.exp (-2 * (n : ℝ) ^ 2 / (4 * n))) ≤ 64 / (n : ℝ) ^ 2 := by
  have hp : (0 : ℝ) < n := by positivity
  have he : (n : ℝ) / 4 ≤ Real.exp (n / 4) := by
    linarith only [Real.add_one_le_exp ((n : ℝ) / 4)]
  have hs := pow_le_pow_left₀ (by positivity) he 2
  rw [sq (Real.exp _), ← Real.exp_add] at hs
  rw [show -2 * (n : ℝ) ^ 2 / (4 * n) = -(n / 4 + n / 4 : ℝ) by field_simp; ring,
    Real.exp_neg]
  rw [← div_eq_mul_inv, ← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [hs]

theorem approximation (hn : 1 ≤ n) :
    ∃ g : ResidueGroup n → ℝ,
      residueAvg n (fun y => |refDensity n y - g y|) ≤ 64 / (n : ℝ) ^ 2 ∧
      residueAvg n (fun y => g y ^ 2) ≤ 15 * (n : ℝ) ^ 2 := by
  let V := (allWords (4 * n)).filter fun w =>
    (4 * n + 1 - 2 * n) / 2 ≤ ones w ∧ ones w ≤ (4 * n + 2 * n) / 2
  have hv : V ⊆ allWords (4 * n) := filter_subset _ _
  have hc : ∀ w ∈ V, n ≤ ones w := by
    intro w hw
    have := (mem_filter.mp hw).2.1
    omega
  refine ⟨landing n (4 * n) V, (landing_cost (by omega) hv hc).trans ?_, landing_energy hn hv⟩
  have h := one_sub_bmass_window_le (B := 4 * n) (r := n) (by omega) (by omega)
  refine h.trans ?_
  push_cast
  refine le_trans ?_ (decay n hn)
  exact le_mul_of_one_le_left (by positivity) (by norm_num)

end CollatzLocal.Power
end
