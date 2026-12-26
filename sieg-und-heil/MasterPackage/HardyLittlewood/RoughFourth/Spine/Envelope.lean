import MasterPackage.HardyLittlewood.RoughFourth.Spine.Support

/-!
# Uniform bounds at a fixed factor cutoff

For an entry with at most j distinct prime factors, every ordered square
has at most 2^j terms before squaring. A bound on the two one-entry
weights then bounds their difference K. The common support filter and
nonnegativity transfer the resulting product bound to both retained masses.
-/

set_option autoImplicit false
noncomputable section
open scoped BigOperators Classical

namespace MasterPackage.HardyLittlewood.RoughFourth

private theorem envelope_bump_nonneg (t : ℝ) : 0 ≤ bump t := by
  unfold bump
  split
  · exact (Real.exp_pos _).le
  · exact le_rfl

private theorem envelope_ratio {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    |x / (x + y)| ≤ 1 := by
  have hxy := add_nonneg hx hy
  rw [abs_of_nonneg (div_nonneg hx hxy)]
  by_cases hz : x + y = 0
  · rw [hz, div_zero]
    exact zero_le_one
  · apply (div_le_iff₀ (lt_of_le_of_ne hxy (Ne.symm hz))).2
    rw [one_mul]
    exact le_add_of_nonneg_right hy

theorem profile_abs_le_one (a b t : ℝ) : |profile a b t| ≤ 1 := by
  unfold profile
  split
  · norm_num
  · split
    · norm_num
    · let u := (t - a) / (b - a)
      change |bump (1 - u) / (bump u + bump (1 - u))| ≤ 1
      rw [add_comm (bump u) (bump (1 - u))]
      exact envelope_ratio (envelope_bump_nonneg (1 - u)) (envelope_bump_nonneg u)

theorem divisorProfile_abs_le_one (X : ℕ) (a b : ℝ) (d : ℕ) :
    |divisorProfile X a b d| ≤ 1 := by
  unfold divisorProfile
  split
  · norm_num
  · exact profile_abs_le_one _ _ _

private theorem envelope_filter_card {j : ℕ} {s : Finset ℕ} (hs : s.card ≤ j)
    (P : ℕ → Prop) [DecidablePred P] : (s.filter P).card ≤ j := by
  refine le_trans (Finset.card_le_card ?_) hs
  intro p hp
  exact (Finset.mem_filter.mp hp).1

theorem orderedSquare_le {j : ℕ} {s : Finset ℕ} (hs : s.card ≤ j)
    (X q : ℕ) (a b : ℝ) : orderedSquare X s q a b ≤ ((2 : ℝ) ^ j) ^ 2 := by
  let t := s.filter (· < q)
  let F : Finset ℕ → ℝ := fun u =>
    (-1 : ℝ) ^ u.card * divisorProfile X a b (∏ p ∈ u, p)
  have ht : t.card ≤ j := envelope_filter_card hs (· < q)
  have hc : (t.powerset.card : ℝ) ≤ (2 : ℝ) ^ j := by
    have hc' : t.powerset.card ≤ 2 ^ j := by
      rw [Finset.card_powerset]
      exact Nat.pow_le_pow_right (by decide : 0 < 2) ht
    exact_mod_cast hc'
  have hf : ∀ u ∈ t.powerset, |F u| ≤ 1 := by
    intro u _
    unfold F
    rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    exact divisorProfile_abs_le_one _ _ _ _
  have habs : |∑ u ∈ t.powerset, F u| ≤ (2 : ℝ) ^ j := by
    calc
      _ ≤ ∑ u ∈ t.powerset, |F u| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _u ∈ t.powerset, (1 : ℝ) := Finset.sum_le_sum hf
      _ = (t.powerset.card : ℝ) := by simp
      _ ≤ _ := hc
  change (∑ u ∈ t.powerset, F u) ^ 2 ≤ ((2 : ℝ) ^ j) ^ 2
  rw [← sq_abs (∑ u ∈ t.powerset, F u), pow_two, pow_two]
  exact mul_le_mul habs habs (abs_nonneg _) ((abs_nonneg _).trans habs)

private theorem envelope_sum {j : ℕ} {s : Finset ℕ} {M : ℝ}
    (hs : s.card ≤ j) (hM : 0 ≤ M) (f : ℕ → ℝ) (hf : ∀ p ∈ s, f p ≤ M) :
    (∑ p ∈ s, f p) ≤ (j : ℝ) * M := by
  calc
    _ ≤ ∑ _p ∈ s, M := Finset.sum_le_sum hf
    _ = (s.card : ℝ) * M := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hs) hM

/-- This covers both an ordered square and the constant corner value. -/
def markBound (j : ℕ) : ℝ := 1 + ((2 : ℝ) ^ j) ^ 2

theorem markBound_nonneg (j : ℕ) : 0 ≤ markBound j :=
  add_nonneg zero_le_one (sq_nonneg _)

theorem oneMark_le {j : ℕ} {s : Finset ℕ} (hs : s.card ≤ j) (X p : ℕ) :
    oneMark X s p ≤ markBound j := by
  unfold oneMark markBound
  refine le_trans ?_ (le_add_of_nonneg_left (zero_le_one : (0 : ℝ) ≤ 1))
  exact orderedSquare_le hs X p _ _

theorem twoMarks_le {j : ℕ} {s : Finset ℕ} (hs : s.card ≤ j) (X q p : ℕ) :
    twoMarks j X s q p ≤ markBound j := by
  unfold twoMarks markBound
  split
  · exact le_add_of_nonneg_right (sq_nonneg _)
  · refine le_trans ?_ (le_add_of_nonneg_left (zero_le_one : (0 : ℝ) ≤ 1))
    exact orderedSquare_le hs X q _ _

theorem U_card_bound {j : ℕ} {s : Finset ℕ} (hs : s.card ≤ j) (X : ℕ) :
    U j X s ≤ 1 + (j : ℝ) * ((j : ℝ) * markBound j) := by
  let t := belowQuarter X s
  have ht : t.card ≤ j := envelope_filter_card hs (fun p => p ^ 4 ≤ X)
  have hp : ∀ p ∈ t, (∑ q ∈ t.filter (· < p), twoMarks j X t q p) ≤
      (j : ℝ) * markBound j := by
    intro p _
    exact envelope_sum (envelope_filter_card ht (· < p)) (markBound_nonneg j)
      (fun q => twoMarks j X t q p) (fun q _ => twoMarks_le ht X q p)
  have hsum := envelope_sum ht (mul_nonneg (Nat.cast_nonneg j) (markBound_nonneg j))
    (fun p => ∑ q ∈ t.filter (· < p), twoMarks j X t q p) hp
  exact add_le_add (sub_le_self 1 (Nat.cast_nonneg t.card)) hsum

theorem V_card_bounds {j : ℕ} {s : Finset ℕ} (hs : s.card ≤ j) (X : ℕ) :
    1 - (j : ℝ) * markBound j ≤ V X s ∧ V X s ≤ 1 := by
  let t := belowRoot X s
  have ht : t.card ≤ j := envelope_filter_card hs (fun p => p ^ 2 ≤ 3 * X)
  have hsum := envelope_sum ht (markBound_nonneg j) (oneMark X t)
    (fun p _ => oneMark_le ht X p)
  have hzero : 0 ≤ ∑ p ∈ t, oneMark X t p := by
    apply Finset.sum_nonneg
    intro p _
    unfold oneMark
    exact orderedSquare_nonneg _ _ _ _ _
  exact ⟨sub_le_sub le_rfl hsum, sub_le_self 1 hzero⟩

/-- The constant terms cancel when the two weights are subtracted. -/
def entryBound (j : ℕ) : ℝ :=
  (j : ℝ) * ((j : ℝ) * markBound j) + (j : ℝ) * markBound j

theorem Rough.K_le {j X m : ℕ} (hr : Rough j X m) (hm0 : 0 < m)
    (hm : m ≤ 3 * X) (hlarge : 3 ^ j < X) : K j X m ≤ entryBound j := by
  have hc := Rough.card_le hr hm0 hm hlarge
  have hu := U_card_bound hc X
  have hv := (V_card_bounds hc X).1
  simp only [K, RU, RV, if_pos hr, entryBound]
  linarith

theorem Keep.K_le {j X m : ℕ} (hk : Keep j X m) (hm : m ≤ 3 * X)
    (hlarge : 3 ^ j < X) : K j X m ≤ entryBound j :=
  hk.rough.K_le (lt_trans Nat.zero_lt_one hk.gt_one) hm hlarge

/-- Common pointwise bound independent of the start, gap and dyadic scale. -/
def envelope (j : ℕ) : ℝ := (entryBound j) ^ 2

theorem envelope_nonneg (j : ℕ) : 0 ≤ envelope j := sq_nonneg _

theorem kept_envelope {h j X n : ℕ} (hj : 1 ≤ j) (hX : 4 ≤ X)
    (hlarge : 3 ^ j < X) (hh : h ≤ X) (hn : n ∈ Finset.Ioc X (2 * X)) :
    A0 h j X n ≤ envelope j ∧ B0 h j X n ≤ envelope j := by
  obtain ⟨hl, hu⟩ := Finset.mem_Ioc.mp hn
  have htotal : A0 h j X n + B0 h j X n ≤ envelope j := by
    rw [A0_add_B0]
    by_cases hk : Keep j X n ∧ Keep j X (n + h)
    · rw [if_pos hk]
      have h₁ := hk.1.K_le (by omega) hlarge
      have h₂ := hk.2.K_le (by omega) hlarge
      have h₁' := (weights_nonneg hj hX hl (by omega)).2.2
      have h₂' := (weights_nonneg (m := n + h) hj hX (by omega) (by omega)).2.2
      rw [total, envelope, pow_two]
      exact mul_le_mul h₁ h₂ h₂' (h₁'.trans h₁)
    · rw [if_neg hk]
      exact envelope_nonneg j
  obtain ⟨ha, hb⟩ := sample_nonneg hj hX hh hn
  constructor <;> linarith

end MasterPackage.HardyLittlewood.RoughFourth
