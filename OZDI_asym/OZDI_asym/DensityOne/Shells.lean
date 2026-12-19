import OZDI_asym.DensityOne.Bounds
import OZDI_asym.DensityOne.Rate
import Mathlib.Data.Nat.Log

/-!
# Consecutive blocks in a dyadic shell

The integer matrix argument uses exactly q = K^m different offsets. Its
output gives capacity q - 1. The hypotheses here refer to admissible
polynomials with no small-value assumption.
-/

noncomputable section

namespace Secondgen.Admission.OZDIAsym.DensityOne

def RowsAt (b : Box) (u N T q : ℕ) : Prop :=
  ∀ start : ℕ, ∀ A : Finset ℕ, A.card = q →
    (∀ i ∈ A, i < N ∧ start ≤ i ∧ i ≤ start + T) →
    ∀ P : ℕ → IntTest, (∀ i ∈ A, Admissible b (site u i) (P i)) →
      Nonempty (OffsetRows b u A P)

theorem RowsAt.blocks {b : Box} {u N T q : ℕ} (h : RowsAt b u N T q)
    (hq : 0 < q) :
    HasBlocks b u N ((N / (T + 1) + 1) * (q - 1)) := by
  apply HasBlocks.of_offsetRows (BlockLayout.consecutive u N T (q - 1))
  intro i _ A hA hc
  change A.card = q - 1 + 1 at hc
  refine h ((T + 1) * i) A (by omega) ?_
  intro j hj
  have hm : j ∈ (Finset.range N).filter (fun j => j / (T + 1) = i) := hA hj
  obtain ⟨hr, he⟩ := Finset.mem_filter.mp hm
  have heq := Nat.div_add_mod j (T + 1)
  rw [he] at heq
  have hlt : j % (T + 1) ≤ T := Nat.le_of_lt_succ (Nat.mod_lt j (Nat.succ_pos T))
  exact ⟨Finset.mem_range.mp hr, by omega, by omega⟩

def shellCost (first : ℕ) (T q : ℕ → ℕ) (i : ℕ) :=
  if i < first then 2 ^ i else (2 ^ i / (T i + 1) + 1) * (q i - 1)

/-- In the early shells pay the full length. Later use only the estimates
for rows inside a single consecutive block. -/
theorem shell_blocks (first : ℕ) (T q : ℕ → ℕ)
    (late : ∀ i ≥ first, 0 < q i ∧ RowsAt movingBox (2 ^ i - 1) (2 ^ i) (T i) (q i))
    (i : ℕ) :
    HasBlocks movingBox (2 ^ i - 1) (2 ^ i) (shellCost first T q i) := by
  unfold shellCost
  by_cases hi : i < first
  · rw [if_pos hi]
    exact HasBlocks.of_length _ _ _
  · rw [if_neg hi]
    obtain ⟨hq, hrows⟩ := late i (le_of_not_gt hi)
    exact hrows.blocks hq

open Filter

/-- Sum a geometric majorant that need only hold after a finite prefix. -/
private theorem geometric_budget (cost : ℕ → ℕ) {q : ℝ} (hq : 1 < q)
    (h : ∀ᶠ i : ℕ in atTop, (cost i : ℝ) ≤ q ^ i) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ d : ℕ, ((∑ i ∈ Finset.range d, cost i : ℕ) : ℝ) ≤ M * q ^ d := by
  obtain ⟨k, hk⟩ := eventually_atTop.1 h
  let M := max ((∑ i ∈ Finset.range k, cost i : ℕ) : ℝ) (1 / (q - 1))
  have hm : 0 ≤ M := le_trans (Nat.cast_nonneg _) (le_max_left _ _)
  have hstep : 1 ≤ M * (q - 1) :=
    (div_le_iff₀ (sub_pos.mpr hq)).mp (le_max_right _ _)
  refine ⟨M, hm, ?_⟩
  intro d
  induction d with
  | zero => simpa using hm
  | succ d ih =>
    rcases lt_or_ge d k with hd | hd
    · have hsmall : (∑ i ∈ Finset.range (d + 1), cost i) ≤ ∑ i ∈ Finset.range k, cost i :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.mpr hd)
          (fun _ _ _ => Nat.zero_le _)
      exact (Nat.cast_le.mpr hsmall).trans ((le_max_left _ _).trans
        (le_mul_of_one_le_right hm (one_le_pow₀ hq.le)))
    · rw [Finset.sum_range_succ, Nat.cast_add, pow_succ]
      have hq0 : 0 ≤ q := zero_le_one.trans hq.le
      calc
        _ ≤ M * q ^ d + q ^ d := add_le_add ih (hk d hd)
        _ ≤ M * q ^ d + M * (q - 1) * q ^ d :=
          add_le_add le_rfl (le_mul_of_one_le_left (pow_nonneg hq0 _) hstep)
        _ = _ := by ring

/-- A subpower estimate on a single late shell suffices. The prefix uses
the canonical depth floor(log₂ N) + 1, including its partial final shell. -/
theorem subpower_dyadic_budget (cost : ℕ → ℕ)
    (h : ∀ a : ℝ, 0 < a → ∀ᶠ i : ℕ in atTop, (cost i : ℝ) ≤ ((2 : ℝ) ^ a) ^ i) :
    Subpower (fun N => ∑ i ∈ Finset.range (Nat.log 2 N + 1), cost i) := by
  intro ε hε
  let a := ε / 2
  have ha : 0 < a := half_pos hε
  let q := (2 : ℝ) ^ a
  have hq : 1 < q := Real.one_lt_rpow (by norm_num) ha
  obtain ⟨M, hm, hsum⟩ := geometric_budget cost hq (h a ha)
  have ht : Tendsto (fun n : ℕ => (n : ℝ) ^ a) atTop atTop :=
    (tendsto_rpow_atTop ha).comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_gt_atTop (0 : ℕ), ht.eventually_ge_atTop (M * q)]
    with N hn hlarge
  have hp : (2 : ℝ) ^ Nat.log 2 N ≤ (N : ℝ) := by
    exact_mod_cast Nat.pow_log_le_self 2 hn.ne'
  have he : q ^ Nat.log 2 N ≤ (N : ℝ) ^ a := by
    unfold q
    rw [Real.rpow_pow_comm (by norm_num : (0 : ℝ) ≤ 2)]
    exact Real.rpow_le_rpow (by positivity) hp ha.le
  have hn' : 0 < (N : ℝ) := Nat.cast_pos.mpr hn
  calc
    _ ≤ M * q ^ (Nat.log 2 N + 1) := hsum _
    _ = (M * q) * q ^ Nat.log 2 N := by rw [pow_succ]; ring
    _ ≤ (N : ℝ) ^ a * (N : ℝ) ^ a :=
      mul_le_mul hlarge he (pow_nonneg (zero_le_one.trans hq.le) _) (by positivity)
    _ = _ := by rw [← Real.rpow_add hn', show a + a = ε from add_halves ε]

end Secondgen.Admission.OZDIAsym.DensityOne

end
