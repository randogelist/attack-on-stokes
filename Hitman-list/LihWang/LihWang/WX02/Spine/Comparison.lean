import LihWang.WX02.ReplayRoot
import LihWang.WX02.Spine.ComparisonSplit

/-!
Comparison at full stage weights.  A stage system contains nonnegative
lower bounds on the observed gains. Replacing these by their exact values
preserves the constraints and gives equality in the endpoint estimate.
For positive matrices the stage construction is unconditional. The chord
inequality remains an explicit obligation.
-/

noncomputable section
namespace LihWang.WX02
open Finset
variable {n m : ℕ}

namespace Stages
variable {A : Matrix (Fin n) (Fin n) ℝ} (S : Stages A)

theorem step_nonneg (r : ℕ) (hr : r ∈ range (n+1)) :
    0 ≤ stepGain A S.tilt r :=
  (mul_nonneg (gainCoeff_nonneg r) (S.nonneg r hr)).trans (S.local_gain r hr)

private theorem gain_pos (r : ℕ) : 0 < gainCoeff r :=
  lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 2) (gainCoeff_half r)

/-- For a fixed admissible tilt, recover all the gain at every stage. -/
def full : Stages A where
  tilt := S.tilt
  weight := fun r => stepGain A S.tilt r / gainCoeff r
  tilt_pos := S.tilt_pos
  endpoint_pos := S.endpoint_pos
  nonneg := fun r hr => div_nonneg (S.step_nonneg r hr) (gainCoeff_nonneg r)
  local_gain := by
    intro r _
    rw [mul_comm, div_mul_cancel₀ _ (gain_pos r).ne']

theorem full_value : S.full.value = Real.log (profile A 1) := by
  rw [telescope A S.tilt]
  change level A S.tilt n + (∑ r ∈ range (n+1),
    gainCoeff r * (stepGain A S.tilt r / gainCoeff r)) = _
  apply congrArg (fun z : ℝ => level A S.tilt n + z)
  refine sum_congr rfl ?_
  intro r _
  rw [mul_comm, div_mul_cancel₀ _ (gain_pos r).ne']

include S in
theorem endpoint_ge_one (hA : DS A) (hn : 0 < n) :
    1 ≤ profile A 1 := by
  have hh : 0 ≤ Real.log (profile A 1) := by
    rw [telescope A S.tilt]
    exact add_nonneg (level_top_nonneg hn hA S.tilt_pos) (sum_nonneg S.step_nonneg)
  have he := Real.exp_le_exp.mpr hh
  rwa [Real.exp_zero, Real.exp_log S.endpoint_pos] at he

end Stages

/-- In particular, even on the boundary every doubly stochastic matrix
has permanent at least the permanent of the uniform matrix. -/
theorem permanent_uniform_lower {B : Matrix (Fin n) (Fin n) ℝ}
    (hn : 1 ≤ n) (hB : DS B) : d n ≤ B.permanent := by
  have hc : Continuous (line B) :=
    continuous_iff_continuousAt.mpr (fun x => (hasDerivAt_line B x).continuousAt)
  have hs : Set.Ioo (0 : ℝ) 1 ⊆ {s | d n ≤ line B s} := by
    intro s h
    have hp := blend_positive hn hB h.1.le h.2
    obtain ⟨E⟩ := positive_extraction hp
    have he := (E.stages hn hp).endpoint_ge_one (blend_ds hn hB h.1.le h.2) hn
    rw [profile_one, le_div_iff₀ (d_pos n hn), one_mul] at he
    exact he
  have hu := closure_minimal hs (isClosed_le continuous_const hc)
  rw [closure_Ioo zero_ne_one] at hu
  have ht : d n ≤ line B 1 := hu (show (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 from
    ⟨zero_le_one, le_rfl⟩)
  rwa [line_one] at ht

variable {A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}

/-- The proper-matching test at the full budget is necessary. Extend
the implication at zero by continuity before dividing out t. -/
theorem weighted_of_halfChord (h : HalfChord A) :
    ∀ t : ℝ, 0 ≤ t → t ≤ 1 / 2 → WeightedTest A (profile A 1 - 1) t := by
  let F (t : ℝ) := ∑ i ∈ range m, excess A i * wt m t i
  let G (t : ℝ) := (A.permanent - d (m+1)) * (1-t^m)
  have hf : Continuous F := by
    unfold F wt
    exact continuous_finsetSum
      (f := fun i t => excess A i * (t ^ i * (1 - t) ^ (m - i)))
      (range m) (fun i _ => continuous_const.mul
        ((continuous_id.pow i).mul ((continuous_const.sub continuous_id).pow (m - i))))
  have hg : Continuous G :=
    continuous_const.mul (continuous_const.sub (continuous_id.pow m))
  have hs : Set.Ioo (0 : ℝ) (1/2) ⊆ {t | F t ≤ G t} := by
    intro t ht
    have hh := sub_nonneg.mpr (h t ht.1.le ht.2.le)
    rw [gap_identity_raw] at hh
    exact sub_nonneg.mp (nonneg_of_mul_nonneg_right hh ht.1)
  have hc := closure_minimal hs (isClosed_le hf hg)
  rw [closure_Ioo (by norm_num : (0 : ℝ) ≠ 1/2)] at hc
  intro t ht hu
  have ht' : F t ≤ G t := hc (show t ∈ Set.Icc (0 : ℝ) (1/2) from ⟨ht,hu⟩)
  unfold WeightedTest
  rw [reference_total, ← mul_assoc, profile_one, sub_mul, one_mul,
    div_mul_cancel₀ _ (d_pos _ (Nat.succ_pos m)).ne']
  exact ht'

theorem alternatives_full_of_chord (hA : DS A) (S : Stages A)
    (h : HalfChord A) : Alternatives S.full := by
  refine Or.inr ⟨profile A 1 - 1, Or.inr (Or.inr (weighted_of_halfChord h)), ?_⟩
  have he := S.endpoint_ge_one hA (Nat.succ_pos m)
  rw [S.full_value, max_eq_left (sub_nonneg.mpr he),
    show (1 : ℝ) + (profile A 1 - 1) = profile A 1 by ring]

/-- In particular, once stages exist there is no further loss in the
choice of weights or in the use of proper matchings instead of the gap. -/
theorem alternatives_exact (hA : DS A) :
    (∃ S : Stages A, Alternatives S) ↔ Nonempty (Stages A) ∧ HalfChord A := by
  constructor
  · rintro ⟨S,h⟩
    exact ⟨⟨S⟩, chord_of_stages hA S h⟩
  · rintro ⟨⟨S⟩,h⟩
    exact ⟨S.full, alternatives_full_of_chord hA S h⟩

theorem alternatives_iff_chord (hA : DS A) (hp : Positive A) :
    (∃ S : Stages A, Alternatives S) ↔ HalfChord A := by
  obtain ⟨E⟩ := positive_extraction hp
  rw [alternatives_exact hA]
  exact and_iff_right ⟨E.stages (Nat.succ_pos m) hp⟩

/-- Only the signed comparison remains. No existence of extractions,
real splitting, or admissible weights is part of this proposition. -/
def ResidualChord : Prop :=
  ∀ (k : ℕ) (B : Matrix (Fin (k+1)) (Fin (k+1)) ℝ), 7 ≤ k+1 →
    DS B → Positive B → ¬ SixActive B → ¬ TwelveRange B → HalfChord B

theorem comparisonInputs_iff_residual : ComparisonInputs ↔ ResidualChord := by
  constructor
  · intro h k B hk hB hp h6 h12
    exact (alternatives_iff_chord hB hp).mp (h k B hk hB hp h6 h12)
  · intro h k B hk hB hp h6 h12
    exact (alternatives_iff_chord hB hp).mpr (h k B hk hB hp h6 h12)

end LihWang.WX02
end
